module

public import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
public import EthLib.Consensus.Proofs.ProposerPayment
public import EthLib.Consensus.Proofs.Transition.ChainRoots

import EthLib.Consensus.Proofs.HonestAggregation

/-!
# Proofs: proposer unconditional payment in the network model

Honest committee members heading a timely block at its deadline cast only same-slot votes for it.

Along a run from Gloas, those votes weigh its payment and release it at the epoch boundary.

[EIP-7732] states proposer unconditional payment under "Fork choice"; this lifts it to the network.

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

/-- An assumption: each vote of a tracked honest voter in the slot's epoch in a run was sent.

A signature of an honest validator is not forged, and it signs only by sending a message.

The index that the run reads is the validator, and a store reachable from the anchor reads the vote.

Such a vote cast before the start of the execution breaks it. -/
def HonestEpochVotesSent {x y : ForkedBeaconState preset} (e : Execution (honestForkChoice config
    checks sources anchorState anchorBlock assignment genesisTimeMs) J)
    (run : Run config checks x y) (voters : Finset ValidatorIndex) (slot : Slot) : Prop :=
  ∀ u w, ∀ step : Step config checks u w, run.Contains step →
    ∀ v ∈ voters, ∀ data, (v, data) ∈ step.votes →
      computeEpochAtSlot preset data.slot = computeEpochAtSlot preset slot →
        ∃ n, ∃ m ∈ (e.world n).sent, (v, data) ∈ statements config checks anchorState anchorBlock m

/-- Every vote of a timely honest committee member in the slot's epoch is a same-slot vote. -/
private theorem honest_sameSlot_of_timely {x y : ForkedBeaconState preset}
    -- A run of states, starting after the slot.
    (run : Run config checks x y) {slot : Slot} {root : Root}
    -- The run starts after the slot, so every block step sees `slot < u.state.slot`.
    (started : slot < x.state.slot)
    -- Each state of the run reads `root` at `slot` and a distinct root at `slot - 1`.
    (atSlot : ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      slot < u.state.slot → slot ≠ 0 →
        getBlockRootAtSlot u.state slot = .ok root ∧
        ∃ prevRoot, getBlockRootAtSlot u.state (slot - 1) = .ok prevRoot ∧ prevRoot ≠ root)
    -- Tracked voters, all honest.
    (voters : Finset ValidatorIndex) (honest : ∀ v ∈ voters, v ∈ J)
    -- Every tracked voter is assigned to a committee of `slot`.
    (assigned : ∀ v ∈ voters, ∃ index, assignment.committee v slot = some index)
    -- Every up-to-date store of a tracked voter heads `root` at the attestation deadline of `slot`.
    (timely : ∀ v ∈ voters, ∀ k,
      IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
      ∀ head, Store.getHead config ((e.world k).state v) = .ok head → head.root = root)
    -- Each vote of a tracked voter in the slot's epoch in the run was sent in the execution.
    (signedVotes : HonestEpochVotesSent e run voters slot) :
    -- Every epoch-`slot` vote of a tracked voter in `run` is at `slot` and same-slot.
    ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ data, (i, data) ∈ step.votes →
        computeEpochAtSlot preset data.slot = computeEpochAtSlot preset slot →
        data.slot = slot ∧ isAttestationSameSlot u.state data = .ok true := by
  intro i member u w step contains data vote epochEq
  obtain ⟨n, m, sent, signed⟩ := signedVotes u w step contains i member data vote epochEq
  obtain ⟨k, -, idx', sits', deadline, -, upToDate,
    ⟨head, _, _, _, headOk, -, -, -, made⟩, -⟩ :=
    e.exists_maySign_of_signed sent signed (honest i member)
  obtain ⟨idx, sits⟩ := assigned i member
  have slotEq : data.slot = slot :=
    assignment.once i data.slot slot idx' idx sits' sits epochEq
  have headRootEq : head.root = root :=
    timely i member k (slotEq ▸ deadline) upToDate head headOk
  have blockRootEq : data.beaconBlockRoot = root :=
    (getAttestationData_eq_ok_iff.mp made).2.2.2.1.trans headRootEq
  refine ⟨slotEq, ?_⟩
  have slotLt : slot < u.state.slot := by
    obtain ⟨preRun, -, -⟩ := run.contains_split step contains
    exact UInt64.lt_of_lt_of_le started (slot_le_of_chainSteps preRun.chainSteps)
  unfold isAttestationSameSlot
  rw [slotEq]
  by_cases zero : slot = 0
  · simp [zero, pure, Except.pure]
  · obtain ⟨slotRootOk, prevRoot, prevRootOk, prevNe⟩ := atSlot u w step contains slotLt zero
    simp only [zero, ↓reduceIte, slotRootOk, prevRootOk, blockRootEq, bind, Except.bind,
      pure, Except.pure, Except.ok.injEq, beq_self_eq_true, Bool.true_and, bne_iff_ne]
    exact prevNe.symm

/-- From Gloas, honest committee members whose stores head a timely block weigh its payment. -/
theorem Execution.slotPaymentWeight_ge_of_honest {x y : ForkedBeaconState preset}
    -- A run of states from Gloas starting after `slot`, with the block root `root`.
    (run : Run config checks x y) {slot : Slot} {root : Root}
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The fork of `x` is Gloas or later.
    (gloas : .glamsterdam ≤ x.fork)
    -- The run starts after the slot, so no block of the run writes the bid of the slot.
    (started : slot < x.state.slot)
    -- The payment still has an amount at `y`: no payload paid it and no slashing cancelled it.
    (funded : 0 < y.slotPaymentAmount slot)
    -- Each state of the run reads `root` at `slot` and a distinct root at `slot - 1`.
    (atSlot : ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      slot < u.state.slot → slot ≠ 0 →
        getBlockRootAtSlot u.state slot = .ok root ∧
        ∃ prevRoot, getBlockRootAtSlot u.state (slot - 1) = .ok prevRoot ∧ prevRoot ≠ root)
    -- Tracked honest committee members of `slot`, and a balance lower bound for each.
    (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat)
    -- Every tracked voter is honest.
    (honest : ∀ v ∈ voters, v ∈ J)
    -- Every tracked voter is assigned to a committee of `slot`.
    (assigned : ∀ v ∈ voters, ∃ index, assignment.committee v slot = some index)
    -- Every up-to-date store of a tracked voter heads `root` at the attestation deadline of `slot`.
    (timely : ∀ v ∈ voters, ∀ k,
      IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
      ∀ head, Store.getHead config ((e.world k).state v) = .ok head → head.root = root)
    -- At `x`, each tracked voter has no flag in the epoch of `slot`.
    (unflagged : ∀ i ∈ voters, x.slotEpochFlags slot i = some 0)
    -- At `y`, each tracked voter has a nonzero flag in the epoch of `slot`.
    (flagged : ∀ i ∈ voters, ∃ flags, y.slotEpochFlags slot i = some flags ∧ flags ≠ 0)
    -- Before each step of the run, each tracked voter has effective balance at least `balance i`.
    (balanceLe : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ validator, u.state.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat)
    -- Each epoch-`slot` vote of a tracked voter in the run was sent in the execution.
    (signedVotes : HonestEpochVotesSent e run voters slot) :
    -- The weight of the payment grows by at least the stake of the tracked honest voters.
    x.slotPaymentWeight slot + Models.stake balance voters ≤ y.slotPaymentWeight slot :=
  run.slotPaymentWeight_ge slot apart gloas started funded voters balance unflagged flagged
    (honest_sameSlot_of_timely run started atSlot voters honest assigned timely signedVotes)
    balanceLe

/-- From Gloas, timely honest votes reaching quorum release the payment at the epoch boundary. -/
theorem Execution.slotPaymentReleased_of_honest
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {x : ForkedBeaconState preset} {endFork : Fork} {middle next : BeaconState preset endFork}
    -- A run goes from `x` to `middle`, and `slot` is the slot of the payment for `root`.
    (run : Run config checks x ⟨endFork, middle⟩) {slot : Slot} {root : Root}
    -- The fork of `x` is Gloas or later.
    (gloasStart : .glamsterdam ≤ x.fork)
    -- The fork of `middle` is Gloas or later.
    {gloas : .glamsterdam ≤ endFork}
    -- The run starts after the slot, so no block of the run writes the bid of the slot.
    (started : slot < x.state.slot)
    -- The payment still has an amount at `middle`: no payload paid it and no slashing cancelled it.
    (funded : 0 < (⟨endFork, middle⟩ : ForkedBeaconState preset).slotPaymentAmount slot)
    -- Each state of the run reads `root` at `slot` and a distinct root at `slot - 1`.
    (atSlot : ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      slot < u.state.slot → slot ≠ 0 →
        getBlockRootAtSlot u.state slot = .ok root ∧
        ∃ prevRoot, getBlockRootAtSlot u.state (slot - 1) = .ok prevRoot ∧ prevRoot ≠ root)
    -- Tracked honest committee members of `slot`, and a balance lower bound for each.
    (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat)
    -- Every tracked voter is honest.
    (honest : ∀ v ∈ voters, v ∈ J)
    -- Every tracked voter is assigned to a committee of `slot`.
    (assigned : ∀ v ∈ voters, ∃ index, assignment.committee v slot = some index)
    -- Every up-to-date store of a tracked voter heads `root` at the attestation deadline of `slot`.
    (timely : ∀ v ∈ voters, ∀ k,
      IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
      ∀ head, Store.getHead config ((e.world k).state v) = .ok head → head.root = root)
    -- At `x`, each tracked voter has no flag in the epoch of `slot`.
    (unflagged : ∀ i ∈ voters, x.slotEpochFlags slot i = some 0)
    -- At `middle`, each tracked voter has a nonzero flag in the epoch of `slot`.
    (flagged : ∀ i ∈ voters, ∃ flags,
      (⟨endFork, middle⟩ : ForkedBeaconState preset).slotEpochFlags slot i = some flags ∧ flags ≠ 0)
    -- Before each step of the run, each tracked voter has effective balance at least `balance i`.
    (balanceLe : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ validator, u.state.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat)
    -- Each epoch-`slot` vote of a tracked voter in the run was sent in the execution.
    (signedVotes : HonestEpochVotesSent e run voters slot)
    -- The facts on the payments hold at `middle`, as on every chain from Gloas.
    (holds : PaymentFacts middle gloas)
    -- The slot step takes `middle` to `next`.
    (computed : advanceSlot config checks middle = .ok next)
    -- That step ends an epoch.
    (ends : next.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The epoch that it ends is the one after the epoch of the slot.
    (following : (computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch middle).toNat)
    -- The quorum read on `middle` is at most the weight at `x` plus the stake of the voters.
    (reaches : ∀ quorum, getBuilderPaymentQuorumThreshold middle = .ok quorum →
      quorum.toNat ≤ x.slotPaymentWeight slot + Models.stake balance voters) :
    -- The slot step releases the payments of a list that holds the slot.
    ∃ released, PaymentRelease middle next gloas released ∧ slot ∈ released :=
  run.slotPaymentReleased_of_quorum positive apart slot gloasStart started funded voters balance
    unflagged flagged
    (honest_sameSlot_of_timely run started atSlot voters honest assigned timely signedVotes)
    balanceLe holds computed ends following reaches

end EthLib.Consensus.Models.Network
