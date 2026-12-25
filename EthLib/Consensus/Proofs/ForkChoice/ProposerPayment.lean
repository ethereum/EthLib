module

public import EthLib.Consensus.Proofs.ForkChoice.HonestProposalHead
public import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
public import EthLib.Consensus.Proofs.ProposerPayment
public import EthLib.Consensus.Proofs.Transition.IncludedJustification

import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.ProposalRun
import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Consensus.Proofs.HonestAggregation

/-!
# Proofs: proposer unconditional payment in the network model

Honest committee members whose stores head a block at its attestation deadline vote for it.

Along a run, their votes in the epoch of its slot are same-slot votes at that slot.

From Gloas, a funded payment at quorum joins the builder withdrawal queue when the next epoch ends.

A timely honest proposal gives that head under synchrony and assumptions on the fork choice.

[EIP-7732] calls this property proposer unconditional payment.

See [arXiv 2405.00549v4][fcr] §2 for the network and §3.1 for the LMD-GHOST fork choice.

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

/-- An assumption: each vote of a tracked voter in a run, in the epoch of `slot`, was sent.

A signature of an honest validator is not forged, and it signs only by sending a message.

The index that the run reads is the validator, and a store reachable from the anchor reads the vote.

A vote of an honest voter cast before the start of the execution breaks this assumption. -/
def HonestEpochVotesSent {x y : ForkedBeaconState preset} (e : Execution (honestForkChoice config
    checks sources anchorState anchorBlock assignment genesisTimeMs) J)
    (run : Run config checks x y) (voters : Finset ValidatorIndex) (slot : Slot) : Prop :=
  ∀ u w, ∀ step : Step config checks u w, run.Contains step →
    ∀ v ∈ voters, ∀ data, (v, data) ∈ step.votes →
      computeEpochAtSlot preset data.slot = computeEpochAtSlot preset slot →
        ∃ n, ∃ m ∈ (e.world n).sent, (v, data) ∈ statements config checks anchorState anchorBlock m

/-- An honest committee member whose stores head a block at its deadline votes same-slot for it. -/
theorem Execution.sameSlot_of_headAtDeadline {x y : ForkedBeaconState preset}
    -- A run of states, with the slot and the root of the block.
    (run : Run config checks x y) {slot : Slot} {root : Root}
    -- Before each step, if the slot is not 0, the state reads `root` at `slot`.
    (atSlot : ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      slot ≠ 0 →
        getBlockRootAtSlot u.state slot = .ok root ∧
        -- It reads another root at `slot - 1`, so the slot is not empty.
        ∃ prevRoot, getBlockRootAtSlot u.state (slot - 1) = .ok prevRoot ∧ prevRoot ≠ root)
    -- Tracked voters, all honest.
    (voters : Finset ValidatorIndex) (honest : ∀ v ∈ voters, v ∈ J)
    -- Every tracked voter is assigned to a committee of `slot`.
    (assigned : ∀ v ∈ voters, ∃ index, assignment.committee v slot = some index)
    -- Every up-to-date store of a tracked voter heads `root` at the attestation deadline of `slot`.
    (heads : ∀ v ∈ voters, ∀ k,
      IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
      ∀ head, Store.getHead config ((e.world k).state v) fork = .ok head → head.root = root)
    -- An assumption on signatures: each vote of a tracked voter in the slot's epoch was sent.
    (signedVotes : HonestEpochVotesSent e run voters slot) :
    -- Every vote of a tracked voter in `run` in the slot's epoch is at `slot`.
    ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ data, (i, data) ∈ step.votes →
        computeEpochAtSlot preset data.slot = computeEpochAtSlot preset slot →
        -- It names `root`, and is a same-slot vote on the state before the block that carries it.
        data.slot = slot ∧ data.beaconBlockRoot = root ∧
          isAttestationSameSlot u.state data = .ok true := by
  intro i member u w step contains data vote epochEq
  -- The vote was sent, so its voter signed it at the deadline of its slot, from its head.
  obtain ⟨n, m, sent, signed⟩ :=
    signedVotes u w step contains i member data vote epochEq
  obtain ⟨k, -, idx', sits', deadline, -, upToDate,
    ⟨head, _, _, _, headOk, -, -, -, made⟩, -⟩ :=
    e.exists_maySign_of_signed sent signed (honest i member)
  -- The voter sits in one committee per epoch, so the vote is at the slot.
  obtain ⟨idx, sits⟩ := assigned i member
  have slotEq : data.slot = slot :=
    assignment.once i data.slot slot idx' idx sits' sits epochEq
  have headRootEq : head.root = root :=
    heads i member k (slotEq ▸ deadline) upToDate head headOk
  have blockRootEq : data.beaconBlockRoot = root :=
    (getAttestationData_eq_ok_iff.mp made).2.2.2.1.trans headRootEq
  refine ⟨slotEq, blockRootEq, ?_⟩
  unfold isAttestationSameSlot
  rw [slotEq]
  by_cases zero : slot = 0
  · simp [zero, pure, Except.pure]
  · obtain ⟨slotRootOk, prevRoot, prevRootOk, prevNe⟩ := atSlot u w step contains zero
    simp only [zero, ↓reduceIte, slotRootOk, prevRootOk, blockRootEq, bind, Except.bind,
      pure, Except.pure, Except.ok.injEq, beq_self_eq_true, Bool.true_and, bne_iff_ne]
    exact prevNe.symm

/-- From Gloas, honest votes for the head at the deadline release the payment of their slot.

Their inclusion must set their flags, and their stake must reach the quorum.

The release comes at the end of the epoch after the slot. -/
theorem Execution.slotPaymentReleased_of_headAtDeadline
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
    -- Before each step, if the slot is not 0, the state reads `root` at `slot`.
    (atSlot : ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      slot ≠ 0 →
        getBlockRootAtSlot u.state slot = .ok root ∧
        -- It reads another root at `slot - 1`, so the slot is not empty.
        ∃ prevRoot, getBlockRootAtSlot u.state (slot - 1) = .ok prevRoot ∧ prevRoot ≠ root)
    -- Tracked honest committee members of `slot`, and a balance lower bound for each.
    (voters : Finset ValidatorIndex) (balance : ValidatorIndex → Nat)
    -- Every tracked voter is honest.
    (honest : ∀ v ∈ voters, v ∈ J)
    -- Every tracked voter is assigned to a committee of `slot`.
    (assigned : ∀ v ∈ voters, ∃ index, assignment.committee v slot = some index)
    -- Every up-to-date store of a tracked voter heads `root` at the attestation deadline of `slot`.
    (heads : ∀ v ∈ voters, ∀ k,
      IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
      UpToDate config checks sources (e.world k).time ((e.world k).view v) ((e.world k).state v) →
      ∀ head, Store.getHead config ((e.world k).state v) fork = .ok head → head.root = root)
    -- At `x`, each tracked voter is in the registry with no flag in the epoch of `slot`.
    (unflagged : ∀ i ∈ voters, x.slotEpochFlags slot i = some 0)
    -- At `middle`, each tracked voter has a nonzero flag in the epoch of `slot`.
    (flagged : ∀ i ∈ voters, ∃ flags,
      (⟨endFork, middle⟩ : ForkedBeaconState preset).slotEpochFlags slot i = some flags ∧ flags ≠ 0)
    -- Before each step of the run, each tracked voter has effective balance at least `balance i`.
    (balanceLe : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ validator, u.state.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat)
    -- An assumption on signatures: each vote of a tracked voter in the slot's epoch was sent.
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
    (fun i member u w step contains data vote epochEq =>
      have voted := e.sameSlot_of_headAtDeadline run atSlot voters honest assigned heads
        signedVotes i member u w step contains data vote epochEq
      ⟨voted.1, voted.2.2⟩)
    balanceLe holds computed ends following reaches

/-- A target vote that a run includes leaves a nonzero flag at a last state in the next epoch. -/
private theorem _root_.EthLib.Consensus.Run.slotEpochFlags_of_included
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {x : ForkedBeaconState preset} {endFork : Fork} {middle : BeaconState preset endFork}
    -- The run stays in one fork.
    (run : Run config checks x ⟨endFork, middle⟩) (same : endFork = x.fork)
    -- That fork is Gloas or later.
    (gloas : .glamsterdam ≤ endFork)
    -- The run ends in the epoch after the epoch of the slot.
    {slot : Slot} (following :
      (computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch middle).toNat)
    -- The last state reads this root at the first slot of the epoch of the slot.
    {targetRoot : Root} (target :
      getBlockRoot middle (computeEpochAtSlot preset slot) = .ok targetRoot)
    -- The validator attests to that checkpoint in a block of this run.
    {i : ValidatorIndex} (included : run.IncludesTargetVote
      { epoch := computeEpochAtSlot preset slot, root := targetRoot } i) :
    -- The last state holds a nonzero flag of the validator for that epoch.
    ∃ flags, (⟨endFork, middle⟩ : ForkedBeaconState preset).slotEpochFlags slot i = some flags ∧
      flags ≠ 0 := by
  have altair : .altair ≤ endFork := Nat.le_trans (by decide) gloas
  -- Wherever the vote is included, its target flag is in the previous epoch's list at the end.
  obtain ⟨active, flags, found, set⟩ := run.targetFlag_of_included apart same altair
    following.symm.le target included
  have inside := lt_size_of_mem_getActiveValidatorIndices active
  have earlier : computeEpochAtSlot preset slot ≠ getCurrentEpoch middle :=
    UInt64.ne_of_lt (UInt64.lt_iff_toNat_lt.mpr following.le)
  have previous : computeEpochAtSlot preset slot = getPreviousEpoch middle := by
    apply UInt64.toNat_inj.mp
    rw [getPreviousEpoch_toNat]
    omega
  -- A byte with the target bit set is not zero.
  refine ⟨flags, ?_, ?_⟩
  · dsimp only at found inside
    rw [beq_eq_false_iff_ne.mpr earlier] at found
    simp only [ForkedBeaconState.slotEpochFlags, altair, inside, earlier, ↓reduceIte,
      ite_eq_left previous]
    exact found
  · intro zero
    subst flags
    exact absurd set (by decide)

/-! ## From proposal to payment -/

section SynchronousProposal

open Serialization.Ssz

variable {v : ValidatorIndex} {slot : Slot} {time n Δ : ℕ} {due : UInt64}
  {signed : SignedBeaconBlock preset fork} {root : Root}
  {anchor : Store preset}
  -- The network runs the fork choice from Gloas.
  (network : .glamsterdam ≤ fork)
  -- The anchor state and block give the initial store.
  (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
  -- All honest stores start from that anchor.
  (start : ∀ w ∈ J, e.start w = anchor)
  -- The anchor state satisfies the invariant.
  (sound : Invariant anchorState)
  -- The state is at least as recent as the anchor block.
  (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
  -- The anchor block commits to a nonzero state root.
  (nonzeroState : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
  -- The state keeps two epochs of block roots.
  (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
  -- The anchor is early enough to read the dependent root of the epoch.
  (anchorEarly : ∀ dependentSlot,
    computeShufflingDependentSlot preset (computeEpochAtSlot preset slot) = .ok dependentSlot →
      anchorBlock.slot ≤ dependentSlot)
  -- The proposer is honest.
  (proposer : v ∈ J)
  -- It sends the block at the start of the slot.
  (proposal : ProposalAt e v slot time n signed)
  -- The proposed block hashes to `root`.
  (rooted : SszType.hashTreeRoot signed.message = .ok root)
  -- Its root differs from the value for no boost.
  (nonzero : root ≠ Vector.replicate 32 0)
  -- An assumption on the proposer, which its duty implies: it sends one block for this slot.
  (uniqueSend : ∀ i (other : SignedBeaconBlock preset fork),
    e.events i = .send v (.block other) → other.message.slot = slot → other = signed)
  -- Only the named honest proposer can send its block first.
  (unforged : UnforgedProposals e)
  -- The network delivers honest messages within the delay bound.
  (sync : e.Synchronous Δ)
  -- The deadline falls `due` milliseconds after the start of the slot.
  (dueOk : getAttestationDueMs config fork = .ok due)
  -- This deadline falls within the slot.
  (inSlot : due < config.SLOT_DURATION_MS)
  -- An assumption on roots: honest stores agree on blocks they both hold through the deadline.
  (clear : ¬ HonestCollision (e := e) (time + due.toNat))
  -- Track a set of voters.
  (voters : Finset ValidatorIndex)
  -- Each tracked voter is honest.
  (honest : ∀ u ∈ voters, u ∈ J)
  -- Each voter is up to date at or after the delivery bound and strictly before the deadline.
  (processed : ∀ u ∈ voters, ∃ j, time + Δ ≤ (e.world j).time ∧
    (e.world j).time < time + due.toNat ∧
    UpToDate config checks sources (e.world j).time ((e.world j).view u) ((e.world j).state u) ∧
    -- An assumption: up-to-date honest receivers admit delayed blocks that pass validation.
    BlocksAdmitted e 0 Δ (e.world j).time ∧
    -- The same assumption for the proposal, which is fresh when sent.
    (∀ state, ((e.world j).state u).validateOnBlock config checks sources signed root = .ok state →
      ∃ after, ((e.world j).state u).onBlock config checks sources signed = .ok after) ∧
    -- An assumption: the voter has the finalized checkpoint the proposer had when sending.
    ((e.world j).state u).finalizedCheckpoint = ((e.world n).state v).finalizedCheckpoint ∧
    -- An assumption on the adversary: the voter's blocks of the slot name that proposer.
    (∀ (r : Root) (b : BeaconBlock preset fork), ((e.world j).state u).blocks[r]? = some ⟨fork, b⟩ →
      b.slot = slot → b.proposerIndex = v) ∧
    -- An assumption on roots: no held block collides with the proposal.
    ∀ b, ((e.world j).state u).blocks[root]? = some ⟨fork, b⟩ →
      SszType.hashTreeRoot b = .ok root → b = signed.message)
  -- An assumption on the head, at each earlier event where the voter lacks the proposal:
  (ancestry : ∀ u ∈ voters, ∀ m, (e.world m).time < time + due.toNat →
    let store := (e.world m).state u
    store.blocks[root]? = none →
    (∃ parent, store.blocks[signed.message.parentRoot]? = some parent) →
    store.getCurrentSlot config = .ok slot →
    -- Either the head is the parent or both descend from a block at or above the dependent slot.
    ∃ head,
      store.getHead config (config.consensusForkAtEpoch (computeEpochAtSlot preset slot)) =
        .ok head ∧
      (head.root = signed.message.parentRoot ∨ ∃ dependentSlot common block,
        computeShufflingDependentSlot preset (computeEpochAtSlot preset slot) = .ok dependentSlot ∧
        store.blocks[common]? = some block ∧ dependentSlot ≤ block.slot ∧
        store.isAncestor fork { root := head.root } { root := common } = .ok true ∧
        store.isAncestor fork { root := signed.message.parentRoot } { root := common } = .ok true))
  -- An assumption on roots: an up-to-date voter at the deadline lacks the anchor's parent.
  (atDeadline : ∀ u ∈ voters, ∀ k,
    IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
    UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) →
    let store := (e.world k).state u
    ∀ nodes, store.getFilteredNodeTree config fork = .ok nodes →
    store.blocks[anchorBlock.parentRoot]? = none ∧
      -- An assumption: once it holds and boosts the proposal, that is viable and boosted.
      (store.blocks[root]? = some ⟨fork, signed.message⟩ → store.proposerBoostRoot = root →
        { root } ∈ nodes ∧ store.shouldApplyProposerBoost config fork = .ok true ∧
        -- Its decision on the parent payload agrees with the head the proposer built on.
        (∀ parentHead extend, ((e.world n).state v).getHead config fork = .ok parentHead →
          store.shouldExtendPayload config fork signed.message.parentRoot = .ok extend →
          extend = (parentHead.payloadStatus == .full)) ∧
        -- An assumption: votes against the pending node weigh less than the boost.
        ∃ score, store.getProposerScore config = .ok score ∧
          ∀ stateFork state,
            store.checkpointState store.justifiedCheckpoint = .ok ⟨stateFork, state⟩ →
          ∀ lower, store.stakeAgainstNode fork lower state root < score.toNat))

include network anchored start sound anchorSlot nonzeroState window anchorEarly proposer proposal
  rooted nonzero uniqueSend unforged sync dueOk inSlot clear voters honest processed ancestry
  atDeadline

/-- At the deadline, every head that an up-to-date tracked voter reads has the proposal's root. -/
theorem Execution.headAtDeadline_of_synchronous_proposal :
    -- Take any tracked voter and any event at the deadline of the slot.
    ∀ u ∈ voters, ∀ k, IsAttestationDeadline fork config genesisTimeMs slot (e.world k).time →
      -- Its store is up to date.
      UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) →
      -- Every successful head read there gives the root of the proposal.
      ∀ head, Store.getHead config ((e.world k).state u) fork = .ok head → head.root = root := by
  intro u member k deadline ready head found
  have receiver := honest u member
  obtain ⟨j, arrived, early, caught, admitted, fresh, finalized, names, distinct⟩ :=
    processed u member
  -- The strict time bound puts the processing event before every event at the deadline.
  have atTime : (e.world k).time = time + due.toNat := by
    obtain ⟨begin, beginOk, rfl⟩ := proposal.atStart
    obtain ⟨begin', due', startOk, dueOk', eq⟩ := deadline
    rw [beginOk, Except.ok.injEq] at startOk
    rw [dueOk, Except.ok.injEq] at dueOk'
    rwa [← startOk, ← dueOk'] at eq
  have earlier : j < k := Nat.lt_of_not_ge fun le =>
    (Nat.not_le_of_lt early) (atTime.ge.trans (e.monotone_time le))
  -- A processing event in this interval also puts the delay below the deadline offset.
  have fits : Δ < due.toNat := Nat.lt_of_add_lt_add_left (lt_of_le_of_lt arrived early)
  have positive : 0 < due := UInt64.lt_iff_toNat_lt.mpr (sync.1.trans fits)
  -- The proposer's genesis time and the voter's clock put the deadline in the proposal slot.
  have genesis := e.genesisTimeMs_eq_of_honest start proposer proposal.genesis receiver k
  have current := getCurrentSlot_of_attestationDeadline genesis ready.1 deadline dueOk inSlot
  have forward := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored)
  -- Reachability and the two epochs of history give the voter its finalized block.
  have known := (forward j u receiver).reachable.finalized_known sound anchorSlot
    preset.slotsPerEpoch_toNat_pos window nonzeroState
  -- Synchrony delivers the parent and proposal, and the common checkpoint excludes a conflict.
  have accepted := (proposal.onBlock_ok_of_synchronous anchored start sync proposer receiver
      rooted arrived caught known admitted fresh).resolve_right fun
    | .inl conflict => conflict (finalized ▸ proposal.finalizedOnChain)
    | .inr ⟨a, ha, b, hb, i, l, hi, hl, clash⟩ =>
      clear ⟨a, ha, b, hb, i, l, hi.trans early.le, hl.trans early.le, clash⟩
  -- A collision with the proposal itself need not be a collision between two stores.
  have held := (proposal.held_of_synchronous anchored start sync proposer receiver rooted arrived
      caught accepted).resolve_right fun ⟨b, stored, different, hash⟩ =>
    different (distinct b stored hash)
  -- The anchor predates the slot, since the proposer built on an older head.
  obtain ⟨_, _, _, _, -, parentHeld, older, -⟩ := proposal.names
  have before := UInt64.lt_of_le_of_lt
    ((forward n v proposer).reachable.anchorSlot_le anchorSlot parentHeld) older
  -- Any block of the slot held by the voter therefore came from a send.
  have unique : ∀ r block, ((e.world j).state u).blocks[r]? = some block →
      block.slot = slot → r = root := by
    intro r block stored atSlot
    rcases e.exists_signed_of_blocks stored with ⟨initial, -⟩ |
        ⟨other, _, _, viewed, rfl, hash, -⟩
    · obtain ⟨_, -, blocks, -⟩ := getForkchoiceStore_maps anchored
      rw [start u receiver, blocks, Std.TreeMap.getElem?_insert] at initial
      split at initial
      · rw [← Option.some.inj initial] at atSlot
        exact (UInt64.ne_of_lt before atSlot).elim
      · simp at initial
    -- The named proposer sent the block, even if another validator relayed it to the voter.
    · have named := names r _ stored atSlot
      obtain ⟨i, sent⟩ := unforged.exists_send_of_mem_sent (e.view_subset_sent j u viewed)
        (named ▸ proposer)
      rw [named] at sent
      have same := uniqueSend i other sent atSlot
      rw [same, rooted, Except.ok.injEq] at hash
      exact hash.symm
  -- The successful head read supplies the filtered tree.
  obtain ⟨nodes, -, tree, -⟩ := Store.getHead_leaf found
  obtain ⟨unknown, conditions⟩ := atDeadline u member k deadline ready nodes tree
  -- No other block took the boost in this slot, and the dependent roots agree at admission.
  obtain ⟨lower, boosted, leaf⟩ := boosted_leaf_of_proposal anchored anchorSlot start proposer
    receiver proposal rooted nonzero dueOk positive inSlot early held
    (fun m le absent parent now =>
      ⟨e.dependentRoots_of_common anchored anchorSlot start receiver (le.trans earlier.le) unknown
        (Store.exists_computeShufflingDependentSlot slot) anchorEarly
        (ancestry u member m (lt_of_le_of_lt (e.monotone_time le) early) absent parent now),
        e.proposerBoostRoot_eq_zero_of_unique le (forward m u receiver) unique absent now⟩)
    earlier.le current unknown
  -- The voter still holds the proposal, and the boost score uses the justified state.
  have blockSlot : ForkedBeaconBlock.slot ⟨fork, signed.message⟩ = slot := proposal.inSlot
  have kept := e.blocks_of_le earlier.le held
  obtain ⟨viable, applies, payload, score, scoreOk, light⟩ := conditions kept boosted
  obtain ⟨⟨stateFork, state⟩, justified, -⟩ := bind_ok_iff.mp scoreOk
  refine Store.getHead_root_eq_of_boost_of_gloas lower network justified tree viable boosted
    applies scoreOk kept (blockSlot ▸ current) ?_ (light stateFork state justified lower) leaf found
  -- The proposer built on its head's payload node, and both stores agree on the parent block.
  intro parent extend heldParent decision
  obtain ⟨parentHead, block, chosen, -, built, status⟩ := proposal.onHead
  have agree := (e.blocksAgree_or_collision (time + due.toNat)).resolve_right clear
  have sentBy : (e.world n).time ≤ time + due.toNat :=
    proposal.atTime.le.trans (Nat.le_add_right _ _)
  have same := agree v proposer u receiver n k sentBy atTime.le _ block parent built heldParent
  rw [← same, status]
  exact payload parentHead extend chosen decision

/-- With votes at quorum included, a timely proposal's payment is released once, or cancelled. -/
theorem Execution.slotPaymentReleasedOnce_or_cancelled_of_included_votes
    -- The payment quorum is at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The run is in one fork, from Gloas on.
    {runFork : Fork} {gloas : .glamsterdam ≤ runFork}
    {first middle next : BeaconState preset runFork}
    (run : Run config checks ⟨runFork, first⟩ ⟨runFork, middle⟩)
    -- The run starts after the proposal slot.
    (started : slot < first.slot)
    -- At the start of the run, the payment of the slot has a positive amount.
    (funded : PaymentInWindow first gloas slot)
    -- An assumption: that payment names the proposer of the proposal.
    (named : ∀ position, slotPaymentPosition first slot = some position →
      (paymentAt first gloas position.toNat).proposerIndex = v)
    -- Before each step, the state reads the proposal root at the slot if it is not slot zero.
    (atSlot : ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      slot ≠ 0 → getBlockRootAtSlot u.state slot = .ok root ∧
        -- A different root at the preceding slot shows that the slot is not empty.
        ∃ prevRoot, getBlockRootAtSlot u.state (slot - 1) = .ok prevRoot ∧ prevRoot ≠ root)
    -- Every tracked voter belongs to a committee of the slot.
    (assigned : ∀ u ∈ voters, ∃ index, assignment.committee u slot = some index)
    -- The voters start with no flags for the epoch of the slot.
    (unflagged : ∀ i ∈ voters,
      (⟨runFork, first⟩ : ForkedBeaconState preset).slotEpochFlags slot i = some 0)
    -- The last state reads this root at the first slot of the proposal epoch.
    {targetRoot : Root} (target :
      getBlockRoot middle (computeEpochAtSlot preset slot) = .ok targetRoot)
    -- Each voter attests to that checkpoint in a block of this run.
    (included : ∀ i ∈ voters,
      run.IncludesTargetVote { epoch := computeEpochAtSlot preset slot, root := targetRoot } i)
    -- Give each voter a lower bound on its effective balance.
    (balance : ValidatorIndex → Nat)
    -- The bound holds before each step of the run.
    (balanceLe : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ validator, u.state.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat)
    -- Each tracked vote of the epoch in the run was sent in the execution.
    (signedVotes : HonestEpochVotesSent e run voters slot)
    -- The payment facts hold at the start of the run, as on every chain from Gloas.
    (holds : PaymentFacts first gloas)
    -- The registry of validators holds at most `2^40` entries at `middle`.
    (validatorsFit : middle.validators.data.size ≤ 2 ^ 40)
    -- The registry of builders holds at most `2^40` entries at `middle`.
    (buildersFit : (middle.builders gloas).data.size ≤ 2 ^ 40)
    -- The slot step advances from `middle` to `next`.
    (computed : advanceSlot config checks middle = .ok next)
    -- The step ends an epoch.
    (ends : next.slot % preset.SLOTS_PER_EPOCH = 0)
    -- That epoch follows the epoch of the proposal.
    (following : (computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch middle).toNat)
    -- The initial weight and the voters' stake reach the quorum read on `middle`.
    (reaches : ∀ quorum, getBuilderPaymentQuorumThreshold middle = .ok quorum → quorum.toNat ≤
      (⟨runFork, first⟩ : ForkedBeaconState preset).slotPaymentWeight slot +
        Models.stake balance voters) :
    -- Any slots and blocks from `first` to `middle` release the payments of a list.
    ∀ released queued,
      PaymentChain config checks ⟨runFork, first⟩ ⟨runFork, middle⟩ released queued →
      -- The slot step to `next` releases the payments of another list.
      ∃ more, PaymentRelease middle next gloas more ∧
      -- That list holds exactly the slots whose payments reach the quorum.
      (∀ other, other ∈ more ↔ ReachesQuorum config checks middle gloas other) ∧
      -- The payment is closed at `next`, so no later step releases it.
      ¬ PaymentOpen next gloas slot ∧
      -- Either the steps release the payment once, and queue the withdrawal read at `first`.
      (((released ++ more).count slot = 1 ∧
          openWithdrawal first gloas slot ∈ queued ++ more.map (openWithdrawal middle gloas)) ∨
      -- Or no step releases it, and the proposer is slashed at `middle`.
        (slot ∉ released ++ more ∧ slashedFlagAt middle v.toNat = some true ∧
          -- A slashing in a block of the run names the proposer.
          ∃ u w, ∃ step : Step config checks u w, run.Contains step ∧
            step.SlashingNames v.toNat)) :=
  run.slotPaymentReleasedOnce_or_cancelled_of_quorum positive twoSlots apart slot started funded
    named voters balance unflagged
    (fun i member => run.slotEpochFlags_of_included apart rfl gloas following target
      (included i member))
    (fun i member u w step contains data vote epochEq =>
      have voted := e.sameSlot_of_headAtDeadline run atSlot voters honest assigned
        (e.headAtDeadline_of_synchronous_proposal network anchored start sound anchorSlot
          nonzeroState window anchorEarly proposer proposal rooted nonzero uniqueSend unforged sync
          dueOk inSlot clear voters honest processed ancestry atDeadline)
        signedVotes i member u w step contains data vote epochEq
      ⟨voted.1, voted.2.2⟩)
    balanceLe holds validatorsFit buildersFit computed ends following reaches

variable
    -- The payment quorum is at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- The ring of RANDAO mixes holds more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {x : ForkedBeaconState preset} {endFork : Fork} {middle next : BeaconState preset endFork}
    -- The run goes from `x` to `middle`.
    (run : Run config checks x { fork := endFork, state := middle })
    -- The run starts at Gloas or later.
    (gloasStart : .glamsterdam ≤ x.fork)
    -- It ends at Gloas or later.
    {gloas : .glamsterdam ≤ endFork}
    -- The run starts after the proposal slot.
    (started : slot < x.state.slot)
    -- No payload paid the bid and no slashing cancelled it.
    (funded : 0 <
      ({ fork := endFork, state := middle } : ForkedBeaconState preset).slotPaymentAmount slot)
    -- Before each step, the state reads the proposal root at the slot if it is not slot zero.
    (atSlot : ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      slot ≠ 0 → getBlockRootAtSlot u.state slot = .ok root ∧
        -- A different root at the preceding slot shows that the slot is not empty.
        ∃ prevRoot, getBlockRootAtSlot u.state (slot - 1) = .ok prevRoot ∧ prevRoot ≠ root)
    -- Every tracked voter belongs to a committee of the slot.
    (assigned : ∀ u ∈ voters, ∃ index, assignment.committee u slot = some index)
    -- The voters start with no flags for the epoch of the slot.
    (unflagged : ∀ i ∈ voters, x.slotEpochFlags slot i = some 0)
    -- At the end of the run, each voter has a nonzero flag in that epoch.
    (flagged : ∀ i ∈ voters, ∃ flags,
      ({ fork := endFork, state := middle } : ForkedBeaconState preset).slotEpochFlags slot i =
        some flags ∧ flags ≠ 0)
    -- The last state reads this root at the first slot of the proposal epoch.
    {targetRoot : Root}
    (target : getBlockRoot middle (computeEpochAtSlot preset slot) = .ok targetRoot)
    -- Each voter attests to that checkpoint in a block of this run.
    (included : ∀ i ∈ voters,
      run.IncludesTargetVote { epoch := computeEpochAtSlot preset slot, root := targetRoot } i)
    -- Give each voter a lower bound on its effective balance.
    (balance : ValidatorIndex → Nat)
    -- The bound holds before each step of the run.
    (balanceLe : ∀ i ∈ voters, ∀ u w, ∀ step : Step config checks u w, run.Contains step →
      ∀ validator, u.state.validators.data[i.toNat]? = some validator →
        balance i ≤ validator.effectiveBalance.toNat)
    -- Each tracked vote of the epoch in the run was sent in the execution.
    (signedVotes : HonestEpochVotesSent e run voters slot)
    -- The payment facts hold just before the epoch ends.
    (holds : PaymentFacts middle gloas)
    -- The slot step advances from `middle` to `next`.
    (computed : advanceSlot config checks middle = .ok next)
    -- The step ends an epoch.
    (ends : next.slot % preset.SLOTS_PER_EPOCH = 0)
    -- That epoch follows the epoch of the proposal.
    (following : (computeEpochAtSlot preset slot).toNat + 1 = (getCurrentEpoch middle).toNat)
    -- The initial weight and the voters' stake reach the quorum read on `middle`.
    (reaches : ∀ quorum, getBuilderPaymentQuorumThreshold middle = .ok quorum →
      quorum.toNat ≤ x.slotPaymentWeight slot + Models.stake balance voters)

include positive apart run gloasStart started funded atSlot assigned unflagged balance balanceLe
  signedVotes holds computed ends following reaches

include flagged in
/-- The end of the next epoch queues the funded payment once its weight reaches the quorum. -/
theorem Execution.slotPaymentReleased_of_synchronous_proposal :
    -- The step queues the withdrawals of the released slots.
    ∃ released, PaymentRelease middle next gloas released ∧
      -- Those slots include the proposal slot.
      slot ∈ released :=
  e.slotPaymentReleased_of_headAtDeadline positive apart run gloasStart started funded atSlot
    voters balance honest assigned
    (e.headAtDeadline_of_synchronous_proposal network anchored start sound anchorSlot
      nonzeroState window anchorEarly proposer proposal rooted nonzero uniqueSend unforged sync
      dueOk inSlot clear voters honest processed ancestry atDeadline)
    unflagged flagged balanceLe signedVotes holds computed ends following reaches

include target included in
/-- Votes included by the end of the next epoch suffice to queue the funded payment at quorum.

The run stays on one fork; a run across an upgrade is not covered. -/
theorem Execution.slotPaymentReleased_of_included_votes
    -- The run stays on one fork, so no upgrade separates a vote from its end.
    (oneFork : endFork = x.fork) :
    -- The step queues the withdrawals of the released slots, including the proposal slot.
    ∃ released, PaymentRelease middle next gloas released ∧ slot ∈ released := by
  refine e.slotPaymentReleased_of_synchronous_proposal network anchored start sound anchorSlot
    nonzeroState window anchorEarly proposer proposal rooted nonzero uniqueSend unforged sync
    dueOk inSlot clear voters honest processed ancestry atDeadline positive apart run gloasStart
    started funded atSlot assigned unflagged ?_ balance balanceLe signedVotes holds computed ends
    following reaches
  intro i member
  have altair : .altair ≤ endFork := Nat.le_trans (by decide) gloas
  -- Wherever the vote is included, its target flag is in the previous epoch's list at the end.
  obtain ⟨active, flags, found, set⟩ := run.targetFlag_of_included apart oneFork altair
    following.symm.le target (included i member)
  have inside := lt_size_of_mem_getActiveValidatorIndices active
  have earlier : computeEpochAtSlot preset slot ≠ getCurrentEpoch middle :=
    UInt64.ne_of_lt (UInt64.lt_iff_toNat_lt.mpr following.le)
  have previous : computeEpochAtSlot preset slot = getPreviousEpoch middle := by
    apply UInt64.toNat_inj.mp
    rw [getPreviousEpoch_toNat]
    omega
  -- A byte with the target bit set is not zero.
  refine ⟨flags, ?_, ?_⟩
  · dsimp only at found inside
    rw [beq_eq_false_iff_ne.mpr earlier] at found
    simp only [ForkedBeaconState.slotEpochFlags, altair, inside, earlier, ↓reduceIte,
      ite_eq_left previous]
    exact found
  · intro zero
    subst flags
    exact absurd set (by decide)

end SynchronousProposal

end EthLib.Consensus.Models.Network
