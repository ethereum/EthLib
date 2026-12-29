module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
public import EthLib.Consensus.Proofs.ForkChoice.ProposerBoost
public import EthLib.Consensus.Proofs.ForkChoice.PtcRetention
public import EthLib.Consensus.Proofs.Transition.PaymentReleaseBlock
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutySupport
import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
import EthLib.Consensus.Proofs.ForkChoice.PayloadReveal
import EthLib.Consensus.Proofs.ForkChoice.VoteResidence
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Consensus.Proofs.Transition.PaymentReleaseInvariants
import EthLib.Consensus.Proofs.Transition.Slot

/-!
# Proofs: builder reveal safety in [EIP-7732]

Under synchrony, honest votes that beat all conflicts and the boost put a block on the head's chain.

The next proposer builds on its viable full node when both payload committee majorities hold.

The proposal then applies the payload and queues the builder's payment if the window holds it.

An honest attester of the next slot above that block votes for its full node or a child built on it.

After one or more skipped slots, enough votes for the full node make the proposer extend it.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Serialization.Ssz.SszType

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- The proposer's store is at the slot of the proposal when it chooses the parent. -/
theorem ProposalAt.currentSlot {v : ValidatorIndex} {next : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v next time n signed) :
    ((e.world n).state v).getCurrentSlot config = .ok next := by
  -- The store accepted the block under a fresh root, so its clock gave a current slot.
  obtain ⟨after, added⟩ := proposal.accepted
  obtain ⟨blockRoot, rooted, new⟩ := proposal.exists_fresh_root
  -- A clock that gives a slot has a positive slot duration.
  have slots : 0 < config.SLOT_DURATION_MS := by
    obtain ⟨⟨_, currentOk, -⟩, -⟩ := Store.onBlock_checks rooted new added
    exact Store.slotDuration_pos currentOk
  -- The store is at the slot `next` when it proposes.
  obtain ⟨begin, beginOk, timeEq⟩ := proposal.atStart
  exact e.getCurrentSlot_of_slot_start slots proposal.genesis beginOk
    (proposal.atTime.trans timeEq) (by rw [proposal.atTime]; exact proposal.upToDate)

/-- An honest proposer whose head goes through a full node with no child after it extends it. -/
private theorem ProposalAt.extendsPayload_of_full
    -- An honest proposal at slot `next`.
    {v : ValidatorIndex} {next : Slot} {time n : ℕ} {signed : SignedBeaconBlock preset fork}
    (proposal : ProposalAt e v next time n signed)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {root : Root} {block : BeaconBlock preset fork}
    -- The proposer holds the block at this root.
    (found : ((e.world n).state v).blocks[root]? = some block)
    -- Each known parent has a lower slot.
    (lower : ((e.world n).state v).ParentsBelow)
    -- No held child of the block sits strictly between its slot and the proposal slot.
    (last : ∀ (r : Root) (b : BeaconBlock preset fork),
      ((e.world n).state v).blocks[r]? = some b → b.parentRoot = root → b.slot < next →
        b.slot ≤ block.slot)
    -- The head goes through the full node of the block.
    (through : ∀ head, ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isAncestor head { root, payloadStatus := .full } = .ok true) :
    -- The block is the parent of the proposal.
    signed.message.parentRoot = root ∧
      -- The proposed bid builds on the block hash of the parent bid.
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  obtain ⟨head, parent, headOk, headRoot, parentFound, status⟩ := proposal.onHead
  -- The head block of the proposer duty sits strictly before the proposal slot.
  obtain ⟨h, b, _, _, read, held, earlier, -⟩ := proposal.names
  have same : h = head := Except.ok.inj (read.symm.trans headOk)
  subst h
  rw [headRoot, parentFound, Option.some.injEq] at held
  subst b
  have full := through head headOk
  -- The head descends from the full node of the block, so its walk reaches that node.
  obtain ⟨reached, reachedFound, walked⟩ := (Store.isAncestor_full_iff gloas).mp full
  obtain rfl : block = reached := Option.some.inj (found.symm.trans reachedFound)
  have atHead : ((e.world n).state v).blocks[head.root]? = some parent := headRoot ▸ parentFound
  -- If the walk takes a step, it reaches the block from a child before the proposal.
  obtain ⟨-, same | ⟨_, child, _, known, -, childRoot, -, path⟩, -⟩ :=
    Store.getAncestor_climbs (lower := lower) walked
  swap
  · have heights := path.height_le
    rw [Store.blockTree_height_of known, Store.blockTree_height_of atHead] at heights
    have before := UInt64.lt_of_le_of_lt
      (UInt64.le_iff_toNat_le.mpr (Nat.le_of_add_le_add_right heights)) earlier
    have after := lower _ child block known (by rw [childRoot]; exact found)
    exact (UInt64.not_le.mpr after (last _ _ known childRoot before)).elim
  subst head
  refine ⟨headRoot.symm, ?_⟩
  -- The parent is the block, and the head is its full node.
  rw [← headRoot, found, Option.some.injEq] at parentFound
  subst parentFound
  -- A full parent status means that the bid builds on the block hash of the parent bid.
  exact (Store.parentPayloadStatus_eq_full_iff gloas).mp status

/-- An honest proposer whose head is above a block with a timely payload builds on its full node. -/
theorem ProposalAt.extendsPayload_of_timely {anchor : Store preset fork}
    -- The anchor's store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The honest stores start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The validator `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {next : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork}
    -- That validator proposes the block `signed` at the slot `next`, at the event `n`.
    (proposal : ProposalAt e v next time n signed)
    -- The parent root of the anchor names no block of the proposer's store.
    (unknown : ((e.world n).state v).blocks[anchorBlock.parentRoot]? = none)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {root : Root} {block : BeaconBlock preset fork}
    -- The proposer's store holds a block at `root`.
    (found : ((e.world n).state v).blocks[root]? = some block)
    -- That block is of the slot just before `next`.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    {timelyVotes availableVotes : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The store holds the timeliness votes of the payload committee for the block.
    (timelyFound : (((e.world n).state v).payloadTimelinessVote gloas)[root]? = some timelyVotes)
    -- More than half of the payload committee voted that the payload came on time.
    (timely : ptcThreshold preset < timelyVotes.toList.countP (· == some true))
    -- The store holds the data availability votes of the payload committee for the block.
    (availableFound :
      (((e.world n).state v).payloadDataAvailabilityVote gloas)[root]? = some availableVotes)
    -- More than half voted that its blob data is available.
    (available : ptcThreshold preset < availableVotes.toList.countP (· == some true))
    {nodes : List ForkChoiceNode}
    -- The store computes its viable nodes.
    (tree : ((e.world n).state v).getFilteredNodeTree config = .ok nodes)
    -- Its full node is among the viable nodes.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The head of that store goes through the block; under the duty, this is the first part below.
    (through : ∀ head, ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isAncestor head { root } = .ok true) :
    -- The proposed block has the block as its parent.
    signed.message.parentRoot = root ∧
      -- Its bid builds on the block hash of the bid of the block, so its parent is full.
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  have reachable := e.reachable_of_start (start v honest ▸ Store.Reachable.anchor anchored) n
  have sum := (Uint64.addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at sum
  refine proposal.extendsPayload_of_full found (reachable.parentsBelow anchorSlot unknown) ?_
    fun head headOk =>
      reachable.isAncestor_full_getHead_of_timely anchorSlot unknown found nextOk
        proposal.currentSlot timelyFound timely availableFound available tree fullIn headOk
        (through head headOk)
  -- There is no slot between this block and the proposal.
  intro _ parent _ _ earlier
  rw [UInt64.lt_iff_toNat_lt] at earlier
  rw [UInt64.le_iff_toNat_le]
  omega

section PreviousSlot

/-! ## The next proposer's head and later honest heads

The delay bound follows [arXiv 2405.00549v4, Sections 2 and 3.1][fcr].

[fcr]: https://arxiv.org/abs/2405.00549v4
-/

/-- A slot before the slot after a vote is in no later epoch than the vote. -/
theorem not_epoch_lt_of_lt_next {slot next s : Slot}
    -- The slot `next` follows the slot `slot`.
    (nextOk : Uint64.addChecked slot 1 = .ok next)
    -- The slot `s` is before `next`.
    (before : s < next) :
    ¬ computeEpochAtSlot preset slot < computeEpochAtSlot preset s := by
  have sum := (Uint64.addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at sum
  rw [UInt64.lt_iff_toNat_lt] at before
  refine UInt64.not_lt.mpr ?_
  simpa only [computeEpochAtSlot, UInt64.le_iff_toNat_le, UInt64.toNat_div] using
    Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat) (by omega : s.toNat ≤ slot.toNat)

/-- A proposer counts a delivered vote if the voter has no duty in a later epoch before it. -/
theorem VoteAt.latestNode_at_proposal {anchor : Store preset fork}
    -- The anchor state and block give the anchor store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- All honest validators start there.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The proposer is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {slot next : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork}
    -- The validator proposes at the start of slot `next`.
    (proposal : ProposalAt e v next time n signed)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The slot after the vote is `receipt`.
    {receipt : Slot} (receiptOk : Uint64.addChecked slot 1 = .ok receipt)
    -- Event `j` is no later than the proposal.
    {j : ℕ} (later : j ≤ n)
    -- The proposer is in the slot after the vote at that event.
    (current : ((e.world j).state v).getCurrentSlot config = .ok receipt)
    -- Its store is up to date.
    (ready : UpToDate config checks sources (e.world j).time ((e.world j).view v)
      ((e.world j).state v))
    -- The execution is synchronous with delay Δ.
    {Δ : ℕ} (sync : e.Synchronous Δ)
    -- The delay fits between the attestation deadline and the next slot.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest stores have no block collision through the proposal time.
    (agree : ¬ HonestCollision (e := e) time)
    -- The duty slot has this attestation deadline.
    {d : ℕ} (deadline : IsAttestationDeadline fork config genesisTimeMs slot d)
    -- The voter is honest.
    {w : ValidatorIndex} (hwJ : w ∈ J) {c : CommitteeIndex} {k : ℕ}
    {a : Attestation preset fork} {i : IndexedAttestation preset fork}
    -- The voter sends this attestation at that deadline.
    (vote : VoteAt e w slot c d k a i)
    -- The vote passes the committee check in its target state.
    (committees : VoteCommittees (config := config) (checks := checks) ((e.world k).state w) a)
    {block : BeaconBlock preset fork}
    -- The voter has no duty in a later epoch before the proposal.
    (free : ∀ s, computeEpochAtSlot preset slot < computeEpochAtSlot preset s → s < next →
      assignment.committee w s = none)
    -- The proposer holds the voted block at receipt.
    (held : ((e.world j).state v).blocks[a.data.beaconBlockRoot]? = some block)
    -- The voted block is no later than the duty slot.
    (notFuture : block.slot ≤ slot)
    -- The proposer reads the target checkpoint of the vote on the voted block.
    (checkpoint : ((e.world j).state v).getCheckpointBlock a.data.beaconBlockRoot
      a.data.target.epoch = .ok a.data.target.root) :
    -- The attestation names the duty slot.
    a.data.slot = slot ∧
      -- If the vote supports a node, the proposer counts that node for this validator.
      ∀ node, ((e.world n).state v).getSupportedNode (LatestMessage.ofAttestation a) = .ok node →
        ((e.world n).state v).latestNode w = some node.toModel := by
  obtain ⟨dataSlot, counted, b, read, -, past, same | ⟨strict, _, _, _, assigned, -⟩⟩ :=
    vote.latest_after_receipt anchored start anchorSlot honest proposal.currentSlot
      proposal.atTime.le gloas receiptOk later current ready sync fits agree deadline hwJ
      committees held notFuture checkpoint
  · have eq : LatestMessage.ofAttestation b = LatestMessage.ofAttestation a := by
      unfold LatestMessage.ofAttestation
      rw [same]
    rw [eq] at read
    refine ⟨dataSlot, fun node supported => ?_⟩
    simp [Store.latestNode, counted, read, supported, Except.toOption]
  · rw [free _ strict past] at assigned
    contradiction

/-- A counted honest vote from after a slot supports a root on all earlier honest heads. -/
theorem latestNode_of_later_slot {anchor : Store preset fork}
    -- The anchor state and block give the initial store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest validator starts there.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- Both voter and receiver are honest.
    {v w : ValidatorIndex} (honest : v ∈ J) (receiver : w ∈ J) {k limit : ℕ}
    -- The receiver is up to date at event `k`.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- This event is within the limit.
    (bounded : (e.world k).time ≤ limit)
    -- Honest stores agree on blocks at each root through that limit.
    (agree : ¬ HonestCollision (e := e) limit)
    {root : Root} {block : BeaconBlock preset fork}
    -- The receiver holds a block at `root`.
    (known : ((e.world k).state w).blocks[root]? = some block)
    {s next : Slot} {message : LatestMessage fork}
    -- The receiver reads this latest message from the voter.
    (latest : ((e.world k).state w).latestMessages[v]? = some message)
    -- Its slot is after `s`.
    (later : s < message.slot gloas)
    -- The receiver does not count the voter as an equivocator.
    (counted : v ∉ ((e.world k).state w).equivocatingIndices)
    -- The attestation deadline is this far into the slot.
    {due first : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    -- The deadline precedes the end of the slot.
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The slot `s` has a successor.
    (nextOk : Uint64.addChecked s 1 = .ok next)
    -- The successor starts at `first`.
    (firstOk : computeTimeAtSlotMs config genesisTimeMs next = .ok first)
    -- Every earlier up-to-date honest head from then on descends from `root`.
    (safe : ∀ earlier, first.toNat ≤ earlier → earlier < (e.world k).time →
      ∀ u ∈ J, ∀ j head, (e.world j).time = earlier →
      UpToDate config checks sources (e.world j).time ((e.world j).view u)
        ((e.world j).state u) →
      ((e.world j).state u).getHead config = .ok head →
      ((e.world j).state u).isAncestor head { root } = .ok true)
    -- The voter is active and unslashed.
    {state : BeaconState preset fork} (active : v.toNat ∈ Store.voters state)
    -- Parents in the receiver's store are older than their children.
    (lower : ((e.world k).state w).ParentsBelow) :
    -- The latest vote supports the pending node of `root` or one of its descendants.
    ∃ node, ((e.world k).state w).latestNode v = some node ∧
      (Store.nodeTree lower).Ancestor (some root, none) node := by
  -- Every signed origin has a slot at least `next`, so its signing head is in the interval.
  have reach := e.reachable_of_start (start w receiver ▸ Store.Reachable.anchor anchored) k
  have member : v ∈ ((unslashedActiveBalances state).map (·.1)).toFinset := by
    have counts := (Finset.mem_filter.mp active).2
    unfold Store.counts at counts
    split at counts
    · rename_i validator found
      simp only [Bool.and_eq_true] at counts
      exact List.mem_toFinset.mpr
        (mem_unslashedActiveBalances_of_found found counts.1 (by simpa using counts.2))
    contradiction
  have supports := e.mem_supportersOf_of_latest_signed anchored start honest receiver latest counted
    ready bounded dueOk inSlot (first := first.toNat) (by
      intro b m t eq _ _ atTime
      rw [eq] at later
      change s < b.data.slot at later
      have sum := (Uint64.addChecked_ok_iff.mp nextOk).2
      simp only [UInt64.toNat_one] at sum
      have le : next ≤ b.data.slot := UInt64.le_iff_toNat_le.mpr (by
        rw [UInt64.lt_iff_toNat_lt] at later
        omega)
      obtain ⟨_, startOk, -, before⟩ := exists_timeAtSlotMs_of_le le atTime
      rw [firstOk, Except.ok.injEq] at startOk
      exact UInt64.le_iff_toNat_le.mp (startOk ▸ before)) safe known
    (reach.anchorSlot_le anchorSlot known) member
  obtain ⟨_, node, read, -, supported, descends⟩ :=
    Store.exists_of_voteCountsFor _ (Store.voteCountsFor_of_mem_supportersOf
      (supports.resolve_right agree))
  refine ⟨node.toModel, ?_,
    (Store.isAncestor_iff_of_gloas (lower := lower) gloas known descends).mp rfl⟩
  simp [Store.latestNode, counted, read, supported, Except.toOption]

/-- A duty vote or its replacement supports the block while earlier honest heads do. -/
private theorem VoteAt.latestNode_of_rank {anchor : Store preset fork}
    -- The anchor state and block give the initial store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest validator starts there.
    (start : ∀ u ∈ J, e.start u = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- From Gloas, the rank of a vote is its slot.
    (gloas : .glamsterdam ≤ fork)
    -- Both voter and receiver are honest.
    {v w : ValidatorIndex} (honest : v ∈ J) (receiver : w ∈ J) {k limit : ℕ}
    -- The receiver is up to date at event `k`.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- This event is within the limit.
    (bounded : (e.world k).time ≤ limit)
    -- Honest stores agree on blocks at each root through that limit.
    (agree : ¬ HonestCollision (e := e) limit)
    -- The voter sends an attestation for its duty at slot `s`.
    {s next : Slot} {c : CommitteeIndex} {d n : ℕ}
    {a : Attestation preset fork} {i : IndexedAttestation preset fork}
    (vote : VoteAt e v s c d n a i)
    -- The attestation names the duty slot.
    (dataSlot : a.data.slot = s)
    -- Its target epoch is the epoch of the duty slot.
    (dataEpoch : a.data.target.epoch = computeEpochAtSlot preset s)
    {block : BeaconBlock preset fork}
    -- The receiver holds the voted block.
    (known : ((e.world k).state w).blocks[a.data.beaconBlockRoot]? = some block)
    -- The block is from the duty slot.
    (atSlot : block.slot = s)
    {message : LatestMessage fork}
    -- The receiver reads this latest message from the voter.
    (latest : ((e.world k).state w).latestMessages[v]? = some message)
    -- Its rank is at least that of the duty vote.
    (rank : (LatestMessage.ofAttestation a).rank ≤ message.rank)
    -- The receiver does not count the voter as an equivocator.
    (counted : v ∉ ((e.world k).state w).equivocatingIndices)
    -- The attestation deadline is this far into the slot.
    {due first : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    -- The deadline precedes the end of the slot.
    (inSlot : due < config.SLOT_DURATION_MS)
    -- The duty slot has a successor.
    (nextOk : Uint64.addChecked s 1 = .ok next)
    -- The successor starts at `first`.
    (firstOk : computeTimeAtSlotMs config genesisTimeMs next = .ok first)
    -- Every earlier up-to-date honest head from then on descends from the voted block.
    (safe : ∀ earlier, first.toNat ≤ earlier → earlier < (e.world k).time →
      ∀ u ∈ J, ∀ j head, (e.world j).time = earlier →
      UpToDate config checks sources (e.world j).time ((e.world j).view u)
        ((e.world j).state u) →
      ((e.world j).state u).getHead config = .ok head →
      ((e.world j).state u).isAncestor head { root := a.data.beaconBlockRoot } = .ok true)
    -- The voter is active and unslashed.
    {state : BeaconState preset fork} (active : v.toNat ∈ Store.voters state)
    -- Parents in the receiver's store are older than their children.
    (lower : ((e.world k).state w).ParentsBelow) :
    -- The latest vote supports the pending node of the block or one of its descendants.
    ∃ node, ((e.world k).state w).latestNode v = some node ∧
      (Store.nodeTree lower).Ancestor (some a.data.beaconBlockRoot, none) node := by
  rw [LatestMessage.ofAttestation_rank_of_gloas gloas, dataSlot] at rank
  rcases UInt64.lt_or_eq_of_le rank with later | same
  swap
  · -- At the same rank, the two signatures target one epoch, so the vote is unchanged.
    obtain ⟨b, m, seen, rfl, signed, origin⟩ :=
      e.exists_signed_origin_of_latestMessages anchored start receiver latest
    rw [LatestMessage.ofAttestation_rank_of_gloas gloas] at same
    obtain ⟨sent, sign⟩ := vote.signed_sent anchored start honest
    have eq := Execution.data_eq_of_signed_of_target_epoch
      (UInt64.lt_of_le_of_lt UInt64.zero_le inSlot) (e.view_subset_sent k w seen) sent
      signed sign honest (by rw [origin.targetEpoch, dataEpoch, same])
    have unchanged : LatestMessage.ofAttestation b = LatestMessage.ofAttestation a := by
      unfold LatestMessage.ofAttestation
      rw [eq]
    rw [unchanged] at latest
    have pending := Store.getSupportedNode_of_same_slot (message := LatestMessage.ofAttestation a)
      gloas known (UInt64.le_of_eq (dataSlot.trans atSlot.symm))
    refine ⟨(some a.data.beaconBlockRoot, none), ?_, .refl _⟩
    simp [Store.latestNode, counted, latest, pending, Except.toOption, ForkChoiceNode.toModel,
      PayloadStatus.toStatus, show (LatestMessage.ofAttestation a).root = a.data.beaconBlockRoot
        from rfl]
  -- A replacement has a later slot.
  exact latestNode_of_later_slot anchored start anchorSlot gloas honest receiver ready bounded agree
    known latest (by simpa [LatestMessage.rank, gloas] using later) counted dueOk inSlot nextOk
    firstOk safe active lower

/-- Votes for a block and a stake lead below a base keep it on one later honest head.

The votes are honest ones from its slot or later, or any that the store counts for the block.

Earlier honest heads from the next slot on must keep the block.

This head must descend from the base. -/
theorem isAncestor_honest_head_of_votes {anchor : Store preset fork}
    -- The anchor block and state give the initial store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts there.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The execution is synchronous with delay `Δ`.
    {Δ : ℕ} (sync : e.Synchronous Δ)
    -- The delay fits between the attestation deadline and the next slot.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest stores agree on blocks at each root through the time limit.
    {limit : ℕ} (consistent : ¬ HonestCollision (e := e) limit)
    -- This validator is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {n : ℕ}
    -- Its store follows the genesis time.
    (genesis : ((e.world n).state v).genesisTimeMs = genesisTimeMs)
    {root : Root} {block : BeaconBlock preset fork} {s next : Slot} {first : UInt64}
    -- The block is of slot `s`.
    (inSlot : block.slot = s)
    -- That slot has a successor.
    (nextOk : Uint64.addChecked s 1 = .ok next)
    -- The successor starts at `first`.
    (firstOk : computeTimeAtSlotMs config genesisTimeMs next = .ok first)
    -- The slot of the block has this attestation deadline.
    {d : ℕ} (deadline : IsAttestationDeadline fork config genesisTimeMs s d)
    {target : Root} {voters : Finset ValidatorIndex}
    -- These honest voters name the block at that deadline.
    (votes : ∀ w ∈ voters, w ∈ J ∧ ∃ c m a i, VoteAt e w s c d m a i ∧
      a.data.beaconBlockRoot = root ∧
      -- Their votes share a target root and pass the committee check.
      a.data.target.root = target ∧
      VoteCommittees (config := config) (checks := checks) ((e.world m).state w) a)
    -- The receiver is honest.
    {u : ValidatorIndex} (hu : u ∈ J) {k : ℕ} {head : ForkChoiceNode}
    -- The event is by the limit.
    (bounded : (e.world k).time ≤ limit)
    -- The receiver is up to date there.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- This is its head.
    (headOk : ((e.world k).state u).getHead config = .ok head)
    -- Earlier honest heads from the next slot on descend from the block.
    (safe : ∀ earlier, first.toNat ≤ earlier → earlier < (e.world k).time →
      ∀ x ∈ J, ∀ l h, (e.world l).time = earlier →
      UpToDate config checks sources (e.world l).time ((e.world l).view x)
        ((e.world l).state x) →
      ((e.world l).state x).getHead config = .ok h →
      ((e.world l).state x).isAncestor h { root } = .ok true)
    -- The receiver was up to date at the slot boundary, at or before this event.
    (receives : ∃ j ≤ k, (e.world j).time = first.toNat ∧
      UpToDate config checks sources (e.world j).time ((e.world j).view u)
        ((e.world j).state u) ∧
      -- It then held the block and read the same target on it.
      ((e.world j).state u).blocks[root]? = some block ∧
      ((e.world j).state u).getCheckpointBlock root (computeEpochAtSlot preset s) = .ok target)
    -- The parent root of the anchor names no block there.
    (absent : ((e.world k).state u).blocks[anchorBlock.parentRoot]? = none)
    -- The head descends from the base.
    {base : Root} (through : ((e.world k).state u).isAncestor head { root := base } = .ok true)
    -- The block is the base or descends from it.
    (above : ∀ lower : ((e.world k).state u).ParentsBelow,
      (Store.nodeTree lower).Ancestor (some base, none) (some root, none))
    {ns : List ForkChoiceNode} {status : PayloadStatus} {justified : BeaconState preset fork}
    -- The receiver computes its viable nodes.
    (filtered : ((e.world k).state u).getFilteredNodeTree config = .ok ns)
    -- The block has a viable node, with any payload status.
    (viable : { root, payloadStatus := status } ∈ ns)
    -- The receiver reads its justified state.
    (read : ((e.world k).state u).checkpointState ((e.world k).state u).justifiedCheckpoint =
      .ok justified)
    {supporters : Finset ValidatorIndex}
    -- Each supporter is a voter, or honest with a latest vote after the slot of the block.
    (kinds : ∀ w ∈ supporters, w ∈ voters ∨
      (w ∈ J ∧ ∃ message, ((e.world k).state u).latestMessages[w]? = some message ∧
        block.slot < message.slot gloas) ∨
      -- Or its latest vote is known to support the block.
      ∀ lower : ((e.world k).state u).ParentsBelow, ∃ node,
        ((e.world k).state u).latestNode w = some node ∧
        (Store.nodeTree lower).Ancestor (some root, none) node)
    -- The supporters are active and unslashed in the justified state.
    (eligible : supporters.image UInt64.toNat ⊆ Store.voters justified)
    -- Their stake exceeds the conflicting stake below the base plus the applicable boost.
    (heavier : ∀ lower, ((e.world k).state u).stakeAgainstNodeBelow lower justified base root +
      ((e.world k).state u).boostScoreOfGloas config gloas <
        stake (balanceAt justified) (supporters.image UInt64.toNat)) :
    -- The head passes through the pending node of the block.
    ((e.world k).state u).isAncestor head { root } = .ok true := by
  obtain ⟨_, due, beginOk, dueOk, -⟩ := id deadline
  have inside := fits.due_lt_slot nextOk beginOk firstOk dueOk
  have late := fits.before_boundary nextOk beginOk firstOk deadline
  have slots := UInt64.lt_of_le_of_lt UInt64.zero_le inside
  have nextLt : s < next := by
    have step := (Uint64.addChecked_ok_iff.mp nextOk).2
    simp only [UInt64.toNat_one] at step
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  obtain ⟨j, earlier, atFirst, processed, stored, checkpoint⟩ := receives
  have held := e.blocks_of_le earlier stored
  have boundary := e.getCurrentSlot_of_slot_start slots
    (e.genesisTimeMs_eq_of_honest start honest genesis hu j) firstOk atFirst processed
  have forward := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored) k u hu
  obtain ⟨current, currentOk⟩ := forward.exists_getCurrentSlot slots
  have after : block.slot < current := by
    rw [inSlot]
    exact UInt64.lt_of_lt_of_le nextLt (e.currentSlot_le_of_time_le start hu hu
      (e.monotone_time earlier) ready boundary currentOk)
  have lower := forward.reachable.parentsBelow anchorSlot absent
  refine Store.isAncestor_getHead_of_stakeAgainstNodeBelow_add_lt_of_gloas lower gloas read filtered
    viable held (above lower) currentOk after eligible ?_ (heavier lower) headOk
    through
  intro index member
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp member
  have counted : ∀ w ∈ J, ∀ l, w ∉ ((e.world l).state u).equivocatingIndices :=
    fun w hwJ l mem => e.equivocatingIndices_honest slots (fun x hx y hy => by
      simp [start x hx, Store.getForkchoiceStore_equivocatingIndices anchored] at hy)
      l hu w mem hwJ
  rw [show w.toNat.toUInt64 = w from UInt64.ofNat_toNat]
  rcases kinds w hw with fromVoters | ⟨hwJ, message, latest, later⟩ | known
  rotate_left
  · -- A supporter with a later vote signed it from a head in the interval.
    exact latestNode_of_later_slot anchored start anchorSlot gloas hwJ hu ready bounded
      consistent held latest (inSlot ▸ later) (counted w hwJ k) dueOk inside nextOk firstOk safe
      (eligible member) lower
  · exact known lower
  obtain ⟨hwJ, c, m, a, i, vote, voted, targetEq, committees⟩ := votes w fromVoters
  obtain ⟨dataSlot, dataEpoch, -⟩ :=
    vote.data_head anchored anchorSlot start hwJ deadline dueOk inside
  -- Delivery gives a lower bound on the rank of the latest message at this event.
  have received := vote.recorded_at_next_slot (last := limit) (endpoint := k) sync anchored
    start hwJ hu committees dataSlot nextOk boundary (by rw [atFirst]; exact late.le) processed
    (counted w hwJ j) earlier ((e.monotone_time earlier).trans bounded) (voted ▸ stored)
    (UInt64.le_of_eq inSlot) (by rwa [voted, dataEpoch, targetEq])
  obtain ⟨message, latest, rank⟩ := received.resolve_right consistent
  rw [← voted]
  exact vote.latestNode_of_rank anchored start anchorSlot gloas hwJ hu ready bounded consistent
    dataSlot dataEpoch (voted ▸ held) inSlot latest rank (counted w hwJ k) dueOk inside
    nextOk firstOk (voted ▸ safe) (eligible member) lower

/-- Honest votes for a block and a lasting stake lead below a base keep it on later honest heads.

In each store the head descends from the base there, and the lead counts only conflicts below it. -/
theorem isAncestor_on_honest_heads_of_votes {anchor : Store preset fork}
    -- The anchor block and state give the initial store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts there.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The execution is synchronous with delay `Δ`.
    {Δ : ℕ} (sync : e.Synchronous Δ)
    -- The delay fits between the attestation deadline and the next slot.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest stores agree on blocks at each root through the time limit.
    {limit : ℕ} (consistent : ¬ HonestCollision (e := e) limit)
    -- This validator is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {n : ℕ}
    -- Its store follows the genesis time.
    (genesis : ((e.world n).state v).genesisTimeMs = genesisTimeMs)
    {root : Root} {block : BeaconBlock preset fork} {s next : Slot} {first : UInt64}
    -- The block is of slot `s`.
    (inSlot : block.slot = s)
    -- That slot has a successor.
    (nextOk : Uint64.addChecked s 1 = .ok next)
    -- The successor starts at `first`.
    (firstOk : computeTimeAtSlotMs config genesisTimeMs next = .ok first)
    -- The slot of the block has this attestation deadline.
    {d : ℕ} (deadline : IsAttestationDeadline fork config genesisTimeMs s d)
    {target : Root} {voters : Finset ValidatorIndex}
    -- These honest voters name the block at that deadline.
    (votes : ∀ w ∈ voters, w ∈ J ∧ ∃ c m a i, VoteAt e w s c d m a i ∧
      a.data.beaconBlockRoot = root ∧
      -- Their votes share a target root and pass the committee check.
      a.data.target.root = target ∧
      VoteCommittees (config := config) (checks := checks) ((e.world m).state w) a)
    -- Each receiver was up to date at the slot boundary, at or before the event in question.
    (receivers : ∀ u ∈ J, ∀ k, first.toNat ≤ (e.world k).time → (e.world k).time ≤ limit →
      UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) →
      ∃ j ≤ k, (e.world j).time = first.toNat ∧
        UpToDate config checks sources (e.world j).time ((e.world j).view u)
          ((e.world j).state u) ∧
        -- It then held the block and read the same target on it.
        ((e.world j).state u).blocks[root]? = some block ∧
        ((e.world j).state u).getCheckpointBlock root (computeEpochAtSlot preset s) = .ok target)
    -- At each such event the block has a viable node and its voters lead below a base.
    (lead : ∀ u ∈ J, ∀ k, first.toNat ≤ (e.world k).time → (e.world k).time ≤ limit →
      UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) →
      let store := (e.world k).state u
      -- The parent root of the anchor names no block there.
      store.blocks[anchorBlock.parentRoot]? = none ∧
      -- The head descends from the base, and the block is the base or descends from it.
      ∃ base, (∀ head, store.getHead config = .ok head →
          store.isAncestor head { root := base } = .ok true) ∧
        (∀ lower : store.ParentsBelow,
          (Store.nodeTree lower).Ancestor (some base, none) (some root, none)) ∧
        -- Some node of the block is viable, with any payload status.
        ∃ ns status justified, store.getFilteredNodeTree config = .ok ns ∧
          { root, payloadStatus := status } ∈ ns ∧
          -- The receiver reads its justified state.
          store.checkpointState store.justifiedCheckpoint = .ok justified ∧
          ∃ supporters : Finset ValidatorIndex,
            -- Each supporter is a voter, or honest with a latest vote after the slot of the block.
            (∀ w ∈ supporters, w ∈ voters ∨
              w ∈ J ∧ ∃ message, store.latestMessages[w]? = some message ∧
                block.slot < message.slot gloas) ∧
            -- The supporters are active and unslashed in the justified state.
            supporters.image UInt64.toNat ⊆ Store.voters justified ∧
            -- Their stake exceeds the conflicting stake below the base plus the applicable boost.
            ∀ lower, store.stakeAgainstNodeBelow lower justified base root +
              store.boostScoreOfGloas config gloas <
                stake (balanceAt justified) (supporters.image UInt64.toNat)) :
    -- Take any head of an up-to-date honest receiver from the next slot through the limit.
    ∀ u ∈ J, ∀ k head, first.toNat ≤ (e.world k).time → (e.world k).time ≤ limit →
      UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) →
      ((e.world k).state u).getHead config = .ok head →
      -- Its chain passes through the pending node of the block.
      ((e.world k).state u).isAncestor head { root } = .ok true := by
  intro u hu k head fromFirst bounded ready headOk
  -- A replacement vote comes from a strictly earlier head, even at a slot boundary.
  induction atTime : (e.world k).time using Nat.strong_induction_on generalizing u k head with
  | _ t ih =>
  obtain ⟨absent, base, through, above, ns, status, justified, filtered, viable, read, supporters,
    kinds, eligible, heavier⟩ := lead u hu k fromFirst bounded ready
  exact isAncestor_honest_head_of_votes anchored start anchorSlot gloas sync fits consistent honest
    genesis inSlot nextOk firstOk deadline votes hu bounded ready headOk
    -- Earlier honest heads in the interval descend from the block, by induction.
    (fun r firstLe lt x hx l h equal updated computed =>
      ih r (by omega) x hx l h (by omega) (by omega) updated computed equal)
    (receivers u hu k fromFirst bounded ready) absent (through head headOk) above filtered viable
    read (fun w hw => (kinds w hw).imp_right .inl) eligible heavier

variable {anchor : Store preset fork}
  -- The anchor block and state give the initial store.
  (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
  -- Each honest store starts there.
  (start : ∀ w ∈ J, e.start w = anchor)
  -- The anchor block is no later than the anchor state.
  (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
  -- Validator `v` is honest.
  {v : ValidatorIndex} (honest : v ∈ J) {next : Slot} {time n : ℕ}
  {signed : SignedBeaconBlock preset fork}
  -- The proposer sends `signed` at the start of slot `next`, at event `n`.
  (proposal : ProposalAt e v next time n signed)
  -- No block in that store has the parent root of the anchor.
  (unknown : ((e.world n).state v).blocks[anchorBlock.parentRoot]? = none)
  -- From Gloas, the proposer holds the block at `root`.
  {gloas : .glamsterdam ≤ fork} {root : Root} {block : BeaconBlock preset fork}
  (found : ((e.world n).state v).blocks[root]? = some block)
  -- The slot of the block immediately precedes the proposal.
  (nextOk : Uint64.addChecked block.slot 1 = .ok next)
  -- The execution is synchronous with delay `Δ`.
  {Δ : ℕ} (sync : e.Synchronous Δ)
  -- The delay fits between the attestation deadline and the next slot.
  (fits : DelayFits fork config genesisTimeMs Δ)
  -- No two honest stores hold different blocks at one root through proposal time.
  (agree : ¬ HonestCollision (e := e) time)
  -- The voters send their attestations at the deadline of the block's slot.
  {d : ℕ} (deadline : IsAttestationDeadline fork config genesisTimeMs block.slot d)
  -- These honest validators vote for the block and pass the committee check.
  {backers : Finset ValidatorIndex}
  (votes : ∀ w ∈ backers, w ∈ J ∧ ∃ c k a i,
    VoteAt e w block.slot c d k a i ∧ a.data.beaconBlockRoot = root ∧
    VoteCommittees (config := config) (checks := checks) ((e.world k).state w) a ∧
    -- The proposer reads the same target checkpoint on that block.
    ((e.world n).state v).getCheckpointBlock root a.data.target.epoch = .ok a.data.target.root)
  -- The proposer holds the state of its justified checkpoint.
  {state : BeaconState preset fork}
  (stateOk : ((e.world n).state v).checkpointState
    ((e.world n).state v).justifiedCheckpoint = .ok state)
  -- Each voter is active and unslashed in that state.
  (active : backers.image UInt64.toNat ⊆ Store.voters state)
  -- Their stake exceeds all conflicting stake plus the boost, even if a rival gets it.
  --
  -- The bound is read under the parent bound, which the proof derives from the context.
  (margin : ∀ lower, ((e.world n).state v).stakeAgainstNode lower state root +
    ((e.world n).state v).boostScoreOfGloas config gloas <
      stake (balanceAt state) (backers.image UInt64.toNat))
  -- These are the viable nodes at the proposal event.
  {nodes : List ForkChoiceNode}
  (tree : ((e.world n).state v).getFilteredNodeTree config = .ok nodes)

include anchored start anchorSlot honest proposal unknown found nextOk sync fits agree deadline
  votes stateOk active margin tree

/-- Enough honest votes put the previous slot's block on the chain of the proposer's head. -/
theorem ProposalAt.isAncestor_getHead_of_votes
    -- The block has a viable node, with any payload status.
    {status : PayloadStatus} (viable : { root, payloadStatus := status } ∈ nodes) :
    -- Every head the proposer computes at this event descends from the pending node.
    ∀ head, ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isAncestor head { root } = .ok true := by
  intro head headOk
  have reach := e.reachable_of_start (start v honest ▸ Store.Reachable.anchor anchored) n
  have lower := reach.parentsBelow anchorSlot unknown
  have current := proposal.currentSlot
  -- The slot of the proposal is one more than the slot of the block.
  have sum := (Uint64.addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at sum
  have after : block.slot < next := UInt64.lt_iff_toNat_lt.mpr (by omega)
  refine Store.isAncestor_getHead_of_stakeAgainstNode_add_lt_of_gloas lower gloas stateOk tree
    viable found current after active ?_ (margin lower) headOk
  intro j member
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp member
  obtain ⟨hwJ, c, k, a, i, vote, rootEq, committees, checkpoint⟩ := votes w hw
  have held : ((e.world n).state v).blocks[a.data.beaconBlockRoot]? = some block := rootEq ▸ found
  obtain ⟨dataSlot, latest⟩ := vote.latestNode_at_proposal anchored start anchorSlot honest
    proposal gloas nextOk le_rfl current (by rw [proposal.atTime]; exact proposal.upToDate)
    sync fits agree deadline hwJ committees
    (fun _ lo hi => absurd lo (not_epoch_lt_of_lt_next nextOk hi)) held (UInt64.le_refl _)
    (by rwa [rootEq])
  -- A vote cast in the block's own slot supports its pending node.
  have pending := Store.getSupportedNode_of_same_slot (message := LatestMessage.ofAttestation a)
    gloas held (UInt64.le_of_eq dataSlot)
  refine ⟨(some root, none), ?_, .refl _⟩
  rw [show w.toNat.toUInt64 = w from UInt64.ofNat_toNat, latest _ pending]
  exact congrArg (fun r => some (some r, none)) rootEq

/-- With enough honest votes for the block, the proposer builds on its timely payload. -/
theorem ProposalAt.extendsPayload_of_timely_of_votes
    {tv av : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The proposer holds the timeliness votes for the block.
    (times : (((e.world n).state v).payloadTimelinessVote gloas)[root]? = some tv)
    -- More than half the committee voted that the payload was timely.
    (timely : ptcThreshold preset < tv.toList.countP (· == some true))
    -- The proposer holds the data availability votes.
    (data : (((e.world n).state v).payloadDataAvailabilityVote gloas)[root]? = some av)
    -- More than half voted that the data was available.
    (available : ptcThreshold preset < av.toList.countP (· == some true))
    -- The full node is viable.
    (fullIn : { root, payloadStatus := .full } ∈ nodes) :
    -- The proposer names the block as parent.
    signed.message.parentRoot = root ∧
      -- The new bid builds on the payload of that block.
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  -- First select the branch by stake, then use the two majorities to select the payload.
  have through := proposal.isAncestor_getHead_of_votes anchored start anchorSlot honest unknown
    found nextOk sync fits agree deadline votes stateOk active margin tree fullIn
  exact proposal.extendsPayload_of_timely anchored start anchorSlot honest unknown found nextOk
    times timely data available tree fullIn through

/-- The next honest proposer extends the payload when both majorities survive later votes. -/
theorem ProposalAt.extendsPayload_of_ptcSends
    -- The network delivers within `delay` after the stabilization time `GST`.
    {GST delay k : ℕ} (delivery : e.PartiallySynchronous GST delay)
    -- Event k is no later than the proposal.
    (later : k ≤ n)
    -- The proposer was up to date at k.
    (ready : UpToDate config checks sources (e.world k).time ((e.world k).view v)
      ((e.world k).state v))
    {voted : BeaconState preset fork}
    -- It held the state of the voted block.
    (held : ((e.world k).state v).blockStates[root]? = some voted)
    -- The voted state has the slot of the block.
    (slot : voted.slot = block.slot)
    {ptc : PayloadTimelinessCommittee preset}
    -- The state gives the payload committee for that slot.
    (seats : getPtc config voted gloas block.slot = .ok ptc)
    -- Timely positive timeliness sends, with a bound on later negative votes.
    (times : PtcSupport e gloas v root voted ptc GST delay k n .timeliness)
    -- More than half the positions retain a positive timeliness vote.
    (timely : ptcThreshold preset < times.retained.card)
    -- Timely positive availability sends, possibly from other positions, with their own bound.
    (data : PtcSupport e gloas v root voted ptc GST delay k n .availability)
    -- More than half retain a positive availability vote.
    (available : ptcThreshold preset < data.retained.card)
    -- The full node is viable, so the proposer verified the payload.
    (fullIn : { root, payloadStatus := .full } ∈ nodes) :
    -- The proposal names the block as parent.
    signed.message.parentRoot = root ∧
      -- Its bid builds on the payload.
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  have initial : Store.Reachable config anchorState anchorBlock (e.start v) :=
    start v honest ▸ Store.Reachable.anchor anchored
  rw [← slot] at seats
  obtain ⟨_, timelinessRead, -, timelinessCount⟩ :=
    times.votes_of_partiallySynchronous delivery honest initial ready held seats later
  obtain ⟨_, availabilityRead, -, availabilityCount⟩ :=
    data.votes_of_partiallySynchronous delivery honest initial ready held seats later
  exact proposal.extendsPayload_of_timely_of_votes anchored start anchorSlot honest unknown found
    nextOk sync fits agree deadline votes stateOk active margin tree timelinessRead
    (timely.trans_le timelinessCount) availabilityRead (available.trans_le availabilityCount)
    fullIn

omit agree in
/-- A lasting honest stake lead keeps the child and the parent's full node on later honest heads. -/
theorem ProposalAt.isAncestor_full_on_honest_heads_of_timely_of_votes
    {tv av : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The proposer holds the timeliness votes for the parent payload.
    (times : (((e.world n).state v).payloadTimelinessVote gloas)[root]? = some tv)
    -- More than half the committee voted that the payload came on time.
    (timely : ptcThreshold preset < tv.toList.countP (· == some true))
    -- The proposer holds the votes on data availability.
    (data : (((e.world n).state v).payloadDataAvailabilityVote gloas)[root]? = some av)
    -- More than half the committee voted that the data was available.
    (available : ptcThreshold preset < av.toList.countP (· == some true))
    -- The full parent node is viable at the proposal.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- Honest stores agree on blocks at each root through the time limit.
    {limit : ℕ} (consistent : ¬ HonestCollision (e := e) limit)
    {following : Slot} {first : UInt64}
    -- The proposal slot has a successor.
    (succ : Uint64.addChecked next 1 = .ok following)
    -- The successor starts at `first`.
    (firstOk : computeTimeAtSlotMs config genesisTimeMs following = .ok first)
    -- The proposal slot has this attestation deadline.
    {dueTime : ℕ} (dueAt : IsAttestationDeadline fork config genesisTimeMs next dueTime)
    {child target : Root} {voters : Finset ValidatorIndex}
    -- These honest voters name the proposed child at that deadline.
    (childVotes : ∀ w ∈ voters, w ∈ J ∧ ∃ c m a i, VoteAt e w next c dueTime m a i ∧
      a.data.beaconBlockRoot = child ∧
      -- Their votes share a target root and pass the committee check.
      a.data.target.root = target ∧
      VoteCommittees (config := config) (checks := checks) ((e.world m).state w) a)
    -- Each receiver was up to date at the slot boundary, at or before the event in question.
    (receivers : ∀ u ∈ J, ∀ k, first.toNat ≤ (e.world k).time → (e.world k).time ≤ limit →
      UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) →
      ∃ j ≤ k, (e.world j).time = first.toNat ∧
        UpToDate config checks sources (e.world j).time ((e.world j).view u)
          ((e.world j).state u) ∧
        -- It then held the proposal at the voted root and read the same target on it.
        ((e.world j).state u).blocks[child]? = some signed.message ∧
        ((e.world j).state u).getCheckpointBlock child (computeEpochAtSlot preset next) =
          .ok target)
    -- At each such event the child has a viable node and the voters retain a strict lead.
    (lead : ∀ u ∈ J, ∀ k, first.toNat ≤ (e.world k).time → (e.world k).time ≤ limit →
      UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) →
      let s := (e.world k).state u
      -- The parent root of the anchor names no block there.
      s.blocks[anchorBlock.parentRoot]? = none ∧
      -- The child can have any payload status.
      ∃ ns status justified, s.getFilteredNodeTree config = .ok ns ∧
        { root := child, payloadStatus := status } ∈ ns ∧
        -- The receiver reads its justified state.
        s.checkpointState s.justifiedCheckpoint = .ok justified ∧
        ∃ supporters : Finset ValidatorIndex,
          -- Each supporter is a voter, or honest with a latest vote after the proposal slot.
          (∀ w ∈ supporters, w ∈ voters ∨
            w ∈ J ∧ ∃ message, s.latestMessages[w]? = some message ∧ next < message.slot gloas) ∧
          -- The supporters are active and unslashed in the justified state.
          supporters.image UInt64.toNat ⊆ Store.voters justified ∧
          -- Their stake exceeds all conflicting stake plus the applicable boost.
          ∀ lower, s.stakeAgainstNode lower justified child +
            s.boostScoreOfGloas config gloas <
              stake (balanceAt justified) (supporters.image UInt64.toNat)) :
    -- Take any head of an up-to-date honest receiver from the following slot through the limit.
    ∀ u ∈ J, ∀ k head, first.toNat ≤ (e.world k).time → (e.world k).time ≤ limit →
      UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) →
      ((e.world k).state u).getHead config = .ok head →
      -- Its chain passes through the pending node of the child.
      ((e.world k).state u).isAncestor head { root := child } = .ok true ∧
      -- It passes through the full node of the parent.
      ((e.world k).state u).isAncestor head { root, payloadStatus := .full } = .ok true := by
  obtain ⟨_, beginOk, timeEq⟩ := proposal.atStart
  have slots := Store.slotDuration_pos proposal.currentSlot
  have nextLt : next < following := by
    have step := (Uint64.addChecked_ok_iff.mp succ).2
    simp only [UInt64.toNat_one] at step
    exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  have agreeOn := (e.blocksAgree_or_collision limit).resolve_right consistent
  intro u hu k head fromFirst bounded ready headOk
  -- The proposer built on the full parent before the interval began.
  have before : time ≤ limit := by
    have earlier := fits.start_add_lt_of_lt slots nextLt beginOk firstOk
    omega
  have prior := e.not_honestCollision_of_agree (time := time) fun a ha b hb i j hi hj =>
    agreeOn a ha b hb i j (hi.trans before) (hj.trans before)
  obtain ⟨parentEq, bid⟩ := proposal.extendsPayload_of_timely_of_votes anchored start anchorSlot
    honest unknown found nextOk sync fits prior deadline votes stateOk active margin tree
    times timely data available fullIn
  -- The child stays on the head, with the justified block of each store as the base.
  have through := isAncestor_on_honest_heads_of_votes anchored start anchorSlot gloas sync fits
    consistent honest proposal.genesis proposal.inSlot succ firstOk dueAt childVotes receivers
    (fun u hu k fromFirst bounded ready => by
      obtain ⟨absent, ns, status, justified, filtered, viable, read, supporters, kinds, eligible,
        heavier⟩ := lead u hu k fromFirst bounded ready
      exact ⟨absent, ((e.world k).state u).justifiedCheckpoint.root,
        fun _ => Store.isAncestor_getHead,
        fun lower => Models.ForkChoice.BlockTree.payloadTree_ancestor_none_of
          (Store.filterNodeTree_root_ancestor lower filtered _ viable),
        ns, status, justified, filtered, viable, read, supporters,
        fun w hw => (kinds w hw).imp_right fun ⟨hwJ, message, latest, later⟩ =>
          ⟨hwJ, message, latest, proposal.inSlot.symm ▸ later⟩, eligible,
        fun lower => (Nat.add_le_add_right Store.stakeAgainstNodeBelow_le _).trans_lt
          (heavier lower)⟩)
    u hu k head fromFirst bounded ready headOk
  obtain ⟨j, earlier, -, -, stored, -⟩ := receivers u hu k fromFirst bounded ready
  have held := e.blocks_of_le earlier stored
  have reach := e.reachable_of_start (start u hu ▸ Store.Reachable.anchor anchored) k
  -- The receiver holds the same parent as the proposer, so the child's bid selects full there.
  have distinct : signed.message ≠ anchorBlock := by
    intro same
    rw [same] at parentEq
    rw [← parentEq, unknown] at found
    contradiction
  obtain ⟨parent, parentFound, parentLt⟩ := reach.parent_of_ne_anchor anchorSlot held distinct
  rw [parentEq] at parentFound
  have same := agreeOn u hu v honest k n bounded (proposal.atTime.le.trans before) root parent block
    parentFound found
  subst parent
  have walk := Store.getAncestor_parent_of_slot_lt (node := { root := child }) held
    (parentEq ▸ parentFound) parentLt
  rw [parentEq, (Store.parentPayloadStatus_eq_full_iff gloas).mpr bid] at walk
  exact ⟨through, Store.isAncestor_trans held parentFound through
    (Store.isAncestor_of_getAncestor walk)⟩

end PreviousSlot

section Helpers

/-- For a block other than the anchor, its stored state holds its bid at the slot of its header. -/
private theorem stored_latestBid
    -- The store, block root, block and stored state.
    {s : Store preset fork} {r : Root} {parent : BeaconBlock preset fork}
    {post : BeaconState preset fork}
    -- The store is reachable from the anchor.
    (reach : s.Reachable config anchorState anchorBlock)
    -- The block is stored at `r` and differs from the anchor block.
    (found : s.blocks[r]? = some parent) (other : parent ≠ anchorBlock)
    -- The store holds `post` at `r`.
    (held : s.blockStates[r]? = some post)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) :
    -- The latest bid of `post` is the bid of the block, at the slot of the latest header.
    post.latestExecutionPayloadBid gloas = (parent.body.signedExecutionPayloadBid gloas).message ∧
      (post.latestExecutionPayloadBid gloas).slot = post.latestBlockHeader.slot := by
  obtain ⟨kept, keptHeld, -, history⟩ := reach.blockStatesFromParents found
  obtain rfl : kept = post := Option.some.inj (keptHeld.symm.trans held)
  obtain ⟨_, _, _, _, -, msg, -, ok⟩ := history other
  obtain ⟨run, rfl⟩ := stateTransition_steps ok
  have processed := run.block.processedOk
  rw [msg] at processed
  exact ⟨reach.blockState_latestBid found held other gloas,
    latestExecutionPayloadBid_slot_processBlock gloas processed⟩

/-- Empty slots keep the slot of the latest block header. -/
private theorem processSlots_latestBlockHeader_slot {post pre : BeaconState preset fork}
    {slot : Slot} (ok : processSlots config checks post slot = .ok pre) :
    pre.latestBlockHeader.slot = post.latestBlockHeader.slot := by
  refine invariant_of_processSlots
    (fun t => t.latestBlockHeader.slot = post.latestBlockHeader.slot)
    (fun same step => ?_) rfl ok
  obtain ⟨_, cached, -, -, header, -⟩ := advanceSlot_cachedRoots step
  rw [header, (builderFrame_processSlot cached).headerSlot, same]

/-- Builder debt covered at the anchor stays covered in each stored state with small registries. -/
private theorem builderDebtCovered_of_stored
    -- The store, a root, and the fork, Gloas or later.
    {s : Store preset fork} {r : Root} {gloas : .glamsterdam ≤ fork}
    -- The store is reachable from the anchor.
    (reach : s.Reachable config anchorState anchorBlock)
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The builder debt invariant holds at the anchor state.
    (debt : BuilderDebtCovered anchorState gloas)
    -- The store holds `post` at `r`.
    {post : BeaconState preset fork} (held : s.blockStates[r]? = some post) :
    -- If both registries of `post` hold at most 2^40 entries, its builder debt is covered.
    post.validators.data.size ≤ 2 ^ 40 → (post.builders gloas).data.size ≤ 2 ^ 40 →
      BuilderDebtCovered post gloas := by
  refine reach.blockState_induction reach.blockStatesFromParents (fun _ t =>
    t.validators.data.size ≤ 2 ^ 40 → (t.builders gloas).data.size ≤ 2 ^ 40 →
      BuilderDebtCovered t gloas) (fun _ _ _ _ => debt) ?_ held
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ ok ih hv hb
  obtain ⟨run, rfl⟩ := stateTransition_steps ok
  have grow := processBlock_buildersGrow gloas run.block.processedOk
  rw [processSlots_builders gloas run.advancedOk] at grow
  have vals := Nat.le_trans (processSlots_registryGrows run.advancedOk)
    (frame_processBlock run.block.processedOk).registryGrows
  exact (ih (vals.trans hv) (grow.trans hb)).stateTransition positive two hv hb ok

/-- Importing a fresh block into the store records the state transition output at its root. -/
private theorem onBlock_fresh_stateTransition
    -- The store before and after, the signed block and the parent post-state.
    {s next : Store preset fork} {signed : SignedBeaconBlock preset fork}
    {post : BeaconState preset fork}
    -- The parent post-state is stored at the parent root.
    (held : s.blockStates[signed.message.parentRoot]? = some post)
    -- The block root is not already in the store.
    (fresh : ∀ root, hashTreeRoot signed.message = .ok root → s.blocks.contains root = false)
    -- Importing the signed block succeeds with `next`.
    (added : s.onBlock config checks sources signed = .ok next) :
    -- The block hashes to `root`, whose stored state equals the state transition output.
    ∃ root after, hashTreeRoot signed.message = .ok root ∧
      next.blockStates[root]? = some after ∧
      stateTransition config checks sources.engine post signed true = .ok after := by
  have step := added
  unfold Store.onBlock at step
  obtain ⟨root, hashed, -⟩ := bind_ok_iff.mp step
  have hashed := mapError_ok_iff.mp hashed
  have new : ¬ s.blocks.contains root := Bool.eq_false_iff.mp (fresh root hashed)
  obtain ⟨-, -, input, after, read, ok, saved⟩ := Store.onBlock_new hashed new added
  obtain rfl : input = post := Option.some.inj (read.symm.trans held)
  exact ⟨root, after, hashed, saved, ok⟩

/-- When the bid of a block builds on the parent bid, the parent payload step applies it. -/
private theorem processParentExecutionPayload_applied
    -- The state before, the state after the parent payload, and the block body.
    {pre mid : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The block bid builds on the parent bid's block hash.
    (full : (body.signedExecutionPayloadBid gloas).message.parentBlockHash =
      (pre.latestExecutionPayloadBid gloas).blockHash)
    -- Processing the parent execution payload succeeds with `mid`.
    (ok : processParentExecutionPayload config checks pre gloas body = .ok mid) :
    -- The parent requests hash to the root in the parent bid, and applying them gives `mid`.
    hashTreeRoot (body.parentExecutionRequests gloas) =
        .ok (pre.latestExecutionPayloadBid gloas).executionRequestsRoot ∧
      applyParentExecutionPayload config checks pre gloas
        (body.parentExecutionRequests gloas) = .ok mid := by
  unfold processParentExecutionPayload at ok
  dsimp only at ok
  rw [ite_eq_right (not_not.mpr full)] at ok
  obtain ⟨root, rooted, tail⟩ := bind_ok_iff.mp ok
  obtain ⟨_, equal, applied⟩ := bind_ok_iff.mp tail
  exact ⟨(ensure_ok_iff.mp equal) ▸ mapError_ok_iff.mp rooted, applied⟩

/-- A head above the full node of the previous slot is either that full node or a direct child.

The child is of the next slot and builds on the parent's payload. -/
theorem head_eq_full_or_child_of_isAncestor_full
    -- The store, parent root, next slot, parent and head blocks, and head node.
    {s : Store preset fork} {r : Root} {next : Slot}
    {parent headBlock : BeaconBlock preset fork} {head : ForkChoiceNode}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The parent block is stored at `r` and sits one slot before `next`.
    (found : s.blocks[r]? = some parent) (succ : Uint64.addChecked parent.slot 1 = .ok next)
    -- The head descends from the full node of `r`.
    (full : s.isAncestor head { root := r, payloadStatus := .full } = .ok true)
    -- The head block is stored and sits at or before `next`.
    (known : s.blocks[head.root]? = some headBlock) (bound : headBlock.slot ≤ next) :
    -- The head is the full node of `r`.
    head = { root := r, payloadStatus := .full } ∨
      -- Or it is a block of slot `next` whose parent is `r`.
      (headBlock.slot = next ∧ headBlock.parentRoot = r ∧
        -- That block's bid builds on the parent's payload.
        (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (parent.body.signedExecutionPayloadBid gloas).message.blockHash) := by
  obtain ⟨block, read, walk⟩ := (Store.isAncestor_full_iff gloas).mp full
  obtain rfl : block = parent := Option.some.inj (read.symm.trans found)
  change s.getAncestor head block.slot = .ok _ at walk
  have sum := (Uint64.addChecked_ok_iff.mp succ).2
  rw [UInt64.toNat_one] at sum
  obtain ⟨start, held, cases⟩ := Store.getAncestor_ok_cases walk
  have same : start = headBlock := Option.some.inj (held.symm.trans known)
  subst start
  rw [UInt64.le_iff_toNat_le] at bound
  rcases cases with stop | ⟨above, prev, prevHeld, lower, reached⟩
  · exact .inl (Except.ok.inj ((Store.getAncestor_of_le known stop).symm.trans walk))
  · rw [UInt64.le_iff_toNat_le] at above
    rw [UInt64.lt_iff_toNat_lt] at lower
    have atNext : headBlock.slot = next := UInt64.toNat_inj.mp (by omega)
    have le : prev.slot ≤ block.slot := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [Store.getAncestor_of_le prevHeld le] at reached
    have eq := Except.ok.inj reached
    have rootEq : headBlock.parentRoot = r := congrArg ForkChoiceNode.root eq
    have status := congrArg ForkChoiceNode.payloadStatus eq
    rw [rootEq] at prevHeld
    obtain rfl : prev = block := Option.some.inj (prevHeld.symm.trans found)
    exact .inr ⟨atNext, rootEq, (Store.parentPayloadStatus_eq_full_iff gloas).mp status⟩

/-- A vote whose head is above the full node of the previous slot names it or a direct child.

Its index is 1 on the full node and 0 on the child. -/
private theorem vote_head_cases
    -- The store, parent root, next slot, parent and head blocks, head node and attestation fields.
    {s : Store preset fork} {r : Root} {next : Slot}
    {parent headBlock : BeaconBlock preset fork} {head : ForkChoiceNode}
    {data : AttestationData} {i : CommitteeIndex}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The parent block is stored at `r` and sits one slot before `next`.
    (found : s.blocks[r]? = some parent) (succ : Uint64.addChecked parent.slot 1 = .ok next)
    -- The head descends from the full node of `r`.
    (full : s.isAncestor head { root := r, payloadStatus := .full } = .ok true)
    -- The head block is stored and sits at or before `next`.
    (known : s.blocks[head.root]? = some headBlock) (bound : headBlock.slot ≤ next)
    -- The attestation data index matches the fork-choice head.
    (index : attestationDataIndex fork next headBlock.slot i head.payloadStatus = .ok data.index) :
    -- The head is the full node with index 1, or a block of slot `next` built on it with index 0.
    (head = { root := r, payloadStatus := .full } ∧ data.index = 1) ∨
      (headBlock.slot = next ∧ headBlock.parentRoot = r ∧ data.index = 0 ∧
        (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (parent.body.signedExecutionPayloadBid gloas).message.blockHash) := by
  rcases head_eq_full_or_child_of_isAncestor_full gloas found succ full known bound with
    eq | ⟨atNext, rootEq, hash⟩
  · -- The full node names the parent, which is one slot before `next`.
    subst eq
    obtain rfl : headBlock = parent := Option.some.inj (known.symm.trans found)
    have sum := (Uint64.addChecked_ok_iff.mp succ).2
    rw [UInt64.toNat_one] at sum
    have different : headBlock.slot ≠ next := fun heq => by
      rw [← heq] at sum
      omega
    rw [attestationDataIndex_of_glamsterdam_of_ne gloas different] at index
    exact .inl ⟨rfl, (Except.ok.inj index).symm⟩
  · rw [attestationDataIndex_of_glamsterdam_of_eq gloas atNext] at index
    exact .inr ⟨atNext, rootEq, (Except.ok.inj index).symm, hash⟩

end Helpers

/-- A timely payload puts an honest next-slot vote through the block on its full node or a child. -/
theorem VoteAt.head_full_of_timely {anchor : Store preset fork}
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Honest validators start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Validator `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {next : Slot} {i : CommitteeIndex} {time n : ℕ}
    {att : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    -- Validator `v` casts a duty vote at slot `next`.
    (vote : VoteAt e v next i time n att indexed)
    {due : UInt64}
    -- The vote happens at the attestation deadline of slot `next`.
    (deadline : IsAttestationDeadline fork config genesisTimeMs next time)
    -- The attestation due offset in milliseconds.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- The due offset falls within the slot duration.
    (inside : due < config.SLOT_DURATION_MS)
    -- The parent root of the anchor names no block of the voter's store.
    (unknown : ((e.world n).state v).blocks[anchorBlock.parentRoot]? = none)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {r : Root} {parent : BeaconBlock preset fork}
    -- The voter's store holds the parent block at `r`.
    (found : ((e.world n).state v).blocks[r]? = some parent)
    -- The parent block is at the slot just before `next`.
    (succ : Uint64.addChecked parent.slot 1 = .ok next)
    {tv av : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The store holds the timeliness votes for the parent block.
    (times : (((e.world n).state v).payloadTimelinessVote gloas)[r]? = some tv)
    -- More than half of the PTC voted timely.
    (timely : ptcThreshold preset < tv.toList.countP (· == some true))
    -- The store holds the availability votes for the parent block.
    (votes : (((e.world n).state v).payloadDataAvailabilityVote gloas)[r]? = some av)
    -- More than half of the PTC voted available.
    (available : ptcThreshold preset < av.toList.countP (· == some true))
    {nodes : List ForkChoiceNode}
    -- The store computes its filtered node tree.
    (tree : ((e.world n).state v).getFilteredNodeTree config = .ok nodes)
    -- The full node of the parent block is viable.
    (viable : { root := r, payloadStatus := .full } ∈ nodes)
    -- The head of the store goes through the parent block.
    (through : ∀ h, ((e.world n).state v).getHead config = .ok h →
      ((e.world n).state v).isAncestor h { root := r } = .ok true) :
    -- There exists a fork-choice head `head` for the voter's store.
    ∃ head,
      -- The store selects `head`.
      ((e.world n).state v).getHead config = .ok head ∧
      -- The attestation votes for `head.root`.
      att.data.beaconBlockRoot = head.root ∧
      -- The head descends from the full node of the parent block.
      ((e.world n).state v).isAncestor head { root := r, payloadStatus := .full } = .ok true ∧
      -- The head is the full node with index 1, or a block of slot `next` built on it with index 0.
      ((head = { root := r, payloadStatus := .full } ∧ att.data.index = 1) ∨
        ∃ child : BeaconBlock preset fork,
          ((e.world n).state v).blocks[head.root]? = some child ∧
          child.slot = next ∧ child.parentRoot = r ∧ att.data.index = 0 ∧
          (child.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
            (parent.body.signedExecutionPayloadBid gloas).message.blockHash) := by
  have reach := e.reachable_of_start (start v honest ▸ Store.Reachable.anchor anchored) n
  obtain ⟨atSlot, -, head, block, headOk, known, voted, bound⟩ :=
    vote.data_head anchored anchorSlot start honest deadline dueOk inside
  have current := getCurrentSlot_of_attestationDeadline vote.genesis vote.upToDate.1
    deadline dueOk inside
  have full := reach.isAncestor_full_getHead_of_timely anchorSlot unknown found succ current
    times timely votes available tree viable headOk (through head headOk)
  refine ⟨head, headOk, voted, full, ?_⟩
  obtain ⟨h, entry, _, _, read, held, -, -, made⟩ := vote.honestData
  obtain rfl : h = head := Except.ok.inj (read.symm.trans headOk)
  obtain rfl : entry = block := Option.some.inj (held.symm.trans known)
  obtain ⟨index, -, atState, -⟩ := getAttestationData_eq_ok_iff.mp made
  rw [← atState, atSlot] at index
  rcases vote_head_cases gloas found succ full known bound index with fullCase | childCase
  · exact .inl fullCase
  · exact .inr ⟨entry, known, childCase⟩

section SkippedSlots

open Models.ForkChoice

variable {anchor : Store preset fork}
    -- The anchor state and block give the anchor store.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- All honest validators start there.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The proposer is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {skip next : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork}
    -- The validator proposes at the start of slot `next`.
    (proposal : ProposalAt e v next time n signed)
    -- The proposer does not hold a block at the parent root of the anchor.
    (unknown : ((e.world n).state v).blocks[anchorBlock.parentRoot]? = none)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {root : Root} {block : BeaconBlock preset fork}
    -- The proposer holds the block at this root.
    (found : ((e.world n).state v).blocks[root]? = some block)
    -- The first skipped slot immediately follows the block.
    (succ : Uint64.addChecked block.slot 1 = .ok skip)
    -- For the one-slot case, the proposal immediately follows the first skipped slot.
    (nextOk : Uint64.addChecked skip 1 = .ok next)
    -- In that case only this slot can hold an intervening child, and the proposer has none.
    (skipped : ∀ (r : Root) (b : BeaconBlock preset fork),
      ((e.world n).state v).blocks[r]? = some b → b.parentRoot = root → b.slot ≠ skip)
    {nodes : List ForkChoiceNode}
    -- The proposer computes the filtered tree.
    (tree : ((e.world n).state v).getFilteredNodeTree config = .ok nodes)
    -- The full node of the block is viable.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The proposer's head goes through the pending node of the block.
    (through : ∀ head, ((e.world n).state v).getHead config = .ok head →
      ((e.world n).state v).isAncestor head { root } = .ok true)
    -- The execution is synchronous with delay Δ.
    {Δ : ℕ} (sync : e.Synchronous Δ)
    -- The delay fits between the attestation deadline and the next slot.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Honest stores have no block collision through the proposal time.
    (agree : ¬ HonestCollision (e := e) time)
    -- The first skipped slot has this attestation deadline.
    {d : ℕ} (deadline : IsAttestationDeadline fork config genesisTimeMs skip d)
    {backers : Finset ValidatorIndex}
    -- Each selected validator is honest and votes at the deadline.
    (votes : ∀ w ∈ backers, w ∈ J ∧ ∃ c k a i, VoteAt e w skip c d k a i ∧
      -- The vote passes the committee check.
      VoteCommittees (config := config) (checks := checks) ((e.world k).state w) a ∧
      -- The proposer reads the vote's target checkpoint on the block.
      ((e.world n).state v).getCheckpointBlock root a.data.target.epoch = .ok a.data.target.root ∧
      let s := (e.world k).state w
      -- The voter does not hold a block at the parent root of the anchor.
      s.blocks[anchorBlock.parentRoot]? = none ∧
      -- The voter holds the same block as the proposer.
      s.blocks[root]? = some block ∧
      -- The voter holds no child of the block in the first skipped slot.
      (∀ (r : Root) (b : BeaconBlock preset fork),
        s.blocks[r]? = some b → b.parentRoot = root → b.slot ≠ skip) ∧
      -- The voter's head goes through the pending node of the block.
      (∀ h, s.getHead config = .ok h → s.isAncestor h { root } = .ok true) ∧
      -- The voter computes the filtered tree.
      ∃ ns tv av, s.getFilteredNodeTree config = .ok ns ∧
        -- The full node of the block is viable.
        { root, payloadStatus := .full } ∈ ns ∧
        -- A majority of the payload committee voted that the payload was timely.
        (s.payloadTimelinessVote gloas)[root]? = some tv ∧
        ptcThreshold preset < tv.toList.countP (· == some true) ∧
        -- A majority voted that the data was available.
        (s.payloadDataAvailabilityVote gloas)[root]? = some av ∧
        ptcThreshold preset < av.toList.countP (· == some true))
    {state : BeaconState preset fork}
    -- The proposer holds the state of its justified checkpoint.
    (stateOk : ((e.world n).state v).checkpointState
      ((e.world n).state v).justifiedCheckpoint = .ok state)
    -- The selected validators are active and unslashed in that state.
    (active : backers.image UInt64.toNat ⊆ Store.voters state)
    -- Their stake covers the weight of the empty node, including any boost it receives.
    (margin : { root, payloadStatus := .empty } ∈ nodes →
      let s := (e.world n).state v
      ∀ lower : s.ParentsBelow,
        weight (Store.voters state).insertNone
          (boostStake (balanceAt state) (s.boostScoreOfGloas config gloas))
          ((Store.nodeView lower nodes).withBoost (s.boostedNode config gloas))
          (some root, some false) ≤ stake (balanceAt state) (backers.image UInt64.toNat))

include anchored start anchorSlot honest proposal unknown succ tree fullIn through sync fits agree
  deadline votes stateOk active margin

/-- After skipped slots enough honest stake keeps the payload even if backers vote again. -/
theorem ProposalAt.extendsPayload_of_skipped_slots_with_revotes
    -- The slot after the first skipped slot is `receipt`.
    {receipt : Slot} (receiptOk : Uint64.addChecked skip 1 = .ok receipt)
    -- Event `j` is no later than the proposal.
    {j : ℕ} (later : j ≤ n)
    -- The proposer is in the slot after the vote at that event.
    (current : ((e.world j).state v).getCurrentSlot config = .ok receipt)
    -- Its store is up to date.
    (ready : UpToDate config checks sources (e.world j).time ((e.world j).view v)
      ((e.world j).state v))
    -- The proposer already holds the block at that event.
    (delivered : ((e.world j).state v).blocks[root]? = some block)
    -- The proposer holds no child of the block in any intervening slot.
    (noChild : ∀ (r : Root) (b : BeaconBlock preset fork),
      ((e.world n).state v).blocks[r]? = some b → b.parentRoot = root → b.slot < next →
        b.slot ≤ block.slot)
    -- Consider each later duty that allows a selected voter to sign before the proposal.
    (revotes : ∀ k < n, ∀ w ∈ backers, ∀ data : AttestationData,
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs w
        (e.world k).time ((e.world k).view w) ((e.world k).state w) data →
      computeEpochAtSlot preset skip < computeEpochAtSlot preset data.slot → data.slot < next →
      let s := (e.world k).state w
      -- By then the voter was up to date with the block at some event in the receipt slot.
      (∃ j ≤ k, ((e.world j).state w).getCurrentSlot config = .ok receipt ∧
        UpToDate config checks sources (e.world j).time ((e.world j).view w)
          ((e.world j).state w) ∧ ((e.world j).state w).blocks[root]? = some block) ∧
      -- At signing it knows neither the anchor's parent nor a child of the block.
      s.blocks[anchorBlock.parentRoot]? = none ∧
      (∀ (r : Root) (b : BeaconBlock preset fork), s.blocks[r]? = some b → b.parentRoot ≠ root) ∧
      -- Its head goes through the pending node of the block.
      (∀ h, s.getHead config = .ok h → s.isAncestor h { root } = .ok true) ∧
      -- The full node is viable.
      ∃ ns st, s.getFilteredNodeTree config = .ok ns ∧ { root, payloadStatus := .full } ∈ ns ∧
        -- The backers are active and unslashed in this store's justified state.
        s.checkpointState s.justifiedCheckpoint = .ok st ∧
        backers.image UInt64.toNat ⊆ Store.voters st ∧
        -- Their stake covers the empty weight in this store, including any boost.
        ({ root, payloadStatus := .empty } ∈ ns →
          ∀ lower : s.ParentsBelow,
            weight (Store.voters st).insertNone
              (boostStake (balanceAt st) (s.boostScoreOfGloas config gloas))
              ((Store.nodeView lower ns).withBoost (s.boostedNode config gloas))
              (some root, some false) ≤ stake (balanceAt st) (backers.image UInt64.toNat))) :
    -- Every such duty names the original block and signals its payload.
    (∀ k < n, ∀ w ∈ backers, ∀ data : AttestationData,
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs w
        (e.world k).time ((e.world k).view w) ((e.world k).state w) data →
      computeEpochAtSlot preset skip < computeEpochAtSlot preset data.slot → data.slot < next →
      data.beaconBlockRoot = root ∧ data.index = 1) ∧
    -- At proposal time each selected voter's latest vote supports the full node.
    (∀ w ∈ backers, ((e.world n).state v).latestNode w = some (some root, some true)) ∧
      -- The proposal names the block as its parent.
      signed.message.parentRoot = root ∧
        -- The proposed bid builds on the block hash of the parent bid.
        (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  classical
  have found := e.blocks_of_le later delivered
  have reach := e.reachable_of_start (start v honest ▸ Store.Reachable.anchor anchored) n
  have lower := reach.parentsBelow anchorSlot unknown
  have byProposal := e.currentSlot_le_of_time_le start honest honest (e.monotone_time later)
    (by rw [proposal.atTime]; exact proposal.upToDate) current proposal.currentSlot
  have first := (Uint64.addChecked_ok_iff.mp succ).2
  have second := (Uint64.addChecked_ok_iff.mp receiptOk).2
  simp only [UInt64.toNat_one] at first second
  have gap := UInt64.ne_of_lt (UInt64.lt_of_lt_of_le
    (show skip < receipt from UInt64.lt_iff_toNat_lt.mpr (by omega)) byProposal)
  -- The first deadline is inside its slot, as is every later deadline with the same offset.
  obtain ⟨_, proposalOk, -⟩ := proposal.atStart
  obtain ⟨_, beginOk, -, -⟩ := exists_timeAtSlotMs_of_le byProposal proposalOk
  obtain ⟨_, _, prevOk, dueOk, -⟩ := id deadline
  have inside := fits.due_lt_slot receiptOk prevOk beginOk dueOk
  have earlier : block.slot < skip := UInt64.lt_iff_toNat_lt.mpr (by omega)
  let signals (k : ℕ) : Prop := ∀ w ∈ backers, ∀ data : AttestationData,
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs w
        (e.world k).time ((e.world k).view w) ((e.world k).state w) data →
      computeEpochAtSlot preset skip < computeEpochAtSlot preset data.slot → data.slot < next →
      data.beaconBlockRoot = root ∧ data.index = 1
  -- For a receiver at event m, only signing events strictly before m can supply a replacement.
  have support (m : ℕ) (bound : m ≤ n) (u : ValidatorIndex) (hu : u ∈ J)
      {slot : Slot} (now : ((e.world m).state u).getCurrentSlot config = .ok slot)
      (limit : slot ≤ next) {j : ℕ} (after : j ≤ m)
      (clock : ((e.world j).state u).getCurrentSlot config = .ok receipt)
      (fixed : UpToDate config checks sources (e.world j).time ((e.world j).view u)
        ((e.world j).state u))
      (received : ((e.world j).state u).blocks[root]? = some block)
      (prior : ∀ k < m, signals k) (w) (hw : w ∈ backers) :
      ((e.world m).state u).latestNode w = some (some root, some true) := by
    obtain ⟨hwJ, c, k, a, i, vote, committees, checkpoint, absent, held, missed, above, ns,
      tv, av, filtered, viable, times, timely, data, available⟩ := votes w hw
    -- With no child in the skipped slot, the duty vote names the block with index 1.
    obtain ⟨h, -, voted, -, cases⟩ := vote.head_full_of_timely anchored start anchorSlot hwJ
      deadline dueOk inside absent held succ times timely data available filtered viable above
    obtain ⟨rfl, index⟩ := cases.resolve_right (by
      rintro ⟨child, childFound, atGap, parentEq, -⟩
      exact missed _ _ childFound parentEq atGap)
    change a.data.beaconBlockRoot = root at voted
    -- At receipt the receiver agrees with the proposer along the target checkpoint walk.
    have bounded := (e.monotone_time bound).trans proposal.atTime.le
    have same := (e.blocksAgree_or_collision time).resolve_right agree
    obtain ⟨_, _, boundary, target, le, -⟩ := Store.isAncestor_of_getCheckpointBlock checkpoint
    have atReceipt := e.reachable_of_start (start u hu ▸ Store.Reachable.anchor anchored) j
    have targetRead := Store.getCheckpointBlock_of_same_blocks atReceipt
      (same v honest u hu n j proposal.atTime.le ((e.monotone_time after).trans bounded))
      boundary (UInt64.le_trans (reach.anchorSlot_le anchorSlot target) le)
      ⟨block, received⟩ checkpoint
    obtain ⟨-, counted, b, read, floor, past, origin⟩ :=
      vote.latest_after_receipt anchored start anchorSlot hu now bounded gloas receiptOk after
        clock fixed sync fits agree deadline hwJ committees (voted ▸ received)
        (UInt64.le_of_lt earlier) (by rwa [voted])
    -- The latest vote carries either the first data or the data of an earlier signing event.
    have fields : b.data.beaconBlockRoot = root ∧ b.data.index = 1 := by
      rcases origin with eq | ⟨strict, l, before, duty⟩
      · rw [eq]
        exact ⟨voted, index⟩
      exact prior l before w hw b.data duty strict (UInt64.lt_of_lt_of_le past limit)
    -- Both votes are later than the block, so index 1 supports its full node.
    have known : ((e.world m).state u).blocks[b.data.beaconBlockRoot]? = some block := by
      rw [fields.1]
      exact e.blocks_of_le after received
    have supported := Store.getSupportedNode_of_lt_slot (message := LatestMessage.ofAttestation b)
      gloas known (UInt64.lt_of_lt_of_le earlier floor)
    have present : (LatestMessage.ofAttestation b).payloadPresent gloas = true := by
      simp [LatestMessage.ofAttestation, fields.2]
    simp [Store.latestNode, counted, read, supported, Except.toOption, present,
      ForkChoiceNode.toModel, PayloadStatus.toStatus,
      show (LatestMessage.ofAttestation b).root = root from fields.1]
  -- Induct on the signing event, since a replacement can itself depend on earlier replacements.
  suffices repeated : ∀ k < n, signals k by
    have finalVotes := support n le_rfl v honest proposal.currentSlot (UInt64.le_refl next)
      later current ready delivered repeated
    refine ⟨repeated, finalVotes, proposal.extendsPayload_of_full found lower noChild ?_⟩
    intro head headOk
    exact Store.isAncestor_full_getHead_of_backers lower gloas found succ proposal.currentSlot
      gap stateOk tree fullIn active finalVotes (fun empty => margin empty lower) headOk
      (through head headOk)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro before w hw data duty strict past
    obtain ⟨⟨j, after, clock, fixed, received⟩, absent, missed, above, ns, st, filtered, viable,
      justified, counted, covers⟩ := revotes k before w hw data duty strict past
    obtain ⟨_, _, due, genesis, updated, honestData, -⟩ := duty
    have now := getCurrentSlot_of_attestationDeadline genesis updated.1 due dueOk inside
    have hwJ := (votes w hw).1
    have here := e.reachable_of_start (start w hwJ ▸ Store.Reachable.anchor anchored) k
    have below := here.parentsBelow anchorSlot absent
    have held := e.blocks_of_le after received
    -- The selected stake supports the full node in the signing store, even on a weight tie.
    have backing := support k before.le w hwJ now (UInt64.le_of_lt past) after clock fixed
      received (fun l lt => ih l lt (lt.trans before))
    obtain ⟨head, entry, _, _, headOk, known, -, -, made⟩ := honestData
    have different : skip ≠ data.slot := fun eq => (UInt64.ne_of_lt strict)
      (congrArg (computeEpochAtSlot preset) eq)
    have full := Store.isAncestor_full_getHead_of_backers below gloas held succ now different
      justified filtered viable counted backing (fun empty => covers empty below) headOk
      (above head headOk)
    -- The walk cannot enter the full node from a child, so it starts there.
    obtain ⟨_, _, walk⟩ := (Store.isAncestor_full_iff gloas).mp full
    obtain rfl : head = { root, payloadStatus := .full } := by
      rcases (Store.getAncestor_climbs (lower := below) walk).2.1 with eq |
        ⟨_, _, _, read, -, child, -⟩
      · exact eq.symm
      exact (missed _ _ read child).elim
    obtain rfl : entry = block := Option.some.inj (known.symm.trans held)
    -- The signing rule assigns index 1 to this older full head.
    obtain ⟨index, -, slotEq, named, -⟩ := getAttestationData_eq_ok_iff.mp made
    have lt : skip < data.slot := UInt64.not_le.mp fun le =>
      not_epoch_lt_of_lt_next receiptOk (UInt64.lt_of_le_of_lt le
        (UInt64.lt_iff_toNat_lt.mpr (by omega))) strict
    rw [← slotEq, attestationDataIndex_of_glamsterdam_of_ne gloas
      (UInt64.ne_of_lt (UInt64.lt_trans earlier lt))] at index
    exact ⟨named, (Except.ok.inj index).symm⟩

/-- Enough votes from the first skipped slot make the proposer extend the payload. -/
theorem ProposalAt.extendsPayload_of_skipped_slots
    -- The slot after the first skipped slot is `receipt`.
    {receipt : Slot} (receiptOk : Uint64.addChecked skip 1 = .ok receipt)
    -- Event `j` is no later than the proposal.
    {j : ℕ} (later : j ≤ n)
    -- The proposer is in the slot after the vote at that event.
    (current : ((e.world j).state v).getCurrentSlot config = .ok receipt)
    -- Its store is up to date.
    (ready : UpToDate config checks sources (e.world j).time ((e.world j).view v)
      ((e.world j).state v))
    -- The proposer already holds the block at that event.
    (delivered : ((e.world j).state v).blocks[root]? = some block)
    -- The proposer holds no child of the block in any intervening slot.
    (noChild : ∀ (r : Root) (b : BeaconBlock preset fork),
      ((e.world n).state v).blocks[r]? = some b → b.parentRoot = root → b.slot < next →
        b.slot ≤ block.slot)
    -- The selected voters have no committee duty in a later epoch before the proposal.
    (free : ∀ w ∈ backers, ∀ s, computeEpochAtSlot preset skip < computeEpochAtSlot preset s →
      s < next → assignment.committee w s = none) :
    -- At proposal time each selected voter's latest vote supports the full node.
    (∀ w ∈ backers, ((e.world n).state v).latestNode w = some (some root, some true)) ∧
      -- The proposal names the block as its parent.
      signed.message.parentRoot = root ∧
        -- The proposed bid builds on the block hash of the parent bid.
        (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  refine (proposal.extendsPayload_of_skipped_slots_with_revotes anchored start anchorSlot honest
    unknown succ tree fullIn through sync fits agree deadline votes stateOk active margin receiptOk
    later current ready delivered noChild ?_).2
  rintro k _ w hw data ⟨_, assigned, -⟩ strict past
  rw [free w hw _ strict past] at assigned
  contradiction

include found nextOk skipped in
/-- After one skipped slot, enough honest votes for a full node make the proposer extend it. -/
theorem ProposalAt.extendsPayload_of_skipped_slot :
    -- The proposal names the block as its parent.
    signed.message.parentRoot = root ∧
      -- The proposed bid builds on the block hash of the parent bid.
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  have first := (Uint64.addChecked_ok_iff.mp succ).2
  have second := (Uint64.addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at first second
  -- The proposal itself witnesses receipt, and no later epoch starts before it.
  refine (proposal.extendsPayload_of_skipped_slots anchored start anchorSlot honest unknown succ
    tree fullIn through sync fits agree deadline votes stateOk active margin nextOk le_rfl
    proposal.currentSlot (by rw [proposal.atTime]; exact proposal.upToDate) found ?_ ?_).2
  · intro r b held child before
    have ne := skipped r b held child
    rw [UInt64.lt_iff_toNat_lt] at before
    rw [UInt64.le_iff_toNat_le]
    have ne' : b.slot.toNat ≠ skip.toNat := fun h => ne (UInt64.toNat_inj.mp h)
    omega
  · exact fun _ _ _ lo hi => absurd lo (not_epoch_lt_of_lt_next nextOk hi)

end SkippedSlots

/-- An honest proposal above a timely payload applies it and queues its payment if still pending. -/
theorem ProposalAt.paymentRelease_of_timely {anchor : Store preset fork}
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Honest validators start from the anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Validator `v` is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {next : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork}
    -- Validator `v` proposes `signed` at slot `next`.
    (proposal : ProposalAt e v next time n signed)
    -- The parent root of the anchor names no block of the proposer's store.
    (unknown : ((e.world n).state v).blocks[anchorBlock.parentRoot]? = none)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {r : Root} {parent : BeaconBlock preset fork}
    -- The proposer's store holds the parent block at `r`.
    (found : ((e.world n).state v).blocks[r]? = some parent)
    -- The parent block is distinct from the anchor block.
    (other : parent ≠ anchorBlock)
    -- The parent block is at the slot just before `next`.
    (succ : Uint64.addChecked parent.slot 1 = .ok next)
    {tv av : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The store holds the timeliness votes for the parent block.
    (times : (((e.world n).state v).payloadTimelinessVote gloas)[r]? = some tv)
    -- More than half of the PTC voted timely.
    (timely : ptcThreshold preset < tv.toList.countP (· == some true))
    -- The store holds the availability votes for the parent block.
    (votes : (((e.world n).state v).payloadDataAvailabilityVote gloas)[r]? = some av)
    -- More than half of the PTC voted available.
    (available : ptcThreshold preset < av.toList.countP (· == some true))
    {nodes : List ForkChoiceNode}
    -- The store computes its filtered node tree.
    (tree : ((e.world n).state v).getFilteredNodeTree config = .ok nodes)
    -- The full node of the parent block is viable.
    (viable : { root := r, payloadStatus := .full } ∈ nodes)
    -- The head of the store goes through the parent block.
    (through : ∀ h, ((e.world n).state v).getHead config = .ok h →
      ((e.world n).state v).isAncestor h { root := r } = .ok true)
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The builder debt invariant holds at the anchor state.
    (debt : BuilderDebtCovered anchorState gloas) :
    -- There exist states `post`, `pre` and `mid`, a store `out`, a root and its state `after`.
    ∃ post pre mid out root after,
      -- The store holds `post` for the parent, and the empty slots up to `next` take it to `pre`.
      ((e.world n).state v).blockStates[r]? = some post ∧
      processSlots config checks post next = .ok pre ∧
      -- The state `pre` has the bid of the parent as its latest bid, at the slot of the parent.
      pre.latestExecutionPayloadBid gloas = (parent.body.signedExecutionPayloadBid gloas).message ∧
      pre.latestBlockHeader.slot = parent.slot ∧
      -- Importing the proposal succeeds, and the new store holds `after` at its root.
      ((e.world n).state v).onBlock config checks sources signed = .ok out ∧
      hashTreeRoot signed.message = .ok root ∧
      out.blockStates[root]? = some after ∧
      -- The state `after` is the block step of the proposal on `pre`.
      processBlock config checks sources.engine pre signed.message = .ok after ∧
      -- The parent payload step of the proposal gives `mid`.
      processParentExecutionPayload config checks pre gloas signed.message.body = .ok mid ∧
      -- It applies the parent payload: the latest block hash is the block hash of the parent bid.
      mid.latestBlockHash gloas = (parent.body.signedExecutionPayloadBid gloas).message.blockHash ∧
      -- The slot of the parent is marked as having a payload.
      (mid.executionPayloadAvailability gloas).bits[
        (parent.slot % preset.SLOTS_PER_HISTORICAL_ROOT).toNat]? = some true ∧
      -- If the registries of `after` hold at most 2^40 entries each, as the release requires,
      (after.validators.data.size ≤ 2 ^ 40 → (after.builders gloas).data.size ≤ 2 ^ 40 →
        -- and the window of `pre` still holds the parent payment with a positive amount,
        PaymentInWindow pre gloas parent.slot →
        -- then the parent payload step releases exactly the parent payment,
        PaymentRelease pre mid gloas [parent.slot] ∧
        -- the rest of the block releases nothing, and the parent payment is closed after it,
        PaymentStep mid after gloas [] ∧ ¬ PaymentOpen after gloas parent.slot ∧
        -- and the queue gains the withdrawal of the parent bid's payment, and nothing else.
        (mid.builderPendingWithdrawals gloas).data.toList =
          (pre.builderPendingWithdrawals gloas).data.toList ++
            [(bidPayment (parent.body.signedExecutionPayloadBid gloas).message
              parent.proposerIndex).withdrawal]) := by
  have reach := e.reachable_of_start (start v honest ▸ Store.Reachable.anchor anchored) n
  obtain ⟨parentRoot, extendsBid⟩ := proposal.extendsPayload_of_timely anchored start
    anchorSlot honest unknown (gloas := gloas) found succ times timely votes available tree viable
    through
  -- The state stored for the parent holds its bid, at the slot of its header.
  obtain ⟨post, held, -, -⟩ := reach.blockStatesFromParents found
  obtain ⟨-, -, bodyRoot, -, header⟩ := reach.blockState_header found held other
  obtain ⟨latest, located⟩ := stored_latestBid reach found other held gloas
  have headerSlot : post.latestBlockHeader.slot = parent.slot := by rw [header]
  -- The proposal is imported by the state transition of that state.
  obtain ⟨out, added⟩ := proposal.accepted
  obtain ⟨root, after, hashed, saved, ok⟩ :=
    onBlock_fresh_stateTransition (post := post) (by rw [parentRoot]; exact held)
      proposal.fresh added
  obtain ⟨run, rfl⟩ := stateTransition_steps ok
  have processed := run.block.processedOk
  have advance := run.advancedOk
  rw [proposal.inSlot] at advance
  -- The empty slots keep the bid and the header slot of the parent.
  have kept := processSlots_latestBlockHeader_slot advance
  have bidKept := congrFun (processSlots_latestBid advance).2 gloas
  have read := bidKept.trans latest
  have slot := kept.trans headerSlot
  -- The bid of the proposal builds on the parent bid, so the parent payload step applies it.
  have full := extendsBid.trans (congrArg ExecutionPayloadBid.blockHash read.symm)
  obtain ⟨mid, _, _, _, _, parentOk, -⟩ := processBlock_steps gloas processed
  obtain ⟨-, appliedOk⟩ := processParentExecutionPayload_applied full parentOk
  have hash := applyParentExecutionPayload_latestBlockHash appliedOk
  have bit := applyParentExecutionPayload_available appliedOk
  rw [read] at hash
  rw [slot] at bit
  refine ⟨post, run.advanced, mid, out, root, run.result, held, advance, read, slot, added,
    hashed, saved, processed, parentOk, hash, bit, ?_⟩
  intro hv hb window
  -- The debt invariant holds at the parent state, and after the empty slots.
  have grow := processBlock_buildersGrow gloas processed
  rw [processSlots_builders gloas advance] at grow
  have vals := Nat.le_trans (processSlots_registryGrows advance)
    (frame_processBlock processed).registryGrows
  have holds := (builderDebtCovered_of_stored reach positive two debt held (vals.trans hv)
    (grow.trans hb)).processSlots positive advance
  have atHeader : (run.advanced.latestExecutionPayloadBid gloas).slot =
      run.advanced.latestBlockHeader.slot := by rw [bidKept, kept, located]
  -- The block releases the open parent payment through the parent payload step.
  obtain ⟨paid, paidOk, release, rest, closed⟩ := processBlock_paymentRelease_of_full positive
    two holds (fun _ => atHeader) hv hb full (.inl (slot.symm ▸ window)) processed
  obtain rfl : paid = mid := Except.ok.inj (paidOk.symm.trans parentOk)
  -- That release queues the withdrawal of the latest bid, the bid of the parent.
  have queue := release.queue
  rw [List.map_singleton, openWithdrawal_eq_latestBidWithdrawal holds.parentFresh rfl,
    latestBidWithdrawal, read] at queue
  rw [slot] at release closed
  exact ⟨release, rest, closed, queue⟩

end EthLib.Consensus.Models.Network
