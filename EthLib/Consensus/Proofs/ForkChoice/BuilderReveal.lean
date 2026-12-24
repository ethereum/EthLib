module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.HonestProposal
public import EthLib.Consensus.Proofs.ForkChoice.ProposerBoost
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
private theorem ProposalAt.currentSlot {v : ValidatorIndex} {next : Slot} {time n : ℕ}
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
    (found : ((e.world n).state v).blocks[root]? = some ⟨fork, block⟩)
    -- Each known parent has a lower slot.
    (lower : ((e.world n).state v).ParentsBelow)
    -- No held child of the block sits strictly between its slot and the proposal slot.
    (last : ∀ (r : Root) (b : ForkedBeaconBlock preset),
      ((e.world n).state v).blocks[r]? = some b → b.parentRoot = root → b.slot < next →
        b.slot ≤ block.slot)
    -- The head goes through the full node of the block.
    (through : ∀ head, ((e.world n).state v).getHead config fork = .ok head →
      ((e.world n).state v).isAncestor fork head { root, payloadStatus := .full } = .ok true) :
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
  obtain rfl : reached = ⟨fork, block⟩ := Option.some.inj (reachedFound.symm.trans found)
  have atHead : ((e.world n).state v).blocks[head.root]? = some parent := headRoot ▸ parentFound
  -- If the walk takes a step, it reaches the block from a child before the proposal.
  obtain ⟨-, same | ⟨_, child, _, known, -, childRoot, -, path⟩, -⟩ :=
    Store.getAncestor_climbs (lower := lower) walked
  swap
  · have heights := path.height_le
    rw [Store.blockTree_height_of known, Store.blockTree_height_of atHead] at heights
    have before := UInt64.lt_of_le_of_lt
      (UInt64.le_iff_toNat_le.mpr (Nat.le_of_add_le_add_right heights)) earlier
    have after := lower _ child ⟨fork, block⟩ known (by rw [childRoot]; exact found)
    exact (UInt64.not_le.mpr after (last _ _ known childRoot before)).elim
  subst head
  refine ⟨headRoot.symm, ?_⟩
  -- The parent is the block, and the head is its full node.
  rw [← headRoot, found, Option.some.injEq] at parentFound
  subst parentFound
  -- A full parent status means that the bid builds on the block hash of the parent bid.
  exact (Store.parentPayloadStatus_eq_full_iff gloas).mp status

/-- An honest proposer whose head is above a block with a timely payload builds on its full node. -/
theorem ProposalAt.extendsPayload_of_timely {anchor : Store preset}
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
    (found : ((e.world n).state v).blocks[root]? = some ⟨fork, block⟩)
    -- That block is of the slot just before `next`.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    {timelyVotes availableVotes : Array (Option Bool)}
    -- The store holds the timeliness votes of the payload committee for the block.
    (timelyFound : ((e.world n).state v).payloadTimelinessVote[root]? = some timelyVotes)
    -- More than half of the payload committee voted that the payload came on time.
    (timely : timelyVotes.size / 2 < timelyVotes.toList.countP (· == some true))
    -- The store holds the data availability votes of the payload committee for the block.
    (availableFound :
      ((e.world n).state v).payloadDataAvailabilityVote[root]? = some availableVotes)
    -- More than half voted that its blob data is available.
    (available : availableVotes.size / 2 < availableVotes.toList.countP (· == some true))
    {nodes : List ForkChoiceNode}
    -- The store computes its viable nodes.
    (tree : ((e.world n).state v).getFilteredNodeTree config fork = .ok nodes)
    -- Its full node is among the viable nodes.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The head of that store goes through the block; under the duty, this is the first part below.
    (through : ∀ head, ((e.world n).state v).getHead config fork = .ok head →
      ((e.world n).state v).isAncestor fork head { root } = .ok true) :
    -- The proposed block has the block as its parent.
    signed.message.parentRoot = root ∧
      -- Its bid builds on the block hash of the bid of the block, so its parent is full.
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  have reachable := e.reachable_of_start (start v honest ▸ Store.ReachableAt.anchor anchored) n
  have sum := (Uint64.addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at sum
  refine proposal.extendsPayload_of_full found (reachable.parentsBelow anchorSlot unknown) ?_
    fun head headOk =>
      reachable.isAncestor_full_getHead_of_timely anchorSlot unknown gloas found nextOk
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
private theorem not_epoch_lt_of_lt_next {slot next s : Slot}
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
private theorem VoteAt.latestNode_at_proposal {anchor : Store preset}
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
    (held : ((e.world j).state v).blocks[a.data.beaconBlockRoot]? = some ⟨fork, block⟩)
    -- The voted block is no later than the duty slot.
    (notFuture : block.slot ≤ slot)
    -- The proposer reads the target checkpoint of the vote on the voted block.
    (checkpoint : ((e.world j).state v).getCheckpointBlock fork a.data.beaconBlockRoot
      a.data.target.epoch = .ok a.data.target.root) :
    -- The attestation names the duty slot.
    a.data.slot = slot ∧
      -- If the vote supports a node, the proposer counts that node for this validator.
      ∀ node, ((e.world n).state v).getSupportedNode fork ⟨fork, LatestMessage.ofAttestation a⟩ =
          .ok node →
        ((e.world n).state v).latestNode fork w = some node.toModel := by
  -- The deadline leaves time for the vote to arrive before the following slot starts.
  have clock := mapError_ok_iff.mp current
  rw [e.genesisTimeMs_eq_of_honest start honest proposal.genesis honest j] at clock
  obtain ⟨_, beginOk, began⟩ := slotStart_le_of_slotAtTime clock (UInt64.le_refl _)
  obtain ⟨_, _, prevOk, dueOk, -⟩ := id deadline
  have inside := fits.due_lt_slot receiptOk prevOk beginOk dueOk
  have late := (fits.before_boundary receiptOk prevOk beginOk deadline).le.trans
    (began.trans ready.1.le)
  have slots := Store.slotDuration_pos current
  obtain ⟨dataSlot, dataEpoch, -⟩ :=
    vote.data_head anchored anchorSlot start hwJ deadline dueOk inside
  -- The proposer cannot have evidence of an honest voter's equivocation.
  have empty := Store.getForkchoiceStore_equivocatingIndices anchored
  have counted (l : ℕ) : w ∉ ((e.world l).state v).equivocatingIndices := fun mem =>
    e.equivocatingIndices_honest slots (fun u hu x hx => by simp [start u hu, empty] at hx)
      l honest w mem hwJ
  -- Once the proposer records the vote, the rank of the latest vote can only increase or stay.
  rcases vote.recorded_at_next_slot (last := time) sync anchored start hwJ honest committees
      dataSlot receiptOk current late ready (counted j) later
      ((e.monotone_time later).trans proposal.atTime.le) held notFuture checkpoint with
    ⟨m, read, rank⟩ | collision
  swap
  · exact (agree collision).elim
  -- The latest vote was signed for an assigned slot strictly before the proposal.
  obtain ⟨b, msg, seen, same, signedBy, origin⟩ :=
    e.exists_signed_origin_of_latestMessages anchored start honest read
  simp only [Forked.mk.injEq, heq_eq_eq, true_and] at same
  subst same
  obtain ⟨_, _, _, assigned, -⟩ :=
    e.exists_maySign_of_signed (e.view_subset_sent n v seen) signedBy hwJ
  obtain ⟨_, curr, past⟩ := origin.past
  rw [proposal.currentSlot, Except.ok.injEq] at curr
  subst curr
  rw [LatestMessage.ofAttestation_rank_of_gloas gloas,
    LatestMessage.ofAttestation_rank_of_gloas gloas, dataSlot] at rank
  -- A replacement would require a duty in a later epoch.
  have latest : ((e.world n).state v).latestMessages[w]? =
      some ⟨fork, LatestMessage.ofAttestation a⟩ := by
    rw [read]
    simp only [Option.some.injEq, Forked.mk.injEq, heq_eq_eq, true_and]
    by_contra other
    have strict := e.duty_epoch_lt_of_ne slots anchored start honest hwJ vote dataEpoch
      seen signedBy read rank le_rfl read other
    rw [dataEpoch, getLatestMessageEpoch_of_gloas gloas] at strict
    change computeEpochAtSlot preset slot < computeEpochAtSlot preset b.data.slot at strict
    rw [free _ strict past] at assigned
    contradiction
  refine ⟨dataSlot, fun node supported => ?_⟩
  simp [Store.latestNode, counted n, latest, supported, Except.toOption]

/-- A counted honest vote from after a slot supports a root on all earlier honest heads. -/
private theorem latestNode_of_later_slot {anchor : Store preset}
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
    (known : ((e.world k).state w).blocks[root]? = some ⟨fork, block⟩)
    {s next : Slot} {message : LatestMessage fork}
    -- The receiver reads this latest message from the voter.
    (latest : ((e.world k).state w).latestMessages[v]? = some ⟨fork, message⟩)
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
      ((e.world j).state u).getHead config fork = .ok head →
      ((e.world j).state u).isAncestor fork head { root } = .ok true)
    -- The voter is active and unslashed.
    {state : BeaconState preset fork} (active : v.toNat ∈ Store.voters state)
    -- Parents in the receiver's store are older than their children.
    (lower : ((e.world k).state w).ParentsBelow) :
    -- The latest vote supports the pending node of `root` or one of its descendants.
    ∃ node, ((e.world k).state w).latestNode fork v = some node ∧
      (Store.nodeTree lower fork).Ancestor (some root, none) node := by
  -- Every signed origin has a slot at least `next`, so its signing head is in the interval.
  have reach := e.reachable_of_start (start w receiver ▸ Store.ReachableAt.anchor anchored) k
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
private theorem VoteAt.latestNode_of_rank {anchor : Store preset}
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
    (known : ((e.world k).state w).blocks[a.data.beaconBlockRoot]? = some ⟨fork, block⟩)
    -- The block is from the duty slot.
    (atSlot : block.slot = s)
    {message : LatestMessage fork}
    -- The receiver reads this latest message from the voter.
    (latest : ((e.world k).state w).latestMessages[v]? = some ⟨fork, message⟩)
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
      ((e.world j).state u).getHead config fork = .ok head →
      ((e.world j).state u).isAncestor fork head { root := a.data.beaconBlockRoot } = .ok true)
    -- The voter is active and unslashed.
    {state : BeaconState preset fork} (active : v.toNat ∈ Store.voters state)
    -- Parents in the receiver's store are older than their children.
    (lower : ((e.world k).state w).ParentsBelow) :
    -- The latest vote supports the pending node of the block or one of its descendants.
    ∃ node, ((e.world k).state w).latestNode fork v = some node ∧
      (Store.nodeTree lower fork).Ancestor (some a.data.beaconBlockRoot, none) node := by
  rw [LatestMessage.ofAttestation_rank_of_gloas gloas, dataSlot] at rank
  rcases UInt64.lt_or_eq_of_le rank with later | same
  swap
  · -- At the same rank, the two signatures target one epoch, so the vote is unchanged.
    obtain ⟨b, m, seen, link, signed, origin⟩ :=
      e.exists_signed_origin_of_latestMessages anchored start receiver latest
    simp only [Forked.mk.injEq, heq_eq_eq, true_and] at link
    subst link
    rw [LatestMessage.ofAttestation_rank_of_gloas gloas] at same
    obtain ⟨sent, sign⟩ := vote.signed_sent anchored start honest
    have eq := Execution.data_eq_of_signed_of_target_epoch
      (UInt64.lt_of_le_of_lt UInt64.zero_le inSlot) (e.view_subset_sent k w seen) sent
      signed sign honest (by rw [origin.targetEpoch, dataEpoch, same])
    have unchanged : LatestMessage.ofAttestation b = LatestMessage.ofAttestation a := by
      unfold LatestMessage.ofAttestation
      rw [eq]
    rw [unchanged] at latest
    have pending := Store.getSupportedNode_of_same_slot
      (message := ⟨fork, LatestMessage.ofAttestation a⟩) gloas
      (ForkedLatestMessage.slot?_mk gloas _) known (UInt64.le_of_eq (dataSlot.trans atSlot.symm))
    refine ⟨(some a.data.beaconBlockRoot, none), ?_, .refl _⟩
    simp [Store.latestNode, counted, latest, pending, Except.toOption, ForkChoiceNode.toModel,
      PayloadStatus.toStatus, show (LatestMessage.ofAttestation a).root = a.data.beaconBlockRoot
        from rfl]
  -- A replacement has a later slot.
  exact latestNode_of_later_slot anchored start anchorSlot gloas honest receiver ready bounded agree
    known latest (by simpa [LatestMessage.rank, gloas] using later) counted dueOk inSlot nextOk
    firstOk safe active lower

variable {anchor : Store preset}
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
  (found : ((e.world n).state v).blocks[root]? = some ⟨fork, block⟩)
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
    ((e.world n).state v).getCheckpointBlock fork root a.data.target.epoch =
      .ok a.data.target.root)
  -- The proposer holds the state of its justified checkpoint.
  {state : BeaconState preset fork}
  (stateOk : ((e.world n).state v).checkpointState
    ((e.world n).state v).justifiedCheckpoint = .ok ⟨fork, state⟩)
  -- Each voter is active and unslashed in that state.
  (active : backers.image UInt64.toNat ⊆ Store.voters state)
  -- Their stake exceeds all conflicting stake plus the boost, even if a rival gets it.
  --
  -- The bound is read under the parent bound, which the proof derives from the context.
  (margin : ∀ lower, ((e.world n).state v).stakeAgainstNode fork lower state root +
    ((e.world n).state v).boostScoreOfGloas config fork <
      stake (balanceAt state) (backers.image UInt64.toNat))
  -- These are the viable nodes at the proposal event.
  {nodes : List ForkChoiceNode}
  (tree : ((e.world n).state v).getFilteredNodeTree config fork = .ok nodes)

include anchored start anchorSlot honest proposal unknown gloas found nextOk sync fits agree
  deadline votes stateOk active margin tree

/-- Enough honest votes put the previous slot's block on the chain of the proposer's head. -/
theorem ProposalAt.isAncestor_getHead_of_votes
    -- The block has a viable node, with any payload status.
    {status : PayloadStatus} (viable : { root, payloadStatus := status } ∈ nodes) :
    -- Every head the proposer computes at this event descends from the pending node.
    ∀ head, ((e.world n).state v).getHead config fork = .ok head →
      ((e.world n).state v).isAncestor fork head { root } = .ok true := by
  intro head headOk
  have reach := e.reachable_of_start (start v honest ▸ Store.ReachableAt.anchor anchored) n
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
  have held : ((e.world n).state v).blocks[a.data.beaconBlockRoot]? = some ⟨fork, block⟩ :=
    rootEq ▸ found
  obtain ⟨dataSlot, latest⟩ := vote.latestNode_at_proposal anchored start anchorSlot honest
    proposal gloas nextOk le_rfl current (by rw [proposal.atTime]; exact proposal.upToDate)
    sync fits agree deadline hwJ committees
    (fun _ lo hi => absurd lo (not_epoch_lt_of_lt_next nextOk hi)) held (UInt64.le_refl _)
    (by rwa [rootEq])
  -- A vote cast in the block's own slot supports its pending node.
  have pending := Store.getSupportedNode_of_same_slot
    (message := ⟨fork, LatestMessage.ofAttestation a⟩) gloas
    (ForkedLatestMessage.slot?_mk gloas _) held (UInt64.le_of_eq dataSlot)
  refine ⟨(some root, none), ?_, .refl _⟩
  rw [show w.toNat.toUInt64 = w from UInt64.ofNat_toNat, latest _ pending]
  exact congrArg (fun r => some (some r, none)) rootEq

/-- With enough honest votes for the block, the proposer builds on its timely payload. -/
theorem ProposalAt.extendsPayload_of_timely_of_votes
    {tv av : Array (Option Bool)}
    -- The proposer holds the timeliness votes for the block.
    (times : (((e.world n).state v).payloadTimelinessVote)[root]? = some tv)
    -- More than half the committee voted that the payload was timely.
    (timely : tv.size / 2 < tv.toList.countP (· == some true))
    -- The proposer holds the data availability votes.
    (data : (((e.world n).state v).payloadDataAvailabilityVote)[root]? = some av)
    -- More than half voted that the data was available.
    (available : av.size / 2 < av.toList.countP (· == some true))
    -- The full node is viable.
    (fullIn : { root, payloadStatus := .full } ∈ nodes) :
    -- The proposer names the block as parent.
    signed.message.parentRoot = root ∧
      -- The new bid builds on the payload of that block.
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  -- First select the branch by stake, then use the two majorities to select the payload.
  have through := proposal.isAncestor_getHead_of_votes (gloas := gloas) anchored start anchorSlot
    honest unknown found nextOk sync fits agree deadline votes stateOk active margin tree fullIn
  exact proposal.extendsPayload_of_timely (gloas := gloas) anchored start anchorSlot honest unknown
    found nextOk times timely data available tree fullIn through

omit agree in
/-- A lasting honest stake lead keeps the child and the parent's full node on later honest heads. -/
theorem ProposalAt.isAncestor_full_on_honest_heads_of_timely_of_votes
    {tv av : Array (Option Bool)}
    -- The proposer holds the timeliness votes for the parent payload.
    (times : (((e.world n).state v).payloadTimelinessVote)[root]? = some tv)
    -- More than half the committee voted that the payload came on time.
    (timely : tv.size / 2 < tv.toList.countP (· == some true))
    -- The proposer holds the votes on data availability.
    (data : (((e.world n).state v).payloadDataAvailabilityVote)[root]? = some av)
    -- More than half the committee voted that the data was available.
    (available : av.size / 2 < av.toList.countP (· == some true))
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
        ((e.world j).state u).blocks[child]? = some ⟨fork, signed.message⟩ ∧
        ((e.world j).state u).getCheckpointBlock fork child (computeEpochAtSlot preset next) =
          .ok target)
    -- At each such event the child has a viable node and the voters retain a strict lead.
    (lead : ∀ u ∈ J, ∀ k, first.toNat ≤ (e.world k).time → (e.world k).time ≤ limit →
      UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) →
      let s := (e.world k).state u
      -- The parent root of the anchor names no block there.
      s.blocks[anchorBlock.parentRoot]? = none ∧
      -- The child can have any payload status.
      ∃ ns status justified, s.getFilteredNodeTree config fork = .ok ns ∧
        { root := child, payloadStatus := status } ∈ ns ∧
        -- The receiver reads its justified state.
        s.checkpointState s.justifiedCheckpoint = .ok ⟨fork, justified⟩ ∧
        ∃ supporters : Finset ValidatorIndex,
          -- Each supporter is a voter, or honest with a latest vote after the proposal slot.
          (∀ w ∈ supporters, w ∈ voters ∨
            w ∈ J ∧ ∃ message : LatestMessage fork,
              s.latestMessages[w]? = some ⟨fork, message⟩ ∧ next < message.slot gloas) ∧
          -- The supporters are active and unslashed in the justified state.
          supporters.image UInt64.toNat ⊆ Store.voters justified ∧
          -- Their stake exceeds all conflicting stake plus the applicable boost.
          ∀ lower, s.stakeAgainstNode fork lower justified child +
            s.boostScoreOfGloas config fork <
              stake (balanceAt justified) (supporters.image UInt64.toNat)) :
    -- Take any head of an up-to-date honest receiver from the following slot through the limit.
    ∀ u ∈ J, ∀ k head, first.toNat ≤ (e.world k).time → (e.world k).time ≤ limit →
      UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) →
      ((e.world k).state u).getHead config fork = .ok head →
      -- Its chain passes through the pending node of the child.
      ((e.world k).state u).isAncestor fork head { root := child } = .ok true ∧
      -- It passes through the full node of the parent.
      ((e.world k).state u).isAncestor fork head { root, payloadStatus := .full } = .ok true := by
  obtain ⟨begin, beginOk, timeEq⟩ := proposal.atStart
  obtain ⟨_, due, _, dueOk, -⟩ := id dueAt
  have inside := fits.due_lt_slot succ beginOk firstOk dueOk
  have late := fits.before_boundary succ beginOk firstOk dueAt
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
  have proposedBy := proposal.atTime.le.trans before
  -- A replacement vote comes from a strictly earlier head, even at a slot boundary.
  induction atTime : (e.world k).time using Nat.strong_induction_on generalizing u k head with
  | _ t ih =>
  obtain ⟨j, earlier, atFirst, processed, stored, checkpoint⟩ :=
    receivers u hu k fromFirst bounded ready
  have held := e.blocks_of_le earlier stored
  have genesis := e.genesisTimeMs_eq_of_honest start honest proposal.genesis hu j
  have boundary := e.getCurrentSlot_of_slot_start slots genesis firstOk atFirst processed
  have forward := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored) k u hu
  obtain ⟨current, currentOk⟩ := forward.exists_getCurrentSlot slots
  have after : signed.message.slot < current := by
    rw [proposal.inSlot]
    exact UInt64.lt_of_lt_of_le nextLt (e.currentSlot_le_of_time_le start hu hu
      (e.monotone_time earlier) ready boundary currentOk)
  obtain ⟨absent, ns, status, justified, filtered, viable, read, supporters, kinds, eligible,
    heavier⟩ := lead u hu k fromFirst bounded ready
  have reach := forward.reachable
  have lower := reach.parentsBelow anchorSlot absent
  have through : ((e.world k).state u).isAncestor fork head { root := child } = .ok true := by
    refine Store.isAncestor_getHead_of_stakeAgainstNode_add_lt_of_gloas lower gloas read filtered
      viable held currentOk after eligible ?_ (heavier lower) headOk
    intro index member
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp member
    have counted : ∀ w ∈ J, ∀ l, w ∉ ((e.world l).state u).equivocatingIndices :=
      fun w hwJ l mem => e.equivocatingIndices_honest slots (fun x hx y hy => by
        simp [start x hx, Store.getForkchoiceStore_equivocatingIndices anchored] at hy)
        l hu w mem hwJ
    -- Earlier honest heads in the interval descend from the child, by induction.
    have safe : ∀ earlier, first.toNat ≤ earlier → earlier < (e.world k).time →
        ∀ x ∈ J, ∀ l h, (e.world l).time = earlier →
        UpToDate config checks sources (e.world l).time ((e.world l).view x)
          ((e.world l).state x) →
        ((e.world l).state x).getHead config fork = .ok h →
        ((e.world l).state x).isAncestor fork h { root := child } = .ok true :=
      fun r firstLe lt x hx l h equal updated computed =>
        (ih r (by omega) x hx l h (by omega) (by omega) updated computed bid equal).1
    rw [show w.toNat.toUInt64 = w from UInt64.ofNat_toNat]
    rcases kinds w hw with fromVoters | ⟨hwJ, message, latest, later⟩
    swap
    · -- A supporter with a later vote signed it from a head in the interval.
      exact latestNode_of_later_slot anchored start anchorSlot gloas hwJ hu ready bounded
        consistent held latest later (counted w hwJ k) dueOk inside succ firstOk safe
        (eligible member) lower
    obtain ⟨hwJ, c, m, a, i, vote, voted, targetEq, committees⟩ := childVotes w fromVoters
    obtain ⟨dataSlot, dataEpoch, -⟩ :=
      vote.data_head anchored anchorSlot start hwJ dueAt dueOk inside
    -- Delivery gives a lower bound on the rank of the latest message at this event.
    have received := vote.recorded_at_next_slot (last := limit) (endpoint := k) sync anchored
      start hwJ hu committees dataSlot succ boundary (by rw [atFirst]; exact late.le) processed
      (counted w hwJ j) earlier ((e.monotone_time earlier).trans bounded) (voted ▸ stored)
      (voted := ⟨fork, signed.message⟩) (UInt64.le_of_eq proposal.inSlot)
      (by rwa [voted, dataEpoch, targetEq])
    obtain ⟨message, latest, rank⟩ := received.resolve_right consistent
    rw [← voted]
    exact vote.latestNode_of_rank anchored start anchorSlot gloas hwJ hu ready bounded consistent
      dataSlot dataEpoch (voted ▸ held) proposal.inSlot latest rank (counted w hwJ k) dueOk inside
      succ firstOk (voted ▸ safe) (eligible member) lower
  -- The receiver holds the same parent as the proposer, so the child's bid selects full there.
  have distinct : signed.message ≠ anchorBlock := by
    intro same
    have atAnchor := parentEq
    rw [same] at atAnchor
    have missing := found
    rw [← atAnchor, unknown] at missing
    contradiction
  obtain ⟨parent, parentFound, parentLt⟩ := reach.parent_of_ne_anchor anchorSlot held distinct
  have same := agreeOn u hu v honest k n bounded proposedBy root parent ⟨fork, block⟩
    (parentEq ▸ parentFound) found
  subst parent
  have walk := Store.getAncestor_parent_of_slot_lt (fork := fork) (node := { root := child }) held
    parentFound parentLt
  rw [ForkedBeaconBlock.parentRoot_mk, parentEq,
    (Store.parentPayloadStatus_eq_full_iff gloas).mpr bid] at walk
  exact ⟨through, Store.isAncestor_trans held (parentEq ▸ parentFound) through
    (Store.isAncestor_of_getAncestor walk)⟩

end PreviousSlot

section Helpers

/-- For a block other than the anchor, its stored state holds its bid at the slot of its header. -/
private theorem stored_latestBid
    -- The store, block root, block and stored state.
    {s : Store preset} {r : Root} {parent : BeaconBlock preset fork}
    {post : BeaconState preset fork}
    -- The store is reachable from the anchor.
    (reach : Store.ReachableAt config anchorState anchorBlock s)
    -- The block is stored at `r` and differs from the anchor block.
    (found : s.blocks[r]? = some ⟨fork, parent⟩) (other : parent ≠ anchorBlock)
    -- The store holds `post` at `r`.
    (held : s.blockStates[r]? = some ⟨fork, post⟩)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) :
    -- The latest bid of `post` is the bid of the block, at the slot of the latest header.
    post.latestExecutionPayloadBid gloas = (parent.body.signedExecutionPayloadBid gloas).message ∧
      (post.latestExecutionPayloadBid gloas).slot = post.latestBlockHeader.slot := by
  obtain ⟨kept, keptHeld, -, history⟩ := reach.blockStatesFromParents found
  simp only [held, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
    at keptHeld
  subst keptHeld
  obtain ⟨_, _, _, _, -, msg, -, ok⟩ := history other
  obtain ⟨run, rfl⟩ := stateTransition_steps ok
  have processed := run.block.processedOk
  rw [msg] at processed
  exact ⟨latestExecutionPayloadBid_processBlock gloas processed,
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
    {s : Store preset} {r : Root} {gloas : .glamsterdam ≤ fork}
    -- The store is reachable from the anchor.
    (reach : Store.ReachableAt config anchorState anchorBlock s)
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The builder debt invariant holds at the anchor state.
    (debt : BuilderDebtCovered anchorState gloas)
    -- The store holds `post` at `r`.
    {post : BeaconState preset fork} (held : s.blockStates[r]? = some ⟨fork, post⟩) :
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
    {s next : Store preset} {signed : SignedBeaconBlock preset fork}
    {post : BeaconState preset fork}
    -- The parent post-state is stored at the parent root.
    (held : s.blockStates[signed.message.parentRoot]? = some ⟨fork, post⟩)
    -- The block root is not already in the store.
    (fresh : ∀ root, hashTreeRoot signed.message = .ok root → s.blocks.contains root = false)
    -- Importing the signed block succeeds with `next`.
    (added : s.onBlock config checks sources signed = .ok next) :
    -- The block hashes to `root`, whose stored state equals the state transition output.
    ∃ root after, hashTreeRoot signed.message = .ok root ∧
      next.blockStates[root]? = some ⟨fork, after⟩ ∧
      stateTransition config checks sources.engine post signed true = .ok after := by
  have step := added
  unfold Store.onBlock at step
  obtain ⟨root, hashed, -⟩ := bind_ok_iff.mp step
  have hashed := mapError_ok_iff.mp hashed
  have new : ¬ s.blocks.contains root := Bool.eq_false_iff.mp (fresh root hashed)
  obtain ⟨-, -, input, after, read, ok, saved⟩ := Store.onBlock_new hashed new added
  rw [held, Option.some.injEq] at read
  subst read
  -- The store holds the parent state at the fork of the block, so no upgrade runs on the way.
  exact ⟨root, after, hashed, saved, stateTransition_of_stateTransitionAcross ok⟩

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
    -- The parent requests have the root in the parent bid, and applying them gives `mid`.
    parentRequestsRoot config (pre.latestExecutionPayloadBid gloas)
        (body.parentExecutionRequests gloas) =
        .ok (pre.latestExecutionPayloadBid gloas).executionRequestsRoot ∧
      applyParentExecutionPayload config checks pre gloas
        (body.parentExecutionRequests gloas) = .ok mid := by
  unfold processParentExecutionPayload at ok
  dsimp only at ok
  rw [ite_eq_right (not_not.mpr full)] at ok
  obtain ⟨root, rooted, tail⟩ := bind_ok_iff.mp ok
  obtain ⟨_, equal, applied⟩ := bind_ok_iff.mp tail
  exact ⟨(ensure_ok_iff.mp equal) ▸ rooted, applied⟩

/-- A head above the full node of the previous slot is either that full node or a direct child. -/
private theorem vote_head_cases
    -- The store, parent root, next slot, parent and head blocks, head node and attestation fields.
    {s : Store preset} {r : Root} {next : Slot}
    {parent headBlock : BeaconBlock preset fork} {head : ForkChoiceNode}
    {data : AttestationData} {i : CommitteeIndex}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The parent block is stored at `r` and sits one slot before `next`.
    (found : s.blocks[r]? = some ⟨fork, parent⟩)
    (succ : Uint64.addChecked parent.slot 1 = .ok next)
    -- The head descends from the full node of `r`.
    (full : s.isAncestor fork head { root := r, payloadStatus := .full } = .ok true)
    -- The head block is stored and sits at or before `next`.
    (known : s.blocks[head.root]? = some ⟨fork, headBlock⟩) (bound : headBlock.slot ≤ next)
    -- The attestation data index matches the fork-choice head.
    (index : attestationDataIndex fork next headBlock.slot i head.payloadStatus = .ok data.index) :
    -- The head is the full node with index 1, or a block of slot `next` built on it with index 0.
    (head = { root := r, payloadStatus := .full } ∧ data.index = 1) ∨
      (headBlock.slot = next ∧ headBlock.parentRoot = r ∧ data.index = 0 ∧
        (headBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (parent.body.signedExecutionPayloadBid gloas).message.blockHash) := by
  obtain ⟨block, read, walk⟩ := (Store.isAncestor_full_iff gloas).mp full
  obtain rfl : block = ⟨fork, parent⟩ := Option.some.inj (read.symm.trans found)
  change s.getAncestor fork head parent.slot = .ok _ at walk
  have sum := (Uint64.addChecked_ok_iff.mp succ).2
  rw [UInt64.toNat_one] at sum
  obtain ⟨start, held, cases⟩ := Store.getAncestor_ok_cases walk
  have same : start = ⟨fork, headBlock⟩ := Option.some.inj (held.symm.trans known)
  subst start
  rw [UInt64.le_iff_toNat_le] at bound
  simp only [ForkedBeaconBlock.slot_mk] at cases
  rcases cases with stop | ⟨above, prev, prevHeld, lower, reached⟩
  · have eq := Except.ok.inj ((Store.getAncestor_of_le known stop).symm.trans walk)
    have different : headBlock.slot ≠ next := by
      rw [UInt64.le_iff_toNat_le] at stop
      intro heq
      rw [heq] at stop
      omega
    rw [eq, attestationDataIndex_of_glamsterdam_of_ne gloas different] at index
    exact .inl ⟨eq, (Except.ok.inj index).symm⟩
  · rw [UInt64.le_iff_toNat_le] at above
    rw [UInt64.lt_iff_toNat_lt] at lower
    have atNext : headBlock.slot = next := UInt64.toNat_inj.mp (by omega)
    have le : prev.slot ≤ parent.slot := UInt64.le_iff_toNat_le.mpr (by omega)
    rw [Store.getAncestor_of_le (node := ⟨ForkedBeaconBlock.parentRoot ⟨fork, headBlock⟩,
      Store.parentPayloadStatus fork ⟨fork, headBlock⟩ prev⟩) prevHeld le] at reached
    have eq := Except.ok.inj reached
    have rootEq : headBlock.parentRoot = r := congrArg ForkChoiceNode.root eq
    have status := congrArg ForkChoiceNode.payloadStatus eq
    have prevAt : s.blocks[r]? = some prev := by
      rw [← rootEq]
      exact prevHeld
    obtain rfl : prev = ⟨fork, parent⟩ := Option.some.inj (prevAt.symm.trans found)
    rw [attestationDataIndex_of_glamsterdam_of_eq gloas atNext] at index
    exact .inr ⟨atNext, rootEq, (Except.ok.inj index).symm,
      (Store.parentPayloadStatus_eq_full_iff gloas).mp status⟩

end Helpers

/-- A timely payload puts an honest next-slot vote through the block on its full node or a child. -/
theorem VoteAt.head_full_of_timely {anchor : Store preset}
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
    (found : ((e.world n).state v).blocks[r]? = some ⟨fork, parent⟩)
    -- The parent block is at the slot just before `next`.
    (succ : Uint64.addChecked parent.slot 1 = .ok next)
    {tv av : Array (Option Bool)}
    -- The store holds the timeliness votes for the parent block.
    (times : ((e.world n).state v).payloadTimelinessVote[r]? = some tv)
    -- More than half of the PTC voted timely.
    (timely : tv.size / 2 < tv.toList.countP (· == some true))
    -- The store holds the availability votes for the parent block.
    (votes : ((e.world n).state v).payloadDataAvailabilityVote[r]? = some av)
    -- More than half of the PTC voted available.
    (available : av.size / 2 < av.toList.countP (· == some true))
    {nodes : List ForkChoiceNode}
    -- The store computes its filtered node tree.
    (tree : ((e.world n).state v).getFilteredNodeTree config fork = .ok nodes)
    -- The full node of the parent block is viable.
    (viable : { root := r, payloadStatus := .full } ∈ nodes)
    -- The head of the store goes through the parent block.
    (through : ∀ h, ((e.world n).state v).getHead config fork = .ok h →
      ((e.world n).state v).isAncestor fork h { root := r } = .ok true) :
    -- There exists a fork-choice head `head` for the voter's store.
    ∃ head,
      -- The store selects `head`.
      ((e.world n).state v).getHead config fork = .ok head ∧
      -- The attestation votes for `head.root`.
      att.data.beaconBlockRoot = head.root ∧
      -- The head descends from the full node of the parent block.
      ((e.world n).state v).isAncestor fork head { root := r, payloadStatus := .full } =
        .ok true ∧
      -- The head is the full node with index 1, or a block of slot `next` built on it with index 0.
      ((head = { root := r, payloadStatus := .full } ∧ att.data.index = 1) ∨
        ∃ child : BeaconBlock preset fork,
          ((e.world n).state v).blocks[head.root]? = some ⟨fork, child⟩ ∧
          child.slot = next ∧ child.parentRoot = r ∧ att.data.index = 0 ∧
          (child.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
            (parent.body.signedExecutionPayloadBid gloas).message.blockHash) := by
  have reach := e.reachable_of_start (start v honest ▸ Store.ReachableAt.anchor anchored) n
  obtain ⟨atSlot, -, head, block, headOk, known, voted, bound⟩ :=
    vote.data_head anchored anchorSlot start honest deadline dueOk inside
  have current := getCurrentSlot_of_attestationDeadline vote.genesis vote.upToDate.1
    deadline dueOk inside
  have full := reach.isAncestor_full_getHead_of_timely anchorSlot unknown gloas found succ
    current times timely votes available tree viable headOk (through head headOk)
  refine ⟨head, headOk, voted, full, ?_⟩
  obtain ⟨h, entry, _, _, read, held, -, -, made⟩ := vote.honestData
  obtain rfl : h = head := Except.ok.inj (read.symm.trans headOk)
  obtain rfl : entry = block := Option.some.inj (held.symm.trans known)
  obtain ⟨index, -, atState, -⟩ := getAttestationData_eq_ok_iff.mp made
  rw [← atState, atSlot] at index
  -- The head block is a block of the anchor's fork, as each block of the store.
  obtain ⟨child, rfl⟩ := reach.block_of_fork known
  rcases vote_head_cases gloas found succ full known bound index with fullCase | childCase
  · exact .inl fullCase
  · exact .inr ⟨child, known, childCase⟩

section SkippedSlots

open Models.ForkChoice

variable {anchor : Store preset}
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
    (found : ((e.world n).state v).blocks[root]? = some ⟨fork, block⟩)
    -- The first skipped slot immediately follows the block.
    (succ : Uint64.addChecked block.slot 1 = .ok skip)
    -- For the one-slot case, the proposal immediately follows the first skipped slot.
    (nextOk : Uint64.addChecked skip 1 = .ok next)
    -- In that case only this slot can hold an intervening child, and the proposer has none.
    (skipped : ∀ (r : Root) (b : BeaconBlock preset fork),
      ((e.world n).state v).blocks[r]? = some ⟨fork, b⟩ → b.parentRoot = root → b.slot ≠ skip)
    {nodes : List ForkChoiceNode}
    -- The proposer computes the filtered tree.
    (tree : ((e.world n).state v).getFilteredNodeTree config fork = .ok nodes)
    -- The full node of the block is viable.
    (fullIn : { root, payloadStatus := .full } ∈ nodes)
    -- The proposer's head goes through the pending node of the block.
    (through : ∀ head, ((e.world n).state v).getHead config fork = .ok head →
      ((e.world n).state v).isAncestor fork head { root } = .ok true)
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
      ((e.world n).state v).getCheckpointBlock fork root a.data.target.epoch =
        .ok a.data.target.root ∧
      let s := (e.world k).state w
      -- The voter does not hold a block at the parent root of the anchor.
      s.blocks[anchorBlock.parentRoot]? = none ∧
      -- The voter holds the same block as the proposer.
      s.blocks[root]? = some ⟨fork, block⟩ ∧
      -- The voter holds no child of the block in the first skipped slot.
      (∀ (r : Root) (b : BeaconBlock preset fork),
        s.blocks[r]? = some ⟨fork, b⟩ → b.parentRoot = root → b.slot ≠ skip) ∧
      -- The voter's head goes through the pending node of the block.
      (∀ h, s.getHead config fork = .ok h → s.isAncestor fork h { root } = .ok true) ∧
      -- The voter computes the filtered tree.
      ∃ ns tv av, s.getFilteredNodeTree config fork = .ok ns ∧
        -- The full node of the block is viable.
        { root, payloadStatus := .full } ∈ ns ∧
        -- A majority of the payload committee voted that the payload was timely.
        (s.payloadTimelinessVote)[root]? = some tv ∧
        tv.size / 2 < tv.toList.countP (· == some true) ∧
        -- A majority voted that the data was available.
        (s.payloadDataAvailabilityVote)[root]? = some av ∧
        av.size / 2 < av.toList.countP (· == some true))
    {state : BeaconState preset fork}
    -- The proposer holds the state of its justified checkpoint.
    (stateOk : ((e.world n).state v).checkpointState
      ((e.world n).state v).justifiedCheckpoint = .ok ⟨fork, state⟩)
    -- The selected validators are active and unslashed in that state.
    (active : backers.image UInt64.toNat ⊆ Store.voters state)
    -- Their stake covers the weight of the empty node, including any boost it receives.
    (margin : { root, payloadStatus := .empty } ∈ nodes →
      let s := (e.world n).state v
      ∀ lower : s.ParentsBelow,
        weight (Store.voters state).insertNone
          (boostStake (balanceAt state) (s.boostScoreOfGloas config fork))
          ((Store.nodeView lower fork nodes).withBoost (s.boostedNode config fork))
          (some root, some false) ≤ stake (balanceAt state) (backers.image UInt64.toNat))

include anchored start anchorSlot honest proposal unknown succ tree fullIn through sync fits agree
  deadline votes stateOk active margin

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
    (delivered : ((e.world j).state v).blocks[root]? = some ⟨fork, block⟩)
    -- The proposer holds no child of the block in any intervening slot.
    (noChild : ∀ (r : Root) (b : BeaconBlock preset fork),
      ((e.world n).state v).blocks[r]? = some ⟨fork, b⟩ → b.parentRoot = root → b.slot < next →
        b.slot ≤ block.slot)
    -- The selected voters have no committee duty in a later epoch before the proposal.
    (free : ∀ w ∈ backers, ∀ s, computeEpochAtSlot preset skip < computeEpochAtSlot preset s →
      s < next → assignment.committee w s = none) :
    -- At proposal time each selected voter's latest vote supports the full node.
    (∀ w ∈ backers, ((e.world n).state v).latestNode fork w = some (some root, some true)) ∧
      -- The proposal names the block as its parent.
      signed.message.parentRoot = root ∧
        -- The proposed bid builds on the block hash of the parent bid.
        (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  classical
  have found := e.blocks_of_le later delivered
  have reach := e.reachable_of_start (start v honest ▸ Store.ReachableAt.anchor anchored) n
  have lower := reach.parentsBelow anchorSlot unknown
  have byProposal := e.currentSlot_le_of_time_le start honest honest (e.monotone_time later)
    (by rw [proposal.atTime]; exact proposal.upToDate) current proposal.currentSlot
  have first := (Uint64.addChecked_ok_iff.mp succ).2
  have second := (Uint64.addChecked_ok_iff.mp receiptOk).2
  simp only [UInt64.toNat_one] at first second
  have gap := UInt64.ne_of_lt (UInt64.lt_of_lt_of_le
    (show skip < receipt from UInt64.lt_iff_toNat_lt.mpr (by omega)) byProposal)
  have support (w) (hw : w ∈ backers) :
      ((e.world n).state v).latestNode fork w = some (some root, some true) := by
    obtain ⟨hwJ, c, k, a, i, vote, committees, checkpoint, absent, held, missed, above, ns,
      tv, av, filtered, viable, times, timely, data, available⟩ := votes w hw
    -- The receipt slot starts no later than the proposal.
    obtain ⟨_, proposalOk, -⟩ := proposal.atStart
    obtain ⟨_, beginOk, -, -⟩ := exists_timeAtSlotMs_of_le byProposal proposalOk
    obtain ⟨_, _, prevOk, dueOk, -⟩ := id deadline
    have inside := fits.due_lt_slot receiptOk prevOk beginOk dueOk
    -- With no child in the skipped slot, the duty vote names the block with index 1.
    obtain ⟨h, -, voted, -, cases⟩ := vote.head_full_of_timely (gloas := gloas) anchored start
      anchorSlot hwJ deadline dueOk inside absent held succ times timely data available filtered viable above
    obtain ⟨rfl, index⟩ := cases.resolve_right (by
      rintro ⟨child, childFound, atGap, parentEq, -⟩
      exact missed _ _ childFound parentEq atGap)
    change a.data.beaconBlockRoot = root at voted
    have earlier : block.slot < skip := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have known : ((e.world n).state v).blocks[a.data.beaconBlockRoot]? = some ⟨fork, block⟩ :=
      voted ▸ found
    -- The proposer already held the block at receipt, so it read the same target then.
    obtain ⟨_, _, boundary, target, le, -⟩ := Store.isAncestor_of_getCheckpointBlock checkpoint
    have atReceipt := e.reachable_of_start (start v honest ▸ Store.ReachableAt.anchor anchored) j
    have targetRead := Store.getCheckpointBlock_of_same_blocks atReceipt
      (fun _ _ _ left right => Option.some.inj (left.symm.trans (e.blocks_of_le later right)))
      boundary (UInt64.le_trans (reach.anchorSlot_le anchorSlot target) le)
      ⟨⟨fork, block⟩, delivered⟩ checkpoint
    obtain ⟨dataSlot, latest⟩ := vote.latestNode_at_proposal anchored start anchorSlot honest
      proposal gloas receiptOk later current ready sync fits agree deadline hwJ committees
      (free w hw) (voted ▸ delivered) (UInt64.le_of_lt earlier) (by rwa [voted])
    -- The block predates the vote, so index 1 contributes its weight to the full node.
    have supported := Store.getSupportedNode_of_lt_slot
      (message := ⟨fork, LatestMessage.ofAttestation a⟩) gloas
      (ForkedLatestMessage.slot?_mk gloas _) known
      (by change block.slot < a.data.slot; rwa [dataSlot])
    have present : (LatestMessage.ofAttestation a).payloadPresent gloas = true := by
      simp [LatestMessage.ofAttestation, index]
    rw [latest _ supported]
    simp [ForkedLatestMessage.payloadPresent_mk gloas, present, ForkChoiceNode.toModel,
      PayloadStatus.toStatus,
      show (LatestMessage.ofAttestation a).root = root from voted]
  refine ⟨support, proposal.extendsPayload_of_full found lower (fun r b held child before => ?_) ?_⟩
  · obtain ⟨c, rfl⟩ := reach.block_of_fork held
    exact noChild r c held child before
  · intro head headOk
    -- At the proposal the two nodes have their ordinary weights, and full wins a tie.
    refine Store.isAncestor_full_getHead_of_empty_weight_le lower gloas found succ
      proposal.currentSlot gap stateOk tree fullIn ?_ headOk (through head headOk)
    intro emptyIn
    refine (margin emptyIn lower).trans ?_
    rw [weight_withBoost]
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    apply stake_mono
    intro j member
    refine Finset.mem_filter.mpr ⟨active member, (some root, some true), ?_, .refl _⟩
    show ((e.world n).state v).latestNode fork j.toUInt64 = _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp member
    rw [show w.toNat.toUInt64 = w from UInt64.ofNat_toNat]
    exact support w hw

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
theorem ProposalAt.paymentRelease_of_timely {anchor : Store preset}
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
    (found : ((e.world n).state v).blocks[r]? = some ⟨fork, parent⟩)
    -- The parent block is distinct from the anchor block.
    (other : parent ≠ anchorBlock)
    -- The parent block is at the slot just before `next`.
    (succ : Uint64.addChecked parent.slot 1 = .ok next)
    {tv av : Array (Option Bool)}
    -- The store holds the timeliness votes for the parent block.
    (times : ((e.world n).state v).payloadTimelinessVote[r]? = some tv)
    -- More than half of the PTC voted timely.
    (timely : tv.size / 2 < tv.toList.countP (· == some true))
    -- The store holds the availability votes for the parent block.
    (votes : ((e.world n).state v).payloadDataAvailabilityVote[r]? = some av)
    -- More than half of the PTC voted available.
    (available : av.size / 2 < av.toList.countP (· == some true))
    {nodes : List ForkChoiceNode}
    -- The store computes its filtered node tree.
    (tree : ((e.world n).state v).getFilteredNodeTree config fork = .ok nodes)
    -- The full node of the parent block is viable.
    (viable : { root := r, payloadStatus := .full } ∈ nodes)
    -- The head of the store goes through the parent block.
    (through : ∀ h, ((e.world n).state v).getHead config fork = .ok h →
      ((e.world n).state v).isAncestor fork h { root := r } = .ok true)
    -- The preset has a payment quorum of at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- An epoch has at least two slots.
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The builder debt invariant holds at the anchor state.
    (debt : BuilderDebtCovered anchorState gloas) :
    -- There exist states `post`, `pre` and `mid`, a store `out`, a root and its state `after`.
    ∃ post pre mid out root after,
      -- The store holds `post` for the parent, and the empty slots up to `next` take it to `pre`.
      ((e.world n).state v).blockStates[r]? = some ⟨fork, post⟩ ∧
      processSlots config checks post next = .ok pre ∧
      -- The state `pre` has the bid of the parent as its latest bid, at the slot of the parent.
      pre.latestExecutionPayloadBid gloas = (parent.body.signedExecutionPayloadBid gloas).message ∧
      pre.latestBlockHeader.slot = parent.slot ∧
      -- Importing the proposal succeeds, and the new store holds `after` at its root.
      ((e.world n).state v).onBlock config checks sources signed = .ok out ∧
      hashTreeRoot signed.message = .ok root ∧
      out.blockStates[root]? = some ⟨fork, after⟩ ∧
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
  have reach := e.reachable_of_start (start v honest ▸ Store.ReachableAt.anchor anchored) n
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
