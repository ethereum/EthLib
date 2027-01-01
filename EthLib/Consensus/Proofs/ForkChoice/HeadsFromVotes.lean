module

public import EthLib.Consensus.Proofs.ForkChoice.BuilderRevealNextSlot
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements

/-!
# Honest heads from honest votes

Honest votes for a block keep it on later honest heads that keep a base, the block or its ancestor.

Heads through the base are a premise, which a fast confirmation call or this result can give.

So an [EIP-7732] payload survives a dishonest next proposer with no head assumed through its block.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7732.md#fork-choice
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Serialization.Ssz.SszType Models.ForkChoice

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- The supporters of a block outweigh the conflicts below a base, plus the boost.

The block is the base or descends from it.

It holds in each up-to-date honest store from time `first` through time `last`.

The block must stay viable there.

Votes that do not support the base do not count against the block.

The parent root of the anchor must also name no block in these stores. -/
def HonestVotesLeadBelow
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J) (gloas : .glamsterdam ≤ fork) (base root : Root)
    (block : BeaconBlock preset fork) (voters : Finset ValidatorIndex) (first last : ℕ) : Prop :=
  ∀ u ∈ J, ∀ k, first ≤ (e.world k).time → (e.world k).time ≤ last →
    UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) →
    let s := (e.world k).state u
    -- The parent root of the anchor names no block there.
    s.blocks[anchorBlock.parentRoot]? = none ∧
    -- The block is the base or descends from it.
    s.isAncestor { root } { root := base } = .ok true ∧
    -- Some node of the block is viable, with any payload status.
    ∃ ns status justified, s.getFilteredNodeTree config = .ok ns ∧
      { root, payloadStatus := status } ∈ ns ∧
      -- The receiver reads its justified state.
      s.checkpointState s.justifiedCheckpoint = .ok justified ∧
      ∃ supporters : Finset ValidatorIndex,
        -- Each supporter is a voter, or honest with a latest vote after the slot of the block.
        (∀ w ∈ supporters, w ∈ voters ∨
          w ∈ J ∧ ∃ message, s.latestMessages[w]? = some message ∧
            block.slot < message.slot gloas) ∧
        -- The supporters are active and unslashed in the justified state.
        supporters.image UInt64.toNat ⊆ Store.voters justified ∧
        -- Their stake exceeds the conflicting stake below the base plus the applicable boost.
        ∀ lower, s.stakeAgainstNodeBelow lower justified base root +
          s.boostScoreOfGloas config gloas <
            stake (balanceAt justified) (supporters.image UInt64.toNat)

/-- Honest votes for a block are sent at time `deadline`, and honest stores can count them.

The receivers are the up-to-date honest stores at each event from time `first` through `last`. -/
def HonestVotesDelivered
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J) (root : Root) (block : BeaconBlock preset fork)
    (voters : Finset ValidatorIndex) (deadline first last : ℕ) : Prop :=
  ∃ target,
    -- These honest voters name the block at that deadline.
    (∀ w ∈ voters, w ∈ J ∧ ∃ c m a i, VoteAt e w block.slot c deadline m a i ∧
      a.data.beaconBlockRoot = root ∧
      -- Their votes share a target root and pass the committee check.
      a.data.target.root = target ∧
      VoteCommittees (config := config) (checks := checks) ((e.world m).state w) a) ∧
    -- Each receiver was up to date at time `first`, at or before the event in question.
    ∀ u ∈ J, ∀ k, first ≤ (e.world k).time → (e.world k).time ≤ last →
      UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) →
      ∃ j ≤ k, (e.world j).time = first ∧
        UpToDate config checks sources (e.world j).time ((e.world j).view u)
          ((e.world j).state u) ∧
        -- It then held the block and read the same target on it.
        ((e.world j).state u).blocks[root]? = some block ∧
        ((e.world j).state u).getCheckpointBlock root (computeEpochAtSlot preset block.slot) =
          .ok target

variable {anchor : Store preset fork}
  -- The anchor state and block give the anchor store.
  (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
  -- All honest validators start there.
  (start : ∀ w ∈ J, e.start w = anchor)
  -- The anchor block is no later than the anchor state.
  (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
  -- The execution is synchronous with delay `Δ`.
  {Δ : ℕ} (sync : e.Synchronous Δ)
  -- The delay fits between the attestation deadline and the next slot.
  (fits : DelayFits fork config genesisTimeMs Δ)
  -- The fork is Gloas or later.
  (gloas : .glamsterdam ≤ fork)

include anchored start anchorSlot sync fits

/-- Honest votes for a block extend a cover of honest heads from a base to it.

The base is the block or an ancestor of it, and the heads through it are a premise.

The cover of the block starts one slot after it and ends where the cover of the base ends. -/
theorem honestHeadsCover_of_votes
    -- Honest stores agree on blocks at each root through the time limit.
    {limit : ℕ} (consistent : ¬ HonestCollision (e := e) limit)
    -- This validator is honest.
    {v : ValidatorIndex} (honest : v ∈ J) {n : ℕ}
    -- Its store follows the genesis time.
    (genesis : ((e.world n).state v).genesisTimeMs = genesisTimeMs)
    {base root : Root} {block : BeaconBlock preset fork} {next : Slot} {first : UInt64}
    -- The slot of the block has a successor.
    (nextOk : Uint64.addChecked block.slot 1 = .ok next)
    -- The successor starts at `first`.
    (firstOk : computeTimeAtSlotMs config genesisTimeMs next = .ok first)
    -- The slot of the block has this attestation deadline.
    {d : ℕ} (deadline : IsAttestationDeadline fork config genesisTimeMs block.slot d)
    -- Honest votes for the block arrive.
    {voters : Finset ValidatorIndex}
    (votes : HonestVotesDelivered e root block voters d first.toNat limit)
    -- They lead below the base at each up-to-date honest store.
    (lead : HonestVotesLeadBelow e gloas base root block voters first.toNat limit)
    -- Assumed: honest heads keep the base from the slot after the block through the limit.
    (baseCovers : HonestHeadsCover (e := e) base first.toNat (limit + 1)) :
    -- Honest heads keep the block over the same time.
    HonestHeadsCover (e := e) root first.toNat (limit + 1) := by
  obtain ⟨target, cast, receivers⟩ := votes
  intro time low high u hu k head atTime ready headOk
  refine isAncestor_on_honest_heads_of_votes anchored start anchorSlot gloas sync fits consistent
    honest genesis rfl nextOk firstOk deadline cast receivers ?_ u hu k head (by omega) (by omega)
    ready headOk
  intro w hw m from_ to_ updated
  obtain ⟨absent, above, ns, status, justified, filtered, viable, read, rest⟩ :=
    lead w hw m from_ to_ updated
  refine ⟨absent, base, fun h ok => baseCovers _ from_ (by omega) w hw m h rfl updated ok, ?_,
    ns, status, justified, filtered, viable, read, rest⟩
  intro lower
  -- The computed ancestry gives the same relation in the tree.
  obtain ⟨_, baseFound⟩ := Store.held_of_isAncestor above
  exact (Store.isAncestor_iff_of_gloas (lower := lower) gloas baseFound above).mp rfl

/-- A timely payload is in the chain of an honest proposal two slots after its block.

Whatever the proposer of the slot between does, honest votes for the block keep it on honest heads.

No head through the block is assumed, only heads through a base, the block or an ancestor of it. -/
theorem ProposalAt.payload_included_of_votes
    -- The proposer is honest, and proposes at slot `next`.
    {v : ValidatorIndex} (honest : v ∈ J) {voted next : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v next time n signed)
    {root : Root} {block : BeaconBlock preset fork}
    -- The slot `voted` lies between the block and the proposal.
    (votedOk : Uint64.addChecked block.slot 1 = .ok voted)
    -- The proposal is in the slot after it.
    (nextOk : Uint64.addChecked voted 1 = .ok next)
    -- Honest stores agree on blocks at each root through the proposal time.
    (agree : ¬ HonestCollision (e := e) time)
    -- The slot between starts at `first`.
    {first : UInt64} (firstOk : computeTimeAtSlotMs config genesisTimeMs voted = .ok first)
    -- The slot of the block has this attestation deadline.
    {ownDeadline : ℕ}
    (ownDue : IsAttestationDeadline fork config genesisTimeMs block.slot ownDeadline)
    -- Honest votes for the block in its own slot arrive.
    {own : Finset ValidatorIndex}
    (ownVotes : HonestVotesDelivered e root block own ownDeadline first.toNat time)
    -- They lead below the base at each up-to-date honest store through the proposal time.
    {base : Root} (lead : HonestVotesLeadBelow e gloas base root block own first.toNat time)
    -- Assumed: honest heads keep the base over that time.
    (baseCovers : HonestHeadsCover (e := e) base first.toNat (time + 1))
    -- The slot between has this attestation deadline.
    {d : ℕ} (deadline : IsAttestationDeadline fork config genesisTimeMs voted d)
    {backers : Finset ValidatorIndex}
    -- Each selected validator is honest, and votes at that deadline.
    (votes : ∀ w ∈ backers, w ∈ J ∧ ∃ c k a i, VoteAt e w voted c d k a i ∧
      -- The vote passes the committee check.
      VoteCommittees (config := config) (checks := checks) ((e.world k).state w) a ∧
      -- The proposer reads the target checkpoint of the vote on the voted block.
      ((e.world n).state v).getCheckpointBlock a.data.beaconBlockRoot a.data.target.epoch =
        .ok a.data.target.root ∧
      let s := (e.world k).state w
      -- The full node of the block is viable there.
      (∀ nodes, s.getFilteredNodeTree config = .ok nodes →
        { root, payloadStatus := .full } ∈ nodes) ∧
      ∃ tv av,
        -- More than half of the payload committee voted that the payload came on time.
        (s.payloadTimelinessVote gloas)[root]? = some tv ∧
        ptcThreshold preset < tv.toList.countP (· == some true) ∧
        -- More than half voted that the data was available.
        (s.payloadDataAvailabilityVote gloas)[root]? = some av ∧
        ptcThreshold preset < av.toList.countP (· == some true))
    -- The selected validators are active and unslashed in the proposer's justified state.
    (active : ∀ state, ((e.world n).state v).checkpointState
      ((e.world n).state v).justifiedCheckpoint = .ok state →
        backers.image UInt64.toNat ⊆ Store.voters state)
    -- The full node of the block is viable.
    (fullIn : ∀ nodes, ((e.world n).state v).getFilteredNodeTree config = .ok nodes →
      { root, payloadStatus := .full } ∈ nodes)
    -- If the empty node is viable, their stake covers its weight, including any boost it receives.
    (margin : let s := (e.world n).state v
      ∀ state nodes, s.checkpointState s.justifiedCheckpoint = .ok state →
      s.getFilteredNodeTree config = .ok nodes →
      { root, payloadStatus := .empty } ∈ nodes → ∀ lower : s.ParentsBelow,
        weight (Store.voters state).insertNone
          (boostStake (balanceAt state) (s.boostScoreOfGloas config gloas))
          ((Store.nodeView lower nodes).withBoost (s.boostedNode config gloas))
          (some root, some false) ≤ stake (balanceAt state) (backers.image UInt64.toNat)) :
    -- Either the proposal builds on the block and on its payload.
    (signed.message.parentRoot = root ∧
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash) ∨
      -- Or it builds on a block of the slot between, which builds on the block and on its payload.
      ∃ child, ((e.world n).state v).blocks[signed.message.parentRoot]? = some child ∧
        child.slot = voted ∧ child.parentRoot = root ∧
        (child.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  -- The votes for the block keep it on honest heads through the proposal.
  have cover := honestHeadsCover_of_votes anchored start anchorSlot sync fits gloas agree honest
    proposal.genesis votedOk firstOk ownDue ownVotes lead baseCovers
  -- The deadline of the slot between lies in that time.
  obtain ⟨_, beginOk, timeEq⟩ := proposal.atStart
  have before := fits.before_boundary nextOk firstOk beginOk deadline
  have since : first.toNat ≤ d := by
    obtain ⟨_, _, slotOk, -, deadlineEq⟩ := id deadline
    rw [firstOk, Except.ok.injEq] at slotOk
    subst slotOk
    omega
  -- The proposer held the block at the start of that slot, and still holds it.
  have ready : UpToDate config checks sources (e.world n).time ((e.world n).view v)
      ((e.world n).state v) := by
    rw [proposal.atTime]
    exact proposal.upToDate
  have low : first.toNat ≤ (e.world n).time := by
    rw [proposal.atTime]
    omega
  obtain ⟨_, -, receivers⟩ := id ownVotes
  obtain ⟨_, earlier, -, -, stored, -⟩ := receivers v honest n low proposal.atTime.le ready
  have found := e.blocks_of_le earlier stored
  have unknown := (lead v honest n low proposal.atTime.le ready).1
  refine proposal.payload_included_of_next_slot_votes anchored start anchorSlot sync fits honest
    unknown found votedOk nextOk agree deadline (fun w hw => ?_) active fullIn
    (fun head headOk => ?_) margin
  · obtain ⟨voter, c, k, a, i, vote, committees, checkpoint, rest⟩ := votes w hw
    have voterReady : UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) := by
      rw [vote.atTime]
      exact vote.upToDate
    have inTime : first.toNat ≤ (e.world k).time ∧ (e.world k).time ≤ time := by
      rw [vote.atTime]
      omega
    exact ⟨voter, c, k, a, i, vote, committees, checkpoint,
      (lead w voter k inTime.1 inTime.2 voterReady).1,
      fun h ok => cover d since (by omega) w voter k h vote.atTime voterReady ok, rest⟩
  · exact cover time (by omega) (by omega) v honest n head proposal.atTime ready headOk

end EthLib.Consensus.Models.Network
