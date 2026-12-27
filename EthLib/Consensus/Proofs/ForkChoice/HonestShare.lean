module

public import EthLib.Consensus.Proofs.ForkChoice.HeadsFromVotes
import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators

/-!
# Builder reveal safety from the dishonest stake in the committees

Take a timely payload, a dishonest or missing proposal in the next slot, and an honest one after it.

The honest proposal builds on the payload when a few committees hold little dishonest stake.

Honest heads through a base, viable nodes and the payload committee votes are assumed.

The base is the block or an ancestor of it.

Assumption 2 of [arXiv 2405.00549v4][fcr] bounds the dishonest stake of committees too.

[fcr]: https://arxiv.org/abs/2405.00549v4
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models Models.ForkChoice Serialization.Ssz.SszType

variable {preset : Preset} {fork : Fork} {config : Config}

/-- The members of some committees that count in a state: active there and not slashed.

The fork choice gives a slashed validator no weight. -/
def Store.countedMembers (state : BeaconState preset fork)
    (participants : Std.TreeSet ValidatorIndex) : Finset ValidatorIndex :=
  {v ∈ participants.toList.toFinset | v.toNat ∈ Store.voters state}

open scoped Classical in
/-- Honest voters outweigh the boost and every committee member that could oppose them.

The committees are those from slot `low` to slot `high`, as the head gives them.

Each dishonest member counts as an opponent, whatever it votes. -/
def HonestVotersLead (store : Store preset fork) (state : BeaconState preset fork)
    (J : Set ValidatorIndex) (head : Root) (low high : Slot) (voters : Finset ValidatorIndex)
    (astray : Set ValidatorIndex) (boost : ℕ) : Prop :=
  ∃ members, store.getCommitteesBetweenSlots head low high = .ok members ∧
    -- The opponents are the counted members that are dishonest or astray, each once.
    boost + stake (fun v => balanceAt state v.toNat)
        {v ∈ Store.countedMembers state members | v ∉ J ∨ v ∈ astray} <
      stake (fun v => balanceAt state v.toNat) {v ∈ voters | v ∈ J ∧ v.toNat ∈ Store.voters state}

/-- In one store, honest voters carry a block against the committees after a base.

The last slot of the committees is `high`. -/
def HonestVotersCarry (config : Config) (anchorBlock : BeaconBlock preset fork)
    (gloas : .glamsterdam ≤ fork) (s : Store preset fork) (J : Set ValidatorIndex)
    (base root : Root) (baseBlock block : BeaconBlock preset fork) (high : Slot)
    (voters : Finset ValidatorIndex) (astray : Set ValidatorIndex) : Prop :=
  -- The parent root of the anchor names no block there.
  s.blocks[anchorBlock.parentRoot]? = none ∧
  -- The store holds the base, and the block is the base or descends from it.
  s.blocks[base]? = some baseBlock ∧ s.isAncestor { root } { root := base } = .ok true ∧
  -- The rest reads the justified state and the head.
  ∀ justified head, s.checkpointState s.justifiedCheckpoint = .ok justified →
    s.getHead config = .ok head →
    -- Each position of the registry fits a validator index.
    justified.RegistryIndexable ∧
    -- By the slot of the block, only astray honest validators vote against it below the base.
    (∀ w ∈ J, w.toNat ∈ Store.voters justified → w ∉ astray →
      ∀ message, s.latestMessages[w]? = some message → message.slot gloas ≤ block.slot →
      ∀ node, s.latestNode w = some node →
      ∀ lower : s.ParentsBelow, (Store.nodeTree lower).Ancestor (some base, none) node →
        (Store.nodeTree lower).Ancestor node (some root, none) ∨
          (Store.nodeTree lower).Ancestor (some root, none) node) ∧
    -- The voters outweigh the committees of the slots after the base.
    HonestVotersLead s justified J head.root (baseBlock.slot + 1) high voters astray
      (s.boostScoreOfGloas config gloas)

/-! ## Counting -/

/-- Counted opponents from the committees, with the boost, weigh less than the honest voters. -/
private theorem HonestVotersLead.stake_lt {store : Store preset fork}
    {state : BeaconState preset fork} {J astray : Set ValidatorIndex} {head : Root}
    {low high : Slot} {voters : Finset ValidatorIndex} {boost : ℕ}
    [DecidablePred fun v : ValidatorIndex => v ∈ J ∧ v.toNat ∈ Store.voters state]
    (lead : HonestVotersLead store state J head low high voters astray boost)
    -- Each position of the registry fits a validator index.
    (indexable : state.RegistryIndexable)
    -- The opponents count in the state.
    {opponents : Finset ℕ} (counted : opponents ⊆ Store.voters state)
    -- They come from the committees.
    (inside : ∀ members, store.getCommitteesBetweenSlots head low high = .ok members →
      ∀ i ∈ opponents, i.toUInt64 ∈ members)
    -- The honest ones are astray.
    (kinds : ∀ i ∈ opponents, i.toUInt64 ∈ J → i.toUInt64 ∈ astray) :
    -- The honest voters that count outweigh them and the boost.
    stake (balanceAt state) opponents + boost < stake (balanceAt state)
      ({v ∈ voters | v ∈ J ∧ v.toNat ∈ Store.voters state}.image UInt64.toNat) := by
  classical
  obtain ⟨all, allOk, size⟩ := lead
  have back : ∀ i ∈ opponents, i.toUInt64.toNat = i := fun i mem =>
    toNat_toUInt64_of_indexable indexable
      (Finset.mem_range.mp (Finset.mem_filter.mp (counted mem)).1)
  -- The positions and the indices of the opponents carry the same stake.
  have moved : stake (balanceAt state) opponents =
      stake (fun v : ValidatorIndex => balanceAt state v.toNat)
        (opponents.image Nat.toUInt64) := by
    unfold stake
    rw [Finset.sum_image fun i hi j hj same =>
      (back i hi).symm.trans ((congrArg UInt64.toNat same).trans (back j hj))]
    exact Finset.sum_congr rfl fun i hi => by rw [back i hi]
  have voted : stake (balanceAt state)
      ({v ∈ voters | v ∈ J ∧ v.toNat ∈ Store.voters state}.image UInt64.toNat) =
      stake (fun v : ValidatorIndex => balanceAt state v.toNat)
        {v ∈ voters | v ∈ J ∧ v.toNat ∈ Store.voters state} :=
    Finset.sum_image fun _ _ _ _ same => UInt64.toNat_inj.mp same
  rw [moved, voted, Nat.add_comm _ boost]
  refine ((Nat.add_le_add_left (stake_mono fun v mem => ?_) boost).trans_lt size).trans_eq ?_
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp mem
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
      (Std.TreeSet.mem_toList.mpr (inside all allOk i hi)), ?_⟩, ?_⟩
    · rw [back i hi]
      exact counted hi
    · by_cases honest : i.toUInt64 ∈ J
      · exact .inr (kinds i hi honest)
      · exact .inl honest
  · -- The two sets differ only in how membership is decided.
    congr

namespace Models.Network

variable {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

variable {anchor : Store preset fork}
  -- The anchor state and block give the anchor store.
  (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
  -- All honest validators start there.
  (start : ∀ w ∈ J, e.start w = anchor)
  -- The anchor block is no later than the anchor state.
  (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
  -- The fork is Gloas or later.
  (gloas : .glamsterdam ≤ fork)
  -- The minimum seed lookahead is at least one epoch.
  (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
  -- The maximum seed lookahead is at least one epoch.
  (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
  -- The ring of RANDAO mixes holds more than the minimum seed lookahead plus three epochs.
  (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)

/-! ## The committees of the votes -/

section Members

variable
  -- Honest stores agree on blocks at each root through the time limit.
  {limit : ℕ} (agree : ¬ HonestCollision (e := e) limit)
  -- The receiver is honest and up to date at this event, by the limit.
  {u : ValidatorIndex} (receiver : u ∈ J) {k : ℕ} (bounded : (e.world k).time ≤ limit)
  (ready : UpToDate config checks sources (e.world k).time ((e.world k).view u)
    ((e.world k).state u))
  -- Its head goes through the base, which it holds.
  {base : Root} {baseBlock : BeaconBlock preset fork}
  (baseFound : ((e.world k).state u).blocks[base]? = some baseBlock)
  {head : ForkChoiceNode} (headOk : ((e.world k).state u).getHead config = .ok head)
  (through : ((e.world k).state u).isAncestor head { root := base } = .ok true)
  -- Its slot is `current`, the slot before is `high`, and the slot after the base is `after`.
  {current after high : Slot}
  (slotOk : ((e.world k).state u).getCurrentSlot config = .ok current)
  (afterOk : Uint64.addChecked baseBlock.slot 1 = .ok after)
  (highOk : Uint64.subChecked current 1 = .ok high)
  -- The slot before is at most one epoch after the base.
  (near : (computeEpochAtSlot preset high).toNat ≤
    (computeEpochAtSlot preset baseBlock.slot).toNat + 1)
  (lower : ((e.world k).state u).ParentsBelow)

include anchored start anchorSlot gloas minLookahead maxLookahead ring agree receiver bounded ready
  baseFound headOk through slotOk afterOk highOk near

/-- A counted vote strictly below the base comes from the committees of the slots after the base. -/
private theorem mem_committees_of_supporter {members : Std.TreeSet ValidatorIndex}
    -- The members are those of the committees between these slots.
    (membersOk : ((e.world k).state u).getCommitteesBetweenSlots head.root after high =
      .ok members) {state : BeaconState preset fork} {nodes : List ForkChoiceNode}
    {c : Option Root × Status}
    -- The node is strictly below the base.
    (strict : c ≠ (some base, none))
    -- It is in the subtree of the base.
    (below : (Store.nodeTree lower).Ancestor (some base, none) c) {i : ℕ}
    -- The position counts, and its latest vote is in the subtree of the node.
    (supporter : i ∈ supporters (Store.voters state) (Store.nodeView lower nodes) c) :
    -- Its validator is a member.
    i.toUInt64 ∈ members := by
  obtain ⟨oneLe, highNat⟩ := subChecked_ok_iff.mp highOk
  simp only [UInt64.toNat_one] at oneLe highNat
  have agreeOn := (e.blocksAgree_or_collision limit).resolve_right agree
  -- No vote is two epochs after the base, so the case of newly active voters is empty.
  have newVoters : NewlyActiveVotersInHeadWindow (e := e) base (e.world k).time
      (e.world k).time := by
    intro w hw m _ to_ parent _ _ attestation _ _ inWindow far _ _ _
    obtain ⟨_, current', _, finish, _, -, parentFound, -, slotOk', -, -, -, finishOk, -, origin,
      -, -, last⟩ := inWindow
    have same := agreeOn w hw u receiver m k (to_.trans bounded) bounded base parent baseBlock
      parentFound baseFound
    subst parent
    have slotLe := UInt64.le_iff_toNat_le.mp
      (e.currentSlot_le_of_time_le start hw receiver to_ ready slotOk' slotOk)
    obtain ⟨-, finishNat⟩ := subChecked_ok_iff.mp finishOk
    simp only [UInt64.toNat_one] at finishNat
    have lastNat := UInt64.le_iff_toNat_le.mp last
    have epochLe : attestation.data.target.epoch.toNat ≤
        (computeEpochAtSlot preset high).toNat := by
      rw [origin.targetEpoch]
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      exact Nat.div_le_div_right (by omega)
    exact absurd far (by omega)
  have membership := Execution.votersInHeadWindow_of_newlyActive anchored start anchorSlot
    preset.slotsPerEpoch_toNat_pos minLookahead maxLookahead ring newVoters
  have reached := e.forwardReachableWith
    (fun w hw => (start w hw) ▸ Store.ForwardReachableWith.anchor anchored) k u receiver
  have epochOk : ((e.world k).state u).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have horizon : (computeEpochAtSlot preset current).toNat ≤
      (computeEpochAtSlot preset baseBlock.slot).toNat + 2 := by
    simp only [computeEpochAtSlot, UInt64.toNat_div] at near ⊢
    have positive := preset.slotsPerEpoch_toNat_pos
    have step := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
      (show current.toNat ≤ high.toNat + preset.SLOTS_PER_EPOCH.toNat by omega)
    rw [Nat.add_div_right _ positive] at step
    omega
  have descends : ((e.world k).state u).isAncestor { root := head.root } { root := base } =
      .ok true := by
    rwa [← Store.isAncestor_head_pending gloas]
  exact mem_window_of_mem_nodeSupporters membership receiver le_rfl le_rfl reached lower gloas
    headOk baseFound descends slotOk epochOk horizon afterOk highOk membersOk below strict supporter

/-- The conflicting stake below the base, with the boost, is less than the stake of the voters. -/
private theorem stakeAgainstNodeBelow_add_lt {root : Root} {block : BeaconBlock preset fork}
    {state : BeaconState preset fork} {voters : Finset ValidatorIndex}
    {astray : Set ValidatorIndex} {boost : ℕ}
    [DecidablePred fun v : ValidatorIndex => v ∈ J ∧ v.toNat ∈ Store.voters state]
    -- The block is the base or descends from it.
    (above : (Store.nodeTree lower).Ancestor (some base, none) (some root, none))
    -- Each position of the registry fits a validator index.
    (indexable : state.RegistryIndexable)
    -- Honest votes by the slot of the block do not conflict, unless their validator is astray.
    (quiet : ∀ w ∈ J, w.toNat ∈ Store.voters state → w ∉ astray → ∀ message,
      ((e.world k).state u).latestMessages[w]? = some message → message.slot gloas ≤ block.slot →
      ∀ node, ((e.world k).state u).latestNode w = some node →
      (Store.nodeTree lower).Ancestor (some base, none) node →
        (Store.nodeTree lower).Ancestor node (some root, none) ∨
          (Store.nodeTree lower).Ancestor (some root, none) node)
    -- Later honest votes support the block.
    (later : ∀ w ∈ J, w.toNat ∈ Store.voters state → ∀ message,
      ((e.world k).state u).latestMessages[w]? = some message → block.slot < message.slot gloas →
      ∃ node, ((e.world k).state u).latestNode w = some node ∧
        (Store.nodeTree lower).Ancestor (some root, none) node)
    -- The voters outweigh the committees of the slots after the base.
    (lead : HonestVotersLead ((e.world k).state u) state J head.root after high voters astray
      boost) :
    -- The honest voters that count outweigh the conflicts and the boost.
    ((e.world k).state u).stakeAgainstNodeBelow lower state base root + boost <
      stake (balanceAt state)
        ({v ∈ voters | v ∈ J ∧ v.toNat ∈ Store.voters state}.image UInt64.toNat) := by
  classical
  unfold Store.stakeAgainstNodeBelow
  refine lead.stake_lt indexable
    (fun i mem => (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).1)
    (fun members membersOk i mem => ?_) (fun i mem honest => ?_)
  · obtain ⟨conflicts, node, latest, below⟩ := Finset.mem_filter.mp mem
    obtain ⟨counted, m, latest', off, -⟩ := Finset.mem_filter.mp conflicts
    obtain rfl : m = node := Option.some.inj (latest'.symm.trans latest)
    exact mem_committees_of_supporter anchored start anchorSlot gloas minLookahead maxLookahead
      ring agree receiver bounded ready baseFound headOk through slotOk afterOk highOk near lower
      membersOk (nodes := []) (c := m) (fun same => off (same ▸ above)) below
      (Finset.mem_filter.mpr ⟨counted, m, latest, .refl _⟩)
  · obtain ⟨conflicts, node, latest, below⟩ := Finset.mem_filter.mp mem
    obtain ⟨counted, m, latest', off, off'⟩ := Finset.mem_filter.mp conflicts
    obtain rfl : m = node := Option.some.inj (latest'.symm.trans latest)
    by_contra notAstray
    -- A counted vote has a latest message.
    obtain ⟨message, messageFound⟩ : ∃ message,
        ((e.world k).state u).latestMessages[i.toUInt64]? = some message := by
      cases found : ((e.world k).state u).latestMessages[i.toUInt64]? with
      | some message => exact ⟨message, rfl⟩
      | none => simp [Store.latestNode, found] at latest
    -- The position of a counted validator fits its index.
    have back := toNat_toUInt64_of_indexable indexable
      (Finset.mem_range.mp (Finset.mem_filter.mp counted).1)
    by_cases early : message.slot gloas ≤ block.slot
    · exact (quiet _ honest (by rwa [back]) notAstray message messageFound early m latest
        below).elim off off'
    obtain ⟨_, supports, under⟩ := later _ honest (by rwa [back]) message messageFound
      (UInt64.not_le.mp early)
    rw [latest, Option.some.injEq] at supports
    subst supports
    exact off' under

end Members

/-! ## The payload -/

variable
  -- The execution is synchronous with delay `Δ`.
  {Δ : ℕ} (sync : e.Synchronous Δ)
  -- The delay fits between the attestation deadline and the next slot.
  (fits : DelayFits fork config genesisTimeMs Δ)

include anchored start anchorSlot minLookahead maxLookahead ring sync fits

/-- A timely payload survives any next proposer when the committees hold little dishonest stake.

The conclusion is about an honest proposal two slots after the block.

Heads through a base, the block or an ancestor of it, are assumed.

Dishonest members count whatever they vote. -/
theorem ProposalAt.payload_included_of_committees
    -- The proposer is honest, and proposes at slot `next`.
    {v : ValidatorIndex} (honest : v ∈ J) {voted next : Slot} {time n : ℕ}
    {signed : SignedBeaconBlock preset fork} (proposal : ProposalAt e v next time n signed)
    {root : Root} {block : BeaconBlock preset fork}
    -- The slot `voted` lies between the block and the proposal.
    (votedOk : Uint64.addChecked block.slot 1 = .ok voted)
    -- The proposal is in the slot after it.
    (nextOk : Uint64.addChecked voted 1 = .ok next)
    -- No two honest stores hold different blocks at one root through the proposal time.
    (agree : ¬ HonestCollision (e := e) time)
    -- The slot between starts at `first`.
    {first : UInt64} (firstOk : computeTimeAtSlotMs config genesisTimeMs voted = .ok first)
    -- The slot of the block has this attestation deadline.
    {ownDeadline : ℕ}
    (ownDue : IsAttestationDeadline fork config genesisTimeMs block.slot ownDeadline)
    -- Honest votes for the block in its own slot arrive.
    {own : Finset ValidatorIndex}
    (ownVotes : HonestVotesDelivered e root block own ownDeadline first.toNat time)
    {base : Root} {baseBlock : BeaconBlock preset fork}
    -- The slot between is at most one epoch after the base.
    (near : (computeEpochAtSlot preset voted).toNat ≤
      (computeEpochAtSlot preset baseBlock.slot).toNat + 1)
    {astray : Set ValidatorIndex}
    -- In the slot between, the voters carry the block in each up-to-date honest store.
    (carried : ∀ u ∈ J, ∀ k, first.toNat ≤ (e.world k).time → (e.world k).time < time →
      UpToDate config checks sources (e.world k).time ((e.world k).view u) ((e.world k).state u) →
      let s := (e.world k).state u
      HonestVotersCarry config anchorBlock gloas s J base root baseBlock block block.slot own
        astray ∧
      -- The block has a viable node there, with any payload status.
      ∃ ns status justified head, s.getFilteredNodeTree config = .ok ns ∧
        { root, payloadStatus := status } ∈ ns ∧
        -- The store reads its justified state and has a head.
        s.checkpointState s.justifiedCheckpoint = .ok justified ∧ s.getHead config = .ok head)
    -- Assumed: honest heads keep the base from the slot between through the proposal.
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
    -- In the proposer's store, the voters of both slots carry the block.
    (carriedAtProposal : HonestVotersCarry config anchorBlock gloas ((e.world n).state v) J base
      root baseBlock block voted (own ∪ backers) astray)
    -- The full node of the block is viable there.
    (fullIn : ∀ nodes, ((e.world n).state v).getFilteredNodeTree config = .ok nodes →
      { root, payloadStatus := .full } ∈ nodes)
    {adverse : Set ValidatorIndex}
    -- There the backers also carry the full node against the empty node.
    (fullCarried : let s := (e.world n).state v
      ∀ justified head, s.checkpointState s.justifiedCheckpoint = .ok justified →
      s.getHead config = .ok head →
      -- Outside the backers, only adverse honest validators vote for the empty node or below.
      (∀ w ∈ J, w.toNat ∈ Store.voters justified → w ∉ backers → w ∉ adverse →
        ∀ node, s.latestNode w = some node → ∀ lower : s.ParentsBelow,
          ¬ (Store.nodeTree lower).Ancestor (some root, some false) node) ∧
      -- The backers outweigh the committee of the slot between.
      HonestVotersLead s justified J head.root voted voted backers adverse
        (s.boostScoreOfGloas config gloas)) :
    -- Either the proposal builds on the block and on its payload.
    (signed.message.parentRoot = root ∧
      (signed.message.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
        (block.body.signedExecutionPayloadBid gloas).message.blockHash) ∨
      -- Or it builds on a block of the slot between, which builds on the block and on its payload.
      ∃ child, ((e.world n).state v).blocks[signed.message.parentRoot]? = some child ∧
        child.slot = voted ∧ child.parentRoot = root ∧
        (child.body.signedExecutionPayloadBid gloas).message.parentBlockHash =
          (block.body.signedExecutionPayloadBid gloas).message.blockHash := by
  classical
  have slots := Store.slotDuration_pos proposal.currentSlot
  obtain ⟨_, beginOk, timeEq⟩ := proposal.atStart
  obtain ⟨_, due, ownBegin, dueOk, -⟩ := id ownDue
  have inside := fits.due_lt_slot votedOk ownBegin firstOk dueOk
  have before := fits.before_boundary nextOk firstOk beginOk deadline
  have since : first.toNat ≤ d := by
    obtain ⟨_, _, slotOk, -, deadlineEq⟩ := id deadline
    rw [firstOk, Except.ok.injEq] at slotOk
    subst slotOk
    omega
  have votedNat := (addChecked_ok_iff.mp votedOk).2
  have nextNat := (addChecked_ok_iff.mp nextOk).2
  simp only [UInt64.toNat_one] at votedNat nextNat
  have agreeOn := (e.blocksAgree_or_collision time).resolve_right agree
  have forward := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored)
  obtain ⟨target, cast, receivers⟩ := id ownVotes
  -- The base is no later than the block, so the slot after it does not overflow.
  have afterOf : ∀ s : Store preset fork, s.blocks[root]? = some block →
      s.blocks[base]? = some baseBlock → s.isAncestor { root } { root := base } = .ok true →
      Uint64.addChecked baseBlock.slot 1 = .ok (baseBlock.slot + 1) := by
    intro s held baseFound above
    obtain ⟨_, heldFound, le⟩ := Store.slot_le_of_isAncestor baseFound above
    rw [held, Option.some.injEq] at heldFound
    subst heldFound
    have fits : baseBlock.slot.toNat + (1 : UInt64).toNat < 2 ^ 64 := by
      have bound := (addChecked_ok_iff.mp votedOk).1
      rw [UInt64.le_iff_toNat_le] at le
      omega
    exact addChecked_ok_iff.mpr ⟨fits, Uint64.toNat_add_of_lt fits⟩
  -- Before the proposal, an up-to-date honest store is in the slot between.
  have slotOf : ∀ u ∈ J, ∀ k, first.toNat ≤ (e.world k).time → (e.world k).time < time →
      UpToDate config checks sources (e.world k).time ((e.world k).view u)
        ((e.world k).state u) →
      ((e.world k).state u).getCurrentSlot config = .ok voted := by
    intro u hu k lo hi ready
    obtain ⟨j, earlier, atFirst, processed, -, -⟩ := receivers u hu k lo hi.le ready
    have boundary := e.getCurrentSlot_of_slot_start slots
      (e.genesisTimeMs_eq_of_honest start honest proposal.genesis hu j) firstOk atFirst processed
    obtain ⟨current, currentOk⟩ := (forward k u hu).exists_getCurrentSlot slots
    have least := UInt64.le_iff_toNat_le.mp (e.currentSlot_le_of_time_le start hu hu
      (e.monotone_time earlier) ready boundary currentOk)
    have most : ¬ next ≤ current := by
      intro reached
      have clock := mapError_ok_iff.mp currentOk
      rw [e.genesisTimeMs_eq_of_honest start honest proposal.genesis hu k] at clock
      obtain ⟨_, nextBegin, began⟩ := slotStart_le_of_slotAtTime clock reached
      rw [beginOk, Except.ok.injEq] at nextBegin
      subst nextBegin
      have := ready.1
      omega
    rw [UInt64.le_iff_toNat_le] at most
    rw [currentOk, UInt64.toNat_inj.mp (show current.toNat = voted.toNat by omega)]
  -- The votes for the block keep it on honest heads until the proposal.
  have cover : HonestHeadsCover (e := e) root first.toNat time := by
    have positive : time - 1 + 1 = time := by omega
    rw [← positive]
    refine honestHeadsCover_of_votes anchored start anchorSlot sync fits gloas
      (e.not_honestCollision_of_agree (time := time - 1) fun a ha b hb i j hi hj =>
        agreeOn a ha b hb i j (by omega) (by omega))
      honest proposal.genesis votedOk firstOk ownDue
      ⟨target, cast, fun u hu k lo hi => receivers u hu k lo (by omega)⟩ ?_
      (honestHeadsCover_mono baseCovers le_rfl (by omega))
    intro u hu k lo hi ready
    have early : (e.world k).time < time := by omega
    obtain ⟨⟨absent, baseFound, above, reads⟩, ns, status, justified, head, filtered, viable, read,
      headOk⟩ := carried u hu k lo early ready
    obtain ⟨indexable, quiet, lead⟩ := reads justified head read headOk
    obtain ⟨_, earlier, -, -, stored, -⟩ := receivers u hu k lo early.le ready
    have afterOk := afterOf _ (e.blocks_of_le earlier stored) baseFound above
    refine ⟨absent, above, ns, status, justified, filtered, viable, read,
      {w ∈ own | w ∈ J ∧ w.toNat ∈ Store.voters justified},
      fun w hw => .inl (Finset.mem_filter.mp hw).1, fun i mem => ?_, fun lower => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp mem
      exact (Finset.mem_filter.mp hw).2.2
    have slotOk := slotOf u hu k lo early ready
    refine stakeAgainstNodeBelow_add_lt anchored start anchorSlot gloas minLookahead maxLookahead
      ring agree hu early.le ready baseFound headOk
      (baseCovers _ lo (by omega) u hu k head rfl ready headOk) slotOk afterOk
      (subChecked_ok_iff.mpr (by simp only [UInt64.toNat_one]; omega)) (near.trans' ?_) lower
      ((Store.isAncestor_iff_of_gloas (lower := lower) gloas baseFound above).mp rfl) indexable
      (fun w hw counted off message found le node latest =>
        quiet w hw counted off message found le node latest lower)
      (fun w _ _ message found late => ?_) lead
    · simp only [computeEpochAtSlot, UInt64.toNat_div]
      exact Nat.div_le_div_right (by omega)
    -- The store counts no vote from the slot between yet.
    · obtain ⟨attestation, rfl, origin⟩ := (forward k u hu).votesHaveOrigins found
      obtain ⟨_, currentOk, past⟩ := origin.past
      rw [slotOk, Except.ok.injEq] at currentOk
      subst currentOk
      change block.slot < attestation.data.slot at late
      rw [UInt64.lt_iff_toNat_lt] at late past
      omega
  -- The proposer held the block at the start of that slot, and still holds it.
  have ready : UpToDate config checks sources (e.world n).time ((e.world n).view v)
      ((e.world n).state v) := by
    rw [proposal.atTime]
    exact proposal.upToDate
  have low : first.toNat ≤ (e.world n).time := by
    rw [proposal.atTime]
    omega
  have receives := receivers v honest n low proposal.atTime.le ready
  have found : ((e.world n).state v).blocks[root]? = some block := by
    obtain ⟨_, earlier, -, -, stored, -⟩ := receives
    exact e.blocks_of_le earlier stored
  obtain ⟨absent, baseFound, above, reads⟩ := carriedAtProposal
  have afterOk := afterOf _ found baseFound above
  have lower := (forward n v honest).reachable.parentsBelow anchorSlot absent
  -- The proposer has a head, so it read its viable nodes and its justified state.
  obtain ⟨head, _, headOk, -⟩ := proposal.onHead
  obtain ⟨ns, filtered, -⟩ := bind_ok_iff.mp headOk
  have viable := fullIn ns filtered
  obtain ⟨oldest, oldestFound⟩ := Store.filterNodeTree_known filtered
  have older := (Store.filterNodeTree_root_ancestor lower filtered _ viable).height_le
  rw [Store.blockTree_height_of oldestFound, Store.blockTree_height_of found] at older
  obtain ⟨justified, read⟩ := Store.checkpointState_justified_of_getHead filtered headOk viable
    (by simp) fun _ => ⟨next, oldest, proposal.currentSlot, oldestFound, by omega⟩
  obtain ⟨indexable, quiet, lead⟩ := reads justified head read headOk
  obtain ⟨calm, fullLead⟩ := fullCarried justified head read headOk
  have highOk : Uint64.subChecked next 1 = .ok voted :=
    subChecked_ok_iff.mpr (by simp only [UInt64.toNat_one]; omega)
  -- The counted backers, with heads through the block from the cover.
  have cast' : ∀ w ∈ ({w ∈ backers | w ∈ J ∧ w.toNat ∈ Store.voters justified} :
      Finset ValidatorIndex), w ∈ J ∧ ∃ c k a i, VoteAt e w voted c d k a i ∧
      VoteCommittees (config := config) (checks := checks) ((e.world k).state w) a ∧
      ((e.world n).state v).getCheckpointBlock a.data.beaconBlockRoot a.data.target.epoch =
        .ok a.data.target.root ∧
      let s := (e.world k).state w
      s.blocks[anchorBlock.parentRoot]? = none ∧
      (∀ h, s.getHead config = .ok h → s.isAncestor h { root } = .ok true) ∧
      (∀ nodes, s.getFilteredNodeTree config = .ok nodes →
        { root, payloadStatus := .full } ∈ nodes) ∧
      ∃ tv av, (s.payloadTimelinessVote gloas)[root]? = some tv ∧
        ptcThreshold preset < tv.toList.countP (· == some true) ∧
        (s.payloadDataAvailabilityVote gloas)[root]? = some av ∧
        ptcThreshold preset < av.toList.countP (· == some true) := by
    intro w hw
    obtain ⟨voter, c, k, a, i, vote, committees, checkpoint, rest⟩ :=
      votes w (Finset.mem_filter.mp hw).1
    have voterReady : UpToDate config checks sources (e.world k).time ((e.world k).view w)
        ((e.world k).state w) := by
      rw [vote.atTime]
      exact vote.upToDate
    exact ⟨voter, c, k, a, i, vote, committees, checkpoint,
      (carried w voter k (by rw [vote.atTime]; exact since) (by rw [vote.atTime]; omega)
        voterReady).1.1,
      fun h ok => cover d since (by omega) w voter k h vote.atTime voterReady ok, rest⟩
  -- The proposer counts each of them for the full node or a node below.
  have full := fun lower : ((e.world n).state v).ParentsBelow =>
    proposal.latestNode_full_of_next_slot_votes anchored start anchorSlot sync fits honest found
      votedOk nextOk agree deadline cast' lower
  have safe : ∀ earlier, first.toNat ≤ earlier → earlier < (e.world n).time →
      ∀ x ∈ J, ∀ l h, (e.world l).time = earlier →
      UpToDate config checks sources (e.world l).time ((e.world l).view x)
        ((e.world l).state x) →
      ((e.world l).state x).getHead config = .ok h →
      ((e.world l).state x).isAncestor h { root } = .ok true := fun r lo lt =>
    cover r lo (by rwa [proposal.atTime] at lt)
  have aboveTree : ∀ lower : ((e.world n).state v).ParentsBelow,
      (Store.nodeTree lower).Ancestor (some base, none) (some root, none) := fun lower =>
    (Store.isAncestor_iff_of_gloas (lower := lower) gloas baseFound above).mp rfl
  -- So the proposer's head goes through the block.
  have throughBlock : ((e.world n).state v).isAncestor head { root } = .ok true := by
    refine isAncestor_honest_head_of_votes anchored start anchorSlot gloas sync fits agree honest
      proposal.genesis rfl votedOk firstOk ownDue cast honest proposal.atTime.le ready headOk
      safe receives absent
      (baseCovers _ low (by rw [proposal.atTime]; omega) v honest n head rfl ready headOk)
      aboveTree filtered viable read
      (supporters := {w ∈ own ∪ backers | w ∈ J ∧ w.toNat ∈ Store.voters justified})
      (fun w hw => ?_) (fun i mem => ?_) (fun lower => ?_)
    · obtain ⟨either, kept⟩ := Finset.mem_filter.mp hw
      rcases Finset.mem_union.mp either with voter | backer
      · exact .inl voter
      · refine .inr (.inr fun lower => ?_)
        obtain ⟨node, latest, below⟩ := full lower w (Finset.mem_filter.mpr ⟨backer, kept⟩)
        exact ⟨node, latest, (BlockTree.payloadTree_ancestor_none_of (.refl _)).trans below⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp mem
      exact (Finset.mem_filter.mp hw).2.2
    · refine stakeAgainstNodeBelow_add_lt anchored start anchorSlot gloas minLookahead maxLookahead
        ring agree honest proposal.atTime.le ready baseFound headOk
        (baseCovers _ low (by rw [proposal.atTime]; omega) v honest n head rfl ready headOk)
        proposal.currentSlot afterOk highOk near lower (aboveTree lower) indexable
        (fun w hw counted off message messageFound le node latest =>
          quiet w hw counted off message messageFound le node latest lower)
        (fun w hw counted message latest late => ?_) lead
      -- A later honest vote was signed from a head that the cover holds.
      exact latestNode_of_later_slot anchored start anchorSlot gloas hw honest ready
        proposal.atTime.le agree found latest late
        (fun mem => e.equivocatingIndices_honest slots (fun x hx y hy => by
          simp [start x hx, Store.getForkchoiceStore_equivocatingIndices anchored] at hy)
          n honest w mem hw) dueOk inside votedOk firstOk safe counted lower
  refine proposal.payload_included_of_next_slot_votes anchored start anchorSlot sync fits honest
    absent found votedOk nextOk agree deadline cast' (fun state stateOk i mem => ?_) fullIn
    (fun h ok => ?_) (fun state nodes stateOk tree _ lower => ?_)
  · rw [read, Except.ok.injEq] at stateOk
    subst stateOk
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp mem
    exact (Finset.mem_filter.mp hw).2.2
  · rw [headOk, Except.ok.injEq] at ok
    exact ok ▸ throughBlock
  -- Votes for the empty node or below come from the committee of the slot between.
  rw [read, Except.ok.injEq] at stateOk
  subst stateOk
  have pending : (Store.nodeTree lower).Ancestor (some root, none) (some root, some false) :=
    BlockTree.payloadTree_ancestor_none_of (.refl _)
  have outweighed := fullLead.stake_lt indexable
    (opponents := supporters (Store.voters justified) (Store.nodeView lower nodes)
      (some root, some false)) (Finset.filter_subset _ _)
    (fun members membersOk i mem => mem_committees_of_supporter anchored start anchorSlot gloas
      minLookahead maxLookahead ring agree honest proposal.atTime.le ready found headOk
      throughBlock proposal.currentSlot votedOk highOk (by
        simp only [computeEpochAtSlot, UInt64.toNat_div]
        have positive := preset.slotsPerEpoch_toNat_pos
        have step := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
          (show voted.toNat ≤ block.slot.toNat + preset.SLOTS_PER_EPOCH.toNat by omega)
        rwa [Nat.add_div_right _ positive] at step) lower membersOk (by simp) pending mem)
    (fun i mem hi => by_contra fun off => ?_)
  · rw [weight_withBoost]
    unfold weight
    split_ifs <;> omega
  -- A backer's vote is below the full node, so it is not below the empty one.
  obtain ⟨counted, m, latest, below⟩ := Finset.mem_filter.mp mem
  have back := toNat_toUInt64_of_indexable indexable
    (Finset.mem_range.mp (Finset.mem_filter.mp counted).1)
  have backer : i.toUInt64 ∈ backers := by_contra fun other =>
    calm _ hi (by rwa [back]) other off m latest lower below
  obtain ⟨node, latest', above'⟩ := full lower i.toUInt64
    (Finset.mem_filter.mpr ⟨backer, hi, by rwa [back]⟩)
  obtain rfl : m = node := Option.some.inj (latest.symm.trans latest')
  exact BlockTree.IsChild.disjoint (b := (some root, none))
    (BlockTree.payloadTree_isChild_some.mpr rfl) (BlockTree.payloadTree_isChild_some.mpr rfl)
    (by simp) below above'

end Models.Network

end EthLib.Consensus
