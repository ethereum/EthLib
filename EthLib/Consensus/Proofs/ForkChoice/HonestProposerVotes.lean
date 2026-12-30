module

public import EthLib.Consensus.Proofs.ForkChoice.ProposalDelivery
import EthLib.Consensus.Proofs.ForkChoice.SiblingCap

/-!
# Proofs: an honest voter votes for a timely honest block

Before Gloas, under synchrony, a timely honest block reaches an up-to-date honest voter.

Under assumptions on the voter's view, the voter then heads and votes for it.

This holds unless blocks collide on a root or two runs give direct-safety evidence.

The network model is §2 of [arXiv 2405.00549v4](https://arxiv.org/abs/2405.00549v4).
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Before Gloas, under synchrony, an honest voter heads and votes for a timely honest block.

The voter is up to date after the delay and before the deadline, and votes at the deadline.

This holds unless roots collide or direct-safety evidence appears, under assumptions on the view. -/
theorem beaconBlockRoot_eq_of_synchronous_proposal {Δ last : ℕ}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- Messages arrive within `Δ`, and a vote delayed by `Δ` arrives before the next slot.
    (sync : e.Synchronous Δ)
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `last`, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e last)
    -- Honest duties due by `last` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) last) {anchor : Store preset fork}
    -- Every honest store starts at the anchor store, whose block starts an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- Up to `last`, up-to-date honest justified checkpoints after the anchor's have honest signers.
    (signed : JustifiedHonestlySigned (e := e) anchor.justifiedCheckpoint.epoch 0 last)
    -- Up to `last`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- Up to `last`, honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) last)
    -- Up to `last`, the current epoch of each honest store is at most the horizon.
    {horizon : Epoch} (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- The preset meets the conditions of the direct-safety proof.
    (parameters : DirectSafety.Parameters preset)
    -- A run reaches the anchor state from a genesis state `g` built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Up to `last`, every held honest state is before the next fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    -- Up to `last`, runs to held honest states and eligible held states meet the stake floors.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    -- Up to `last`, honest checkpoint states have active stake at most `2 * 10^17` Gwei.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) last)
    -- The proposer score fits 64 bits for active stakes up to `2 * 10^17` Gwei.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- The epoch of the latest 64-bit time plus the history of mixes fits in 64 bits.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- An honest validator `v` proposes a block at the start of its slot.
    {v : ValidatorIndex} (honest : v ∈ J) {slot : Slot} {time n : ℕ}
    {block : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n block)
    -- The block has the root `root`.
    {root : Root} (rooted : SszType.hashTreeRoot block.message = .ok root)
    -- An assumption on roots: the root is not the parent root of the anchor block.
    (notAnchorParent : root ≠ anchorBlock.parentRoot)
    -- An assumption on roots: the root is not the zero root, which stands for no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    -- Attestations are due `due` into a slot, inside the slot.
    (dueOk : getAttestationDueMs config fork = .ok due) (inSlot : due < config.SLOT_DURATION_MS)
    -- An honest voter `u` at event `k₀`, at time `t₀`.
    {u : ValidatorIndex} (receiver : u ∈ J) {k₀ t₀ : ℕ} (atTime : (e.world k₀).time = t₀)
    -- That time is at least `Δ` after the proposal and before the deadline.
    (arrived : time + Δ ≤ t₀) (early : t₀ < time + due.toNat)
    -- Its store there is `got`, and it is up to date.
    {got : Store preset fork} (atArrival : (e.world k₀).state u = got)
    (upToDate : UpToDate config checks sources t₀ ((e.world k₀).view u) got)
    -- An assumption on the execution: the voter's finalized checkpoint is on the parent's chain.
    (finality : ((e.world n).state v).FinalizedOnChain block.message.parentRoot
      got.finalizedCheckpoint slot)
    -- An assumption on the adversary: the voter then holds no other block of the slot.
    (unique : ∀ other held, got.blocks[other]? = some held →
      held.slot = slot → other = root)
    -- An assumption: the anchor block is at or before the dependent slot of the epoch.
    (anchorEarly : ∀ dependentSlot,
      computeShufflingDependentSlot preset (computeEpochAtSlot preset slot) = .ok dependentSlot →
        anchorBlock.slot ≤ dependentSlot)
    -- An assumption on the head, at each event up to `k₀` where the voter lacks the block:
    (onDependent : ∀ m ≤ k₀, ((e.world m).state u).blocks[root]? = none →
      -- It holds the parent there.
      (∃ parent, ((e.world m).state u).blocks[block.message.parentRoot]? = some parent) →
      -- Its current slot is the slot of the block.
      ((e.world m).state u).getCurrentSlot config = .ok slot →
      -- Then it has a head.
      ∃ head, ((e.world m).state u).getHead config = .ok head ∧
        -- The head is the parent, or both descend from one held block `common`.
        (head.root = block.message.parentRoot ∨ ∃ dependentSlot common held,
          -- The epoch of the slot has the dependent slot `dependentSlot`.
          computeShufflingDependentSlot preset (computeEpochAtSlot preset slot) =
            .ok dependentSlot ∧
          -- The voter holds `common`, at or after the dependent slot.
          ((e.world m).state u).blocks[common]? = some held ∧ dependentSlot ≤ held.slot ∧
          -- The head is `common` or descends from it.
          ((e.world m).state u).isAncestor { root := head.root } { root := common } = .ok true ∧
          -- The parent is `common` or descends from it.
          ((e.world m).state u).isAncestor { root := block.message.parentRoot }
            { root := common } = .ok true))
    -- The voter sends its vote `vote` of the slot at event `k`.
    {k tv : ℕ} {index : CommitteeIndex} {vote : Attestation preset fork}
    {indexed : IndexedAttestation preset fork} (voted : VoteAt e u slot index tv k vote indexed)
    -- The store of the voter there is `mine`.
    {mine : Store preset fork} (atVote : (e.world k).state u = mine)
    -- It sends it at the attestation deadline `tv` of the slot, no later than `last`.
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot tv) (inTime : tv ≤ last)
    -- An assumption on the execution: the voter's checkpoints are those of the block's state.
    (view : ∀ state, mine.blockStates[root]? = some state →
      mine.justifiedCheckpoint = state.currentJustifiedCheckpoint ∧
      mine.finalizedCheckpoint = state.finalizedCheckpoint)
    -- An assumption on the execution: the voter has finalized an epoch after the anchor's.
    (newer : getCurrentEpoch anchorState < mine.finalizedCheckpoint.epoch)
    -- An assumption on the voter's view: the votes against the block weigh less than the boost.
    (light : ∀ (state : BeaconState preset fork) score,
      mine.checkpointState mine.justifiedCheckpoint = .ok state →
      mine.getProposerScore config = .ok score →
      ∀ lower, mine.stakeAgainst lower state root < score.toNat) :
    -- The head of the voter is the block, and its vote names the block.
    (mine.getHead config = .ok { root := root, payloadStatus := .pending } ∧
      vote.data.beaconBlockRoot = root) ∨
    -- Or the voter holds another block with the root of this one: a hash collision.
    (∃ other, got.blocks[root]? = some other ∧
      other ≠ block.message ∧ SszType.hashTreeRoot other = .ok root) ∨
    -- Or two honest stores collide on a root by `last`.
    HonestCollision (e := e) last ∨
    -- Or an honest store has two runs from the anchor that give direct-safety evidence.
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  subst atTime atArrival atVote
  have slots : 0 < config.SLOT_DURATION_MS := UInt64.lt_of_le_of_lt UInt64.zero_le inSlot
  have ⟨anchored, anchorEq, anchorBoundary, start⟩ := anchorCtx
  have anchorSlot : anchorBlock.slot ≤ anchorState.slot := UInt64.le_of_eq anchorEq
  obtain ⟨startTime, startOk, timeEq⟩ := proposal.atStart
  have tvEq : tv = time + due.toNat := by
    obtain ⟨s, d, sOk, dOk, eq⟩ := deadline
    cases startOk.symm.trans sOk
    cases dueOk.symm.trans dOk
    omega
  have sentAt := voted.atTime
  have later : k₀ ≤ k := by
    by_contra! wrong
    have : (e.world k).time ≤ (e.world k₀).time := e.monotone_time (Nat.le_of_lt wrong)
    omega
  have lastK : (e.world k).time ≤ last := by omega
  rcases e.proposal_held_of_synchronous before sync slots fits prompt votes anchorCtx signed roots
      absent bounded parameters genesis pre heldEarly enough terminal ceiling scoreFits seeds honest
      proposal rooted notAnchorParent receiver arrived (by omega) upToDate (.inr finality) with
    known | rest
  swap
  · exact .inr rest
  rcases e.honestHeadsExist_and_blocksAdmitted_or_evidence before sync slots fits prompt
      votes anchorCtx signed roots absent bounded parameters genesis pre heldEarly enough terminal
      ceiling scoreFits seeds with ⟨heads, admitted⟩ | rest
  swap
  · exact .inr (.inr rest)
  rcases e.justifiedState_or_evidence_of_prior sync slots fits prompt votes anchorCtx signed roots
      absent bounded parameters genesis pre heldEarly enough terminal with states | rest
  swap
  · exact .inr (.inr rest)
  left
  have ready : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u) := sentAt ▸ voted.upToDate
  obtain ⟨justified, justifiedOk⟩ := states u receiver k lastK
    (fun t lt a ha b hb i j le => admitted a ha b hb i j (by omega)) ready
  obtain ⟨-, target, headState, headBlock, found, headHeld, named, -⟩ :=
    voted.data_head anchored anchorSlot start receiver deadline dueOk inSlot
  have forward := e.forwardReachable
    (fun w hw => (start w hw) ▸ Store.ForwardReachable.anchor anchored)
  have fw := forward k u receiver
  have reach := fw.reachable
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  have positive := parameters.slots
  have stays := getCurrentSlot_of_attestationDeadline voted.genesis voted.upToDate.1 deadline
    dueOk inSlot
  have unknown := absent u receiver k lastK
  have duePositive : 0 < due := UInt64.lt_iff_toNat_lt.mpr (by have := sync.1; simp; omega)
  have epochAt : ∀ {store : Store preset fork}, store.getCurrentSlot config = .ok slot →
      store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset slot) := fun now => by
    simp only [Store.getCurrentStoreEpoch, now, bind, Except.bind, pure, Except.pure]
  have epochOk := epochAt stays
  obtain ⟨lower, boosted, leaf⟩ := boosted_leaf_of_proposal anchored anchorSlot start honest
    receiver proposal rooted nonzero dueOk duePositive inSlot early (known k₀ (Nat.le_refl _))
    (fun m le none parent now =>
      ⟨e.dependentRoots_of_common anchored anchorSlot start receiver (le.trans later) unknown
        (Store.exists_computeShufflingDependentSlot slot) anchorEarly
        (onDependent m le none parent now),
      e.proposerBoostRoot_eq_zero_of_unique le (forward m u receiver) unique none now⟩)
    later stays unknown
  have heldK := known k later
  obtain ⟨own, ownFound, -⟩ := reach.blockStatesFromParents heldK
  obtain ⟨sameJ, sameF⟩ := view own ownFound
  have newerJ : getCurrentEpoch anchorState < ((e.world k).state u).justifiedCheckpoint.epoch :=
    UInt64.lt_of_lt_of_le newer (reach.finalized_le_justified sound)
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  have noZero := anchorState_hash_nonzero (e := e) anchored start roots receiver lastK
  have readJ := (reach.getCheckpointBlock_of_blockState sound anchorSlot positive window ownFound
    (checkpoint := ((e.world k).state u).justifiedCheckpoint) (.inl (by simp [sameJ]))
    newerJ).resolve_right noZero
  have readF := (reach.getCheckpointBlock_of_blockState sound anchorSlot positive window ownFound
    (checkpoint := ((e.world k).state u).finalizedCheckpoint) (.inl (by simp [sameF]))
    newer).resolve_right noZero
  obtain ⟨-, justifiedBlock, -, justifiedHeld, -, descends⟩ :=
    Store.isAncestor_of_getCheckpointBlock readJ.1
  obtain ⟨-, nodes, tree⟩ := e.filteredTree_of_justifiedState anchored start sound slots
    anchorSlot anchorBoundary seeds (by have := parameters.lookahead; omega) receiver k unknown
    justifiedOk
  have path := (Store.isAncestor_iff (lower := lower) justifiedHeld rfl descends).mp rfl
  obtain ⟨tip, tipBlock, tipHeld, tipPath, ⟨verdict, read⟩, member⟩ :=
    Store.exists_leaf_above_mem_filterNodeTree (lower := lower) (fork := fork)
      (fun gloas => absurd gloas (Nat.not_le_of_lt before)) heldK heldK path
      (.refl _) tree
  -- No held block is on the block, so the leaf above it is the block.
  have atTip : tip = root := by
    have down := Store.isAncestor_of_blockTree_ancestor tipHeld heldK tipPath
    obtain ⟨cur, curOk, below, -⟩ := fw.slots_le_current slots anchorSlot
    rw [stays, Except.ok.injEq] at curOk
    subst cur
    have low : tipBlock.slot ≤ block.message.slot := by
      rw [proposal.inSlot]; exact below tip tipBlock tipHeld
    obtain ⟨reached, walk, rootEq⟩ := Store.getAncestor_of_isAncestor heldK down
    have stop : ((e.world k).state u).getAncestor ⟨tip, .pending⟩ block.message.slot =
        .ok ⟨tip, .pending⟩ := Store.getAncestor_of_le tipHeld low
    cases stop.symm.trans walk
    exact rootEq
  subst atTip
  have source : ((e.world k).state u).getVotingSource config tip =
      .ok own.currentJustifiedCheckpoint := by
    have notOld : ¬ computeEpochAtSlot preset block.message.slot <
          computeEpochAtSlot preset slot := by
      rw [proposal.inSlot]
      exact UInt64.lt_irrefl _
    unfold Store.getVotingSource
    simp only [Store.block_ok_iff.mpr heldK, epochOk, bind, Except.bind, notOld, ↓reduceIte,
      ownFound, pure, Except.pure]
  have viable := member (by
    rw [read, Store.isViableLeaf_eq_true read epochOk source (.inr (.inl (by rw [sameJ])))
      (.inr readF.1)])
  obtain ⟨score, scoreOk⟩ := computeProposerScore_exists scoreFits positive
    (BeaconState.registryWithinLimit_of_lt before justified)
    (ceiling u receiver k _ justified lastK justifiedOk)
  have proposerScore : ((e.world k).state u).getProposerScore config = .ok score := by
    simp [Store.getProposerScore, justifiedOk, scoreOk, bind, Except.bind]
  have headEq := Store.getHead_eq_of_boost (lower := lower) before justifiedOk tree viable boosted
    nonzero proposerScore (light justified score justifiedOk proposerScore lower) leaf found
  exact ⟨headEq ▸ found, by rw [named, headEq]⟩


end EthLib.Consensus.Models.Network
