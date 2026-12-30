module

public import EthLib.Consensus.Proofs.ForkChoice.ProposalDelivery
import EthLib.Consensus.Proofs.ForkChoice.SiblingCap

/-!
# Proofs: an honest proposer gets the honest votes of its slot

Before Gloas, an on-time honest block becomes the head of each up-to-date honest voter.

At the attestation deadline, that voter names the honest block in its vote.

This holds unless blocks collide on a root or two runs give direct-safety evidence.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.Execution

open EthLib EthLib.Consensus EthLib.Consensus.Models.Network Base Uint64
  Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}

section Proposal

variable {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Every honest attester of a slot votes for the block of its honest proposer.

At the attestation deadline, the honest voter has the block as its head and votes for it. -/
theorem honest_proposer_gets_votes {Δ last : ℕ}
    -- The fork is before Gloas, and it is the scheduled fork at each honest epoch up to `last`.
    (before : fork < .glamsterdam)
    -- Premise.
    (current : ∀ w ∈ J, ∀ k epoch, (e.world k).time ≤ last →
      ((e.world k).state w).getCurrentStoreEpoch config = .ok epoch →
        config.consensusForkAtEpoch epoch = fork)
    -- Messages arrive within `Δ`, a slot lasts a positive time, and votes arrive in their slot.
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Up to `last`, honest stores are up to date at each slot start and just before it.
    (prompt : Prompt e last)
    -- Honest duties due by `last` produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) last) {anchor : Store preset}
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
    -- The proposer score of such a stake and the epochs of 64-bit times fit in 64 bits.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- Premise.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- An honest validator proposes a block at the start of its slot, not the parent of the anchor.
    {v : ValidatorIndex} (honest : v ∈ J) {slot : Slot} {time n : ℕ}
    {block : SignedBeaconBlock preset fork} (proposal : ProposalAt e v slot time n block)
    -- Premise.
    {root : Root} (rooted : SszType.hashTreeRoot block.message = .ok root)
    -- Premise.
    (notAnchorParent : root ≠ anchorBlock.parentRoot)
    -- The root is not the zero root, which stands for no boost.
    (nonzero : root ≠ Vector.replicate 32 0) {due : UInt64}
    -- Attestations are due `due` into a slot, inside the slot.
    (dueOk : getAttestationDueMs config fork = .ok due) (inSlot : due < config.SLOT_DURATION_MS)
    -- An honest voter of the slot is up to date after the delay and before that deadline.
    {u : ValidatorIndex} (receiver : u ∈ J) {k₀ t₀ : ℕ} (atTime : (e.world k₀).time = t₀)
    -- Premise.
    (arrived : time + Δ ≤ t₀) (early : t₀ < time + due.toNat)
    -- Premise.
    {got : Store preset} (atArrival : (e.world k₀).state u = got)
    (upToDate : UpToDate config checks sources t₀ ((e.world k₀).view u) got)
    -- There its finalized checkpoint is on the chain that the block extends.
    (finality : ((e.world n).state v).FinalizedOnChain fork block.message.parentRoot
      got.finalizedCheckpoint slot)
    -- An assumption on the adversary: the voter then holds no other block of the slot.
    (unique : ∀ other held, got.blocks[other]? = some held →
      held.slot = slot → other = root)
    -- While it has the parent and not the block, its head and the parent have one dependent root.
    (headed : ∀ m ≤ k₀, ∀ seen, (e.world m).state u = seen → seen.blocks[root]? = none →
      (∃ parent, seen.blocks[block.message.parentRoot]? = some parent) →
      seen.getCurrentSlot config = .ok slot →
      ∃ head dependent, seen.getHead config fork = .ok head ∧
        ∀ tip ∈ [head.root, block.message.parentRoot],
          seen.getShufflingDependentRoot fork tip (computeEpochAtSlot preset slot) =
            .ok dependent)
    -- At the deadline of the slot the voter sends its vote.
    {k tv : ℕ} {index : CommitteeIndex} {vote : Attestation preset fork}
    {indexed : IndexedAttestation preset fork} (voted : VoteAt e u slot index tv k vote indexed)
    -- Premise.
    (deadline : IsAttestationDeadline fork config genesisTimeMs slot tv) (inTime : tv ≤ last)
    -- Its justified and finalized checkpoints match the block state after the anchor.
    {mine : Store preset} (atVote : (e.world k).state u = mine)
    -- Premise.
    (view : ∀ state, mine.blockStates[root]? = some ⟨fork, state⟩ →
      mine.justifiedCheckpoint = state.currentJustifiedCheckpoint ∧
      mine.finalizedCheckpoint = state.finalizedCheckpoint)
    -- Premise.
    (newer : getCurrentEpoch anchorState < mine.finalizedCheckpoint.epoch)
    -- The votes against the block weigh less than the proposer boost.
    (light : ∀ (state : BeaconState preset fork) score,
      mine.checkpointState mine.justifiedCheckpoint = .ok ⟨fork, state⟩ →
      mine.getProposerScore config = .ok score →
      ∀ lower, mine.stakeAgainst lower state root < score.toNat) :
    -- The head of the voter is the block, and its vote names the block.
    (mine.getHead config fork = .ok { root := root, payloadStatus := .pending } ∧
      vote.data.beaconBlockRoot = root) ∨
    -- Or the voter holds another block with the root of this one.
    (∃ other, got.blocks[root]? = some ⟨fork, other⟩ ∧
      other ≠ block.message ∧ SszType.hashTreeRoot other = .ok root) ∨
    -- Or two honest stores collide on a root by `last`.
    HonestCollision (e := e) last ∨
    -- Or an honest store has two runs from the anchor that give direct-safety evidence.
    HistoricalDirectSafetyEvidence (e := e) pre last := by
  subst atTime atArrival atVote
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
  have lastK₀ : (e.world k₀).time ≤ last := by omega
  rcases held_everywhere (e := e) before current sync slots fits prompt votes anchorCtx signed
      roots absent bounded parameters genesis pre heldEarly enough terminal ceiling scoreFits seeds
      honest proposal rooted notAnchorParent receiver arrived (by omega) upToDate
      (.inr finality) with known | rest
  swap
  · exact .inr rest
  rcases heads_admitted (e := e) before current sync slots fits prompt votes anchorCtx signed
      roots absent bounded parameters genesis pre heldEarly enough terminal ceiling scoreFits
      seeds with ⟨heads, admitted⟩ | rest
  swap
  · exact .inr (.inr rest)
  rcases justifiedState_or_evidence (e := e) (keys := pre.not_legacyKeyCollision_of_lt_pq
      (Nat.lt_trans before (by decide))) sync slots fits prompt votes anchorCtx
      signed roots absent bounded parameters genesis pre heldEarly
      enough terminal with states | rest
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
  have epochAt : ∀ {store : Store preset}, store.getCurrentSlot config = .ok slot →
      store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset slot) := fun now => by
    simp only [Store.getCurrentStoreEpoch, now, bind, Except.bind, pure, Except.pure]
  have epochOk := epochAt stays
  obtain ⟨lower, boosted, leaf⟩ := boosted_leaf_of_proposal anchored anchorSlot start honest
    receiver proposal rooted nonzero dueOk duePositive inSlot early (known k₀ (Nat.le_refl _))
    (fun m le none parent now => ⟨by
      have cur := current u receiver m _ ((e.monotone_time le).trans lastK₀)
        (epochAt now)
      rw [cur]
      obtain ⟨head, dependent, headOk, reads⟩ := headed m le _ rfl none parent now
      exact ⟨head, dependent, headOk, reads _ (by simp), reads _ (by simp)⟩,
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
  obtain ⟨-, nodes, tree⟩ := filteredTree_of_justifiedState (e := e) anchored start sound slots
    anchorSlot anchorBoundary seeds (by have := parameters.lookahead; omega) receiver k unknown
    justifiedOk
  have path := (Store.isAncestor_iff (lower := lower) justifiedHeld rfl descends).mp rfl
  obtain ⟨tip, tipBlock, tipHeld, tipPath, ⟨verdict, read⟩, member⟩ :=
    Store.exists_leaf_above_mem_filterNodeTree (lower := lower) (fork := fork)
      (fun gloas => absurd gloas (Nat.not_le_of_lt before)) heldK heldK path
      (.refl _) tree
  -- No held block is on the block, so the leaf above it is the block.
  have atTip : tip = root := by
    have down := Store.isAncestor_of_blockTree_ancestor (fork := fork) tipHeld heldK tipPath
    obtain ⟨cur, curOk, below, -⟩ := fw.slots_le_current slots anchorSlot
    rw [stays, Except.ok.injEq] at curOk
    subst cur
    have low : tipBlock.slot ≤ block.message.slot := by
      rw [proposal.inSlot]; exact below tip tipBlock tipHeld
    obtain ⟨reached, walk, rootEq⟩ := Store.getAncestor_of_isAncestor heldK down
    have stop : ((e.world k).state u).getAncestor fork ⟨tip, .pending⟩ block.message.slot =
        .ok ⟨tip, .pending⟩ := Store.getAncestor_of_le tipHeld low
    cases stop.symm.trans walk
    exact rootEq
  subst atTip
  have source : ((e.world k).state u).getVotingSource config tip =
      .ok own.currentJustifiedCheckpoint := by
    have notOld : ¬ computeEpochAtSlot preset
        (ForkedBeaconBlock.slot (preset := preset) ⟨fork, block.message⟩) <
          computeEpochAtSlot preset slot := by
      change ¬ computeEpochAtSlot preset block.message.slot < _
      rw [proposal.inSlot]
      exact UInt64.lt_irrefl _
    unfold Store.getVotingSource
    simp only [Store.block_ok_iff.mpr heldK, epochOk, bind, Except.bind, notOld, ↓reduceIte,
      Store.forkedBlockState_ok_iff.mpr ownFound, pure, Except.pure]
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

end Proposal

end EthLib.Consensus.Models.Network.Execution
