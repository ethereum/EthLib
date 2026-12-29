module

public import EthLib.Consensus.Proofs.OnChainAggregateStore
public import EthLib.Consensus.Proofs.ForkChoice.StoreAgreement
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.Gossip.Attestation
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Networking.Proofs.Gossip.Validation

/-!
# Proofs: the attestation step and on-chain aggregates of votes accepted at other stores

The gossip stores and the proposer's store are built by the handlers from one anchor.

The step accepts the joined aggregate.

Otherwise a gossip store and the proposer's store hold different blocks at one root.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-! ## What gossip read at its own store -/

/-- An aggregate that gossip accepts passed the checks of its vote. -/
private theorem voteOutcome_of_validateAggregateInCommittee {checks : SignatureChecks}
    {seen : Seen} {gossip : Store preset fork} {statuses : PayloadStatuses}
    {signed : SignedAggregateAndProof preset fork} {index : CommitteeIndex} {time : UInt64}
    -- Gossip accepts the aggregate in the committee `index`.
    (accepted : validateAggregateInCommittee config checks seen gossip statuses signed index
      time = .ok .accept) :
    voteOutcome gossip statuses signed.message.aggregate.data = .ok .accept := by
  rw [validateAggregateInCommittee_eq_accessors] at accepted
  -- Each read gives a value and each check accepts, down to the last one.
  simp only [bind_ok_iff, andThenM_eq_ok_accept] at accepted
  repeat obtain ⟨_, accepted⟩ := accepted
  exact accepted

/-! ## The block and the slot that the step reads -/

/-- Up to the step of a vote, a block keeps the slot and the block roots of the state. -/
private theorem inclusion_keeps_roots {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork}
    {advanced input proposersDone first block : BeaconState preset fork}
    {inclusion : BeaconBlock preset fork} {parentSlot : Slot}
    {earlier : List (Attestation preset fork)}
    -- The block starts its operations at `input`, from `advanced`.
    (started : OperationsInput config checks engine advanced inclusion input)
    -- Its proposer slashings take `input` to `proposersDone`.
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- Its attester slashings then give `first`.
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    -- Earlier attestations then take `first` to `block`.
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first =
      .ok block) :
    -- The slot and the block roots are those of `advanced`.
    block.slot = advanced.slot ∧ block.blockRoots = advanced.blockRoots := by
  have one := frame_operationsInput started
  have two := foldlM_ok_rel
    (fun s t : BeaconState preset fork => t.slot = s.slot ∧ t.blockRoots = s.blockRoots)
    (fun _ => ⟨rfl, rfl⟩) (fun a b => ⟨b.1.trans a.1, b.2.trans a.2⟩)
    (fun _ _ _ ok =>
      let frame := frame_processProposerSlashing ok
      ⟨frame.slot, frame.blockRoots⟩) proposers
  have three := foldlM_ok_rel
    (fun s t : BeaconState preset fork => t.slot = s.slot ∧ t.blockRoots = s.blockRoots)
    (fun _ => ⟨rfl, rfl⟩) (fun a b => ⟨b.1.trans a.1, b.2.trans a.2⟩)
    (fun _ _ _ ok =>
      let frame := frame_processAttesterSlashing ok
      ⟨frame.slot, frame.blockRoots⟩) slashings
  have four := foldlM_ok_rel
    (fun s t : BeaconState preset fork => t.slot = s.slot ∧ t.blockRoots = s.blockRoots)
    (fun _ => ⟨rfl, rfl⟩) (fun a b => ⟨b.1.trans a.1, b.2.trans a.2⟩)
    (fun _ _ _ ok =>
      ⟨(frame_processAttestation ok).slot, (voteFrame_processAttestation ok).blockRoots⟩)
    attested
  exact ⟨four.1.trans (three.1.trans (two.1.trans one.slot)),
    four.2.trans (three.2.trans (two.2.trans one.blockRoots))⟩

/-- A vote that the including block reads as same-slot is for a block at that slot. -/
private theorem slot_eq_of_sameSlot {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork}
    {parent advanced input proposersDone first block : BeaconState preset fork}
    {inclusion voted : BeaconBlock preset fork} {parentSlot : Slot}
    {earlier : List (Attestation preset fork)} {data : AttestationData}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The anchor state keeps the transition invariant.
    (anchor : Invariant anchorState)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state does not hash to the zero root.
    (anchorRoot : Serialization.Ssz.SszType.hashTreeRoot anchorState ≠
      .ok (Vector.replicate 32 0))
    -- The vote is after the slot of the anchor state.
    (afterAnchor : anchorState.slot < data.slot)
    -- The handlers build the store from that anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- It holds the voted block `voted`.
    (votedFound : store.blocks[data.beaconBlockRoot]? = some voted)
    -- It holds the state of the parent of the including block.
    (parentHeld : store.blockStates[inclusion.parentRoot]? = some parent)
    -- The slots up to the including block take that state to `advanced`.
    (slotsOk : processSlots config checks parent inclusion.slot = .ok advanced)
    -- The including block starts its operations at `input`.
    (started : OperationsInput config checks engine advanced inclusion input)
    -- Its proposer slashings take `input` to `proposersDone`.
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- Its attester slashings then give `first`.
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    -- Earlier attestations then take `first` to `block`.
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first = .ok block)
    -- The buffer of block roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of `block` plus the length of that buffer fits.
    (slotRoom : block.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- `block` is after the slot of the vote.
    (past : data.slot.toNat < block.slot.toNat)
    -- `block` reads the vote as same-slot.
    (same : isAttestationSameSlot block data = .ok true) :
    -- The voted block is at the slot of the vote.
    voted.slot = data.slot := by
  obtain ⟨blockSlot, blockRoots⟩ := inclusion_keeps_roots started proposers slashings attested
  obtain ⟨below, advancedSlot⟩ := processSlots_slot slotsOk
  have afterNat := UInt64.lt_iff_toNat_lt.mp afterAnchor
  have nonzero : data.slot ≠ 0 := fun zero => by simp [zero] at afterNat
  have one : (1 : UInt64) ≤ data.slot := UInt64.le_iff_toNat_le.mpr (by simp; omega)
  have previous := UInt64.toNat_sub_of_le data.slot 1 one
  rw [UInt64.toNat_one] at previous
  -- The two roots that the check reads at the state after the slots.
  rw [isAttestationSameSlot_congr blockSlot blockRoots] at same
  have reads := same
  simp only [isAttestationSameSlot, nonzero, ↓reduceIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at reads
  obtain ⟨here, hereRead, prev, prevRead, isHere, notPrev⟩ := reads
  obtain ⟨-, advances⟩ := processSlots_ok_iff.mp slotsOk
  by_cases older : data.slot < parent.slot
  · -- The parent state records both roots, so its own check reads the same answer.
    have prevOlder : data.slot - 1 < parent.slot := by
      have := UInt64.lt_iff_toNat_lt.mp older
      exact UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hereParent := getBlockRootAtSlot_of_advanceSlots advances hereRead older
    have prevParent := getBlockRootAtSlot_of_advanceSlots advances prevRead prevOlder
    have parentSame : isAttestationSameSlot parent data = .ok true := by
      simp only [isAttestationSameSlot, nonzero, ↓reduceIte, hereParent, prevParent, bind,
        Except.bind, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      exact ⟨isHere, notPrev⟩
    have roots :=
      (reachable.chainRoots anchor anchorSlot window parentHeld).resolve_right anchorRoot
    have canonical : store.ancestorRoots inclusion.parentRoot data.slot data.beaconBlockRoot :=
      isHere ▸ roots.window _ _ (UInt64.le_of_lt afterAnchor) hereParent
    have inWindow := (getBlockRootAtSlot_ok_iff.mp prevParent).2.2.1
    have read := reachable.isAttestationSameSlot_eq anchor anchorSlot window anchorRoot parentHeld
      votedFound canonical afterAnchor (UInt64.lt_iff_toNat_lt.mp older)
      (by omega) (by omega)
    rw [parentSame, Except.ok.injEq] at read
    exact beq_iff_eq.mp read.symm
  -- Otherwise every root from the parent's slot on is the root of the parent block.
  obtain ⟨parentBlock, parentKnown⟩ := reachable.known_of_blockState parentHeld
  have header : Serialization.Ssz.SszType.hashTreeRoot advanced.latestBlockHeader =
      .ok inclusion.parentRoot := by
    obtain ⟨parented, _, _, _, parentOk, headedOk, -⟩ := started
    rw [dite_eq_left gloas] at parentOk
    have kept := payloadInputs_processParentExecutionPayload parentOk
    rw [← kept.latestBlockHeader]
    exact (processBlockHeader_checks headedOk).2.2.2.1
  have fromParent : ∀ query root, getBlockRootAtSlot advanced query = .ok root →
      parent.slot ≤ query → root = inclusion.parentRoot := by
    intro query root read later
    rcases getBlockRootAtSlot_advanceSlots _ advances read with
      ⟨old, -⟩ | ⟨-, rooted | ⟨zero, rooted⟩⟩
    · exact absurd later (UInt64.not_le.mpr old)
    · exact Except.ok.inj (rooted.symm.trans header)
    · -- A parent state with the zero root keeps the header of its block.
      obtain ⟨kept, keptFound, isAnchor, -⟩ := reachable.blockStatesFromParents parentKnown
      rw [parentHeld, Option.some.injEq] at keptFound
      subst keptFound
      have other : parentBlock ≠ anchorBlock := fun equal =>
        anchorRoot (isAnchor equal ▸ zero)
      exact Except.ok.inj
        (rooted.symm.trans (reachable.header_of_zero parentKnown parentHeld other zero))
  have atParent : parent.slot ≤ data.slot := UInt64.not_lt.mp older
  have hereParent := fromParent _ _ hereRead atParent
  have atSlot : parent.slot = data.slot := by
    by_cases equal : parent.slot = data.slot
    · exact equal
    have strict : parent.slot.toNat < data.slot.toNat :=
      Nat.lt_of_le_of_ne (UInt64.le_iff_toNat_le.mp atParent)
        fun same => equal (UInt64.toNat_inj.mp same)
    have prevParent := fromParent _ _ prevRead (UInt64.le_iff_toNat_le.mpr (by omega))
    exact absurd (isHere.trans (hereParent.trans prevParent.symm)) notPrev
  rw [isHere, hereParent, parentKnown, Option.some.injEq] at votedFound
  subst votedFound
  obtain ⟨kept, keptFound, isAnchor, -⟩ := reachable.blockStatesFromParents parentKnown
  rw [parentHeld, Option.some.injEq] at keptFound
  subst keptFound
  have other : parentBlock ≠ anchorBlock := fun equal => by
    rw [isAnchor equal] at atSlot
    rw [atSlot] at afterNat
    exact Nat.lt_irrefl _ afterNat
  exact (reachable.blockState_header parentKnown parentHeld other).1.symm.trans atSlot

/-! ## The attestation step -/

/-- **The step accepts an aggregate of votes accepted at other stores, or two stores collide.**

It accepts the joined aggregate.

Otherwise a gossip store and the proposer's store hold different blocks at one root.

Each signed aggregate names the store at which gossip accepted it. -/
theorem Store.ForwardReachableWith.processAttestation_onChainAggregate_of_gossip
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {gossipStore : SignedAggregateAndProof preset fork → Store preset fork}
    {data : AttestationData} {attestation : Attestation preset fork}
    {engine : ExecutionEngine preset fork} {budget scoreBound : Nat}
    {parent advanced input proposersDone first block : BeaconState preset fork}
    {inclusion : BeaconBlock preset fork} {parentSlot : Slot}
    {earlier : List (Attestation preset fork)}
    -- The signed aggregates share one data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Each gossip store is built from the anchor with the BLS checks, and gossip accepts there.
    (accepted : ∀ signed ∈ signedAggregates,
      Store.ForwardReachableWith config .bls anchorState anchorBlock (gossipStore signed) ∧
      ∃ (seen : Seen) (statuses : PayloadStatuses) (currentTimeMs : UInt64),
        validateAggregateAndProof config .bls seen (gossipStore signed) statuses signed
          currentTimeMs = .ok .accept)
    -- The preset allows fewer than `2^24` committees in an epoch, as mainnet and minimal do.
    (small : (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 24)
    -- The preset shuffles with at least one round, as mainnet and minimal do.
    (shuffles : preset.SHUFFLE_ROUND_COUNT ≠ 0)
    -- Their committees differ.
    (distinct : ((signedAggregates.map (·.message.aggregate)).flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- They join into the on-chain aggregate `attestation`.
    (joined : computeOnChainAggregate electra (signedAggregates.map (·.message.aggregate)) =
      .ok (some attestation))
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- From Gloas, for a vote with a nonzero index: the anchor state keeps the transition invariant,
    (anchor : .glamsterdam ≤ fork → data.index ≠ 0 → Invariant anchorState)
    -- it does not hash to the zero root,
    (anchorRoot : .glamsterdam ≤ fork → data.index ≠ 0 →
      Serialization.Ssz.SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- and the vote is after its slot.
    (afterAnchor : .glamsterdam ≤ fork → data.index ≠ 0 → anchorState.slot < data.slot)
    -- The handlers build the store of the proposer from that anchor.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- That store holds the block voted for.
    (votedHeld : data.beaconBlockRoot ∈ store.blocks)
    -- On the chain of the parent of the including block, the target root is that of the vote.
    (parentTarget : store.getCheckpointBlock inclusion.parentRoot data.target.epoch =
      .ok data.target.root)
    -- The store holds the state of that parent.
    (parentHeld : store.blockStates[inclusion.parentRoot]? = some parent)
    -- The slots up to the including block take the parent state to `advanced`.
    (slotsOk : processSlots config .bls parent inclusion.slot = .ok advanced)
    -- The including block starts its operations at `input`, from `advanced`.
    (started : OperationsInput config .bls engine advanced inclusion input)
    -- Its proposer slashings take `input` to `proposersDone`.
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config .bls) input = .ok proposersDone)
    -- Its attester slashings then give `first`.
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config .bls) proposersDone = .ok first)
    -- The attestations of `earlier` then take `first` to `block`.
    (attested : earlier.foldlM (processAttestation config .bls · parentSlot ·) first = .ok block)
    -- The preset fixes activity at least as far ahead as the seed, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The vote state is before the seed's mix of the target epoch is written again.
    (voteInRing : ∀ state,
      store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch = .ok state →
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
        data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- So is `block`.
    (blockInRing : (getCurrentEpoch block).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas it covers two epochs.
    (window : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of `block` plus the length of that buffer fits.
    (slotRoom : block.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is positive.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Its product with the reward factor fits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- `block` is within the budget and the score bound.
    (holds : WithinBudget budget scoreBound block)
    -- Its lists of participation flags have one entry per validator.
    (participation : ParticipationMatches block)
    -- The budget leaves room for the rewards of each validator.
    (room : budget + block.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The target is the current or the previous epoch of `block`.
    (recent : data.target.epoch = getPreviousEpoch block ∨
      data.target.epoch = getCurrentEpoch block)
    -- The inclusion delay has passed,
    (early : data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ block.slot.toNat)
    -- and `block` is after the slot of the vote.
    (past : data.slot.toNat < block.slot.toNat)
    -- The source is the justified checkpoint of the target epoch in `block`.
    (source : data.source =
      if data.target.epoch = getCurrentEpoch block then block.currentJustifiedCheckpoint
      else block.previousJustifiedCheckpoint)
    -- From Gloas each pending payment has room for the validators that may weigh it.
    (paid : PaymentRoom block)
    -- The proposer of the slot of `block` is a validator of its registry.
    (proposer : ∃ index, getBeaconProposerIndex block = .ok index ∧
      index.toNat < block.validators.data.size) :
    -- The step accepts the aggregate, and sets the target flags when `block` has the target root.
    (∃ after, processAttestation config .bls block parentSlot attestation = .ok after ∧
      ∀ attesters, getAttestingIndices block attestation = .ok attesters →
        getBlockRoot block data.target.epoch = .ok data.target.root →
        ∀ attester ∈ attesters, TargetFlagAt (recentParticipation after
          (Nat.le_trans (by decide) electra) (data.target.epoch == getCurrentEpoch block))
          attester.toNat) ∨
    -- Or one of those gossip stores and the proposer's store hold different blocks at one root.
    ∃ signed ∈ signedAggregates, ∃ root collision,
      Store.findBlockCollision (gossipStore signed) store [root] = some collision := by
  -- Either a gossip store holds a second block at some root, or none does.
  by_cases collides : ∃ signed ∈ signedAggregates, ∃ root collision,
      Store.findBlockCollision (gossipStore signed) store [root] = some collision
  · exact .inr collides
  refine .inl ?_
  have reachable := reached.reachable
  -- So each gossip store agrees with the store of the proposer at every root that both hold.
  have agrees : ∀ signed ∈ signedAggregates,
      (∀ (root : Root) (left right : BeaconState preset fork),
        (gossipStore signed).blockStates[root]? = some left →
        store.blockStates[root]? = some right → left = right) ∧
      ∀ (root : Root) (left right : BeaconBlock preset fork),
        (gossipStore signed).blocks[root]? = some left →
        store.blocks[root]? = some right → left = right := by
    intro signed member
    have none : ∀ root collision,
        Store.findBlockCollision (gossipStore signed) store [root] ≠ some collision :=
      fun root collision found => collides ⟨signed, member, root, collision, found⟩
    refine ⟨fun root left right leftFound rightFound => ?_, fun root left right one two => ?_⟩
    · exact ((accepted signed member).1.blockStates_eq_or_collision reached leftFound
        rightFound).resolve_right fun ⟨visited, collision, found⟩ => none visited collision found
    · exact Classical.byContradiction fun different =>
        none root (root, left, right) (by simp [Store.findBlockCollision, one, two, different])
  -- There is an accepted aggregate, and gossip checked that its target is the epoch of its slot.
  obtain ⟨one, member⟩ : ∃ signed, signed ∈ signedAggregates := by
    cases list : signedAggregates with
    | nil => simp [list, computeOnChainAggregate] at joined
    | cons head _ => exact ⟨head, List.mem_cons_self⟩
  have accepts : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (gossip : Store preset fork)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen gossip statuses signed currentTimeMs =
        .ok .accept := fun signed member => by
    obtain ⟨-, seen, statuses, time, acceptedOne⟩ := accepted signed member
    exact ⟨seen, _, statuses, time, acceptedOne⟩
  have slotEpoch := slotEpoch_of_gossip sameData accepts (List.ne_nil_of_mem member)
  -- The vote state of each gossip store is the one that the store of the proposer reads.
  obtain ⟨voted, votedFound⟩ : ∃ voted, store.blocks[data.beaconBlockRoot]? = some voted :=
    ⟨_, Std.TreeMap.getElem?_eq_some_getElem votedHeld⟩
  obtain ⟨votedState, votedStateFound, -⟩ := reachable.blockStatesFromParents votedFound
  have reads : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (statuses : PayloadStatuses)
      (currentTimeMs : UInt64) (state : BeaconState preset fork),
      validateAggregateAndProof config .bls seen (gossipStore signed) statuses signed
        currentTimeMs = .ok .accept ∧
      voteOutcome (gossipStore signed) statuses data = .ok .accept ∧
      (gossipStore signed).blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch =
        .ok state ∧
      store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch = .ok state := by
    intro signed member
    obtain ⟨-, seen, statuses, time, acceptedOne⟩ := accepted signed member
    obtain ⟨-, index, -, inCommittee⟩ :=
      (validateAggregateAndProof_eq_accept_iff_of_electra electra).mp acceptedOne
    obtain ⟨state, stateOk, -⟩ := AggregateChecksPass.of_accept inCommittee
    have outcome := voteOutcome_of_validateAggregateInCommittee inCommittee
    rw [sameData signed member] at stateOk outcome
    obtain ⟨base, start, baseHeld, startOk, advancedOk⟩ :=
      Store.blockStateAtEpoch_eq_ok_iff.mp stateOk
    have bases := (agrees signed member).1 _ _ _ baseHeld votedStateFound
    exact ⟨seen, statuses, time, state, acceptedOne, outcome, stateOk,
      Store.blockStateAtEpoch_eq_ok_iff.mpr
        ⟨votedState, start, votedStateFound, startOk, bases ▸ advancedOk⟩⟩
  obtain ⟨seen, statuses, time, state, -, outcome, gossipRead, voteState⟩ := reads one member
  have atState : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (gossip : Store preset fork)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen gossip statuses signed currentTimeMs =
        .ok .accept ∧
      gossip.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch = .ok state := by
    intro signed member
    obtain ⟨seen, statuses, time, otherState, acceptedOne, -, otherRead, proposed⟩ :=
      reads signed member
    rw [voteState, Except.ok.injEq] at proposed
    exact ⟨seen, _, statuses, time, acceptedOne, proposed ▸ otherRead⟩
  -- The block keeps the slot of the including block.
  obtain ⟨-, advancedSlot⟩ := processSlots_slot slotsOk
  have blockSlot : block.slot = inclusion.slot :=
    (inclusion_keeps_roots started proposers slashings attested).1.trans advancedSlot
  -- Gossip checked, at its own store, the target of the voted block.
  unfold voteOutcome at outcome
  obtain ⟨ancestry, ancestryOk, outcome⟩ := bind_ok_iff.mp outcome
  obtain ⟨rfl, payloadOk⟩ := andThenM_eq_ok_accept.mp outcome
  unfold voteAncestryOutcome at ancestryOk
  obtain ⟨targetRoot, gossipTarget, ancestryOk⟩ := bind_ok_iff.mp ancestryOk
  obtain ⟨sameTarget, -⟩ := andThenM_eq_ok_accept.mp ancestryOk
  rw [rejectUnless_eq_accept, beq_iff_eq] at sameTarget
  subst sameTarget
  have built := (accepted one member).1
  -- From Gloas a same-slot vote has index 0, since gossip saw the same voted block.
  have payloadIndex : .glamsterdam ≤ fork →
      isAttestationSameSlot block data = .ok true → data.index = 0 := by
    intro gloas same
    by_cases zero : data.index = 0
    · exact zero
    have atSlot := slot_eq_of_sameSlot gloas (anchor gloas zero) anchorSlot (anchorRoot gloas zero)
      (afterAnchor gloas zero) reachable votedFound parentHeld slotsOk started proposers slashings
      attested (window gloas) slotRoom past same
    obtain ⟨base, -, baseHeld, -, -⟩ := Store.blockStateAtEpoch_eq_ok_iff.mp gossipRead
    obtain ⟨other, otherFound⟩ := built.reachable.known_of_blockState baseHeld
    have shared := (agrees one member).2 _ _ _ otherFound votedFound
    subst shared
    have known : (gossipStore one).block data.beaconBlockRoot = .ok other := by
      simp [Store.block, otherFound, pure, Except.pure]
    exact ((attestationPayloadOutcome_eq_accept gloas known).mp payloadOk).1 atSlot
  -- The target epoch starts at or before the slot of the vote, and so before the block.
  obtain ⟨-, start, -, startOk, -⟩ := Store.blockStateAtEpoch_eq_ok_iff.mp gossipRead
  have startLe : start ≤ data.slot :=
    computeStartSlotAtEpoch_le_of_epoch_le startOk (by rw [slotEpoch])
  have before : start < inclusion.slot := by
    rw [← blockSlot]
    exact UInt64.lt_iff_toNat_lt.mpr
      (Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp startLe) past)
  -- The store of the proposer reads the same target for the voted block as gossip did.
  have walk := gossipTarget
  simp only [Store.getCheckpointBlock, startOk, Except.mapError, bind, Except.bind] at walk
  obtain ⟨targetNode, walked, -⟩ := map_ok_iff.mp walk
  obtain ⟨targetBlock, targetFound, targetBelow⟩ := Store.getAncestor_le walked
  have aboveAnchor : anchorBlock.slot ≤ start :=
    UInt64.le_trans (Store.Reachable.anchorSlot_le anchorSlot built.reachable targetFound)
      targetBelow
  have voteTarget := Store.getCheckpointBlock_of_same_blocks reachable (agrees one member).2
    startOk aboveAnchor ⟨voted, votedFound⟩ gossipTarget
  -- So the checks of the joined aggregate pass at `block`, from the store of the proposer.
  obtain ⟨committees, valid⟩ :=
    Store.ForwardReachableWith.onChainAggregate_checks_of_gossip_of_target electra sameData atState
      small shuffles distinct joined anchorSlot reached voteState voteTarget parentTarget startOk
      before parentHeld slotsOk started proposers slashings attested lookahead
      (voteInRing state voteState) blockInRing
  -- The rest of the step reads `block` alone.
  have aggregateData : attestation.data = data :=
    computeOnChainAggregate_data (fun aggregate member => by
      obtain ⟨signed, signedMember, rfl⟩ := List.mem_map.mp member
      exact sameData signed signedMember) joined
  have deadline : fork < .dencun →
      block.slot.toNat ≤ data.slot.toNat + preset.SLOTS_PER_EPOCH.toNat := fun dencun =>
    absurd (Nat.le_trans (by decide : Base.Fork.dencun ≤ .pectra) electra)
      (Nat.not_le_of_lt dencun)
  subst aggregateData
  exact processAttestation_exists_ok (Nat.le_trans (by decide) electra) parentSlot roots window
    slotRoom increment scaled holds participation room recent slotEpoch past early deadline
    committees source payloadIndex paid valid proposer

/-- Conditions on one vote at the start of a block's attestation list. -/
structure Store.VoteInclusionConditions (config : Config) (store : Store preset fork)
    (anchorState first : BeaconState preset fork) (parentRoot : Root) (data : AttestationData) :
    Prop where
  /-- From Gloas a nonzero payload vote needs the transition invariant at the anchor. -/
  anchor : .glamsterdam ≤ fork → data.index ≠ 0 → Invariant anchorState
  /-- In this case the anchor state does not hash to the zero root. -/
  anchorRoot : .glamsterdam ≤ fork → data.index ≠ 0 →
    Serialization.Ssz.SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0)
  /-- In this case the vote is after the slot of the anchor state. -/
  afterAnchor : .glamsterdam ≤ fork → data.index ≠ 0 → anchorState.slot < data.slot
  /-- The proposer holds the voted block. -/
  votedHeld : data.beaconBlockRoot ∈ store.blocks
  /-- The chain of the including block's parent has the vote's target checkpoint. -/
  parentTarget : store.getCheckpointBlock parentRoot data.target.epoch = .ok data.target.root
  /-- The vote state is before the seed's mix of the target epoch is written again. -/
  voteInRing : ∀ state,
    store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch = .ok state →
    (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  /-- So is the state after slashings. -/
  blockInRing : (getCurrentEpoch first).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
    data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  /-- The target is in the current or previous epoch. -/
  recent : data.target.epoch = getPreviousEpoch first ∨ data.target.epoch = getCurrentEpoch first
  /-- The minimum inclusion delay has passed. -/
  early : data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ first.slot.toNat
  /-- The vote predates the block. -/
  past : data.slot.toNat < first.slot.toNat
  /-- The source is the justified checkpoint for the target epoch. -/
  source : data.source =
    if data.target.epoch = getCurrentEpoch first then first.currentJustifiedCheckpoint
    else first.previousJustifiedCheckpoint

end EthLib.Consensus
