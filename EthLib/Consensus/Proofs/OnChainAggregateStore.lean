module

public import EthLib.Consensus.Proofs.OnChainAggregate
public import EthLib.Consensus.Proofs.ForkChoice.JustifiedVotes

/-!
# Proofs: from Electra, the common state of an on-chain aggregate from one store

Two checks of the on-chain aggregate at an endpoint state need a common state.

The endpoint is the state after the slots, the slashings and given attestations of a block.

This module takes the common state from one store, which also gives the runs from it.

The given attestations are a parameter, so the results apply at an actual inclusion in particular.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset} {state : BeaconState preset fork}

/-- A run that keeps the committees and what a signature check reads. -/
private abbrev Kept (s t : BeaconState preset fork) : Prop := RunKept s t ∧ SigningContextKept s t

/-- Every state follows itself. -/
private theorem Kept.refl (s : BeaconState preset fork) : Kept s s :=
  ⟨RunKept.refl s, SigningContextKept.refl s⟩

/-- Two runs in a row are one run. -/
private theorem Kept.trans {s m t : BeaconState preset fork} (one : Kept s m) (two : Kept m t) :
    Kept s t :=
  ⟨one.1.trans two.1, one.2.trans two.2⟩

/-- Advancing a state to an epoch start keeps the committees and what a signature check reads. -/
private theorem kept_lookaheadState {checks : SignatureChecks}
    {base state : BeaconState preset fork} {start : Slot}
    (ok : lookaheadState config checks base start = .ok state) : Kept base state := by
  rcases lookaheadState_eq_ok_iff.mp ok with ⟨-, slotsOk⟩ | ⟨-, rfl⟩
  · exact ⟨runKept_processSlots slotsOk, signingContextKept_processSlots slotsOk⟩
  · exact Kept.refl _

/-- In a store of one fork, the state of a block at an epoch is its lookahead state.

The state of the block is held at that fork, and the slots to the start cross no upgrade. -/
private theorem lookaheadState_of_blockStateAtEpoch {checks : SignatureChecks} {root : Root}
    {epoch : Epoch} (reachable : Store.ReachableAt config anchorState anchorBlock store)
    (computed : store.blockStateAtEpoch config fork checks root epoch = .ok state) :
    ∃ base start, store.blockStates[root]? = some ⟨fork, base⟩ ∧
      computeStartSlotAtEpoch preset epoch = .ok start ∧
      lookaheadState config checks base start = .ok state := by
  obtain ⟨forked, forkedOk, read⟩ := Store.blockStateAtEpoch_eq_ok_iff.mp computed
  rw [ForkedBeaconState.get?_eq_some_iff] at read
  subst read
  obtain ⟨held, start, found, startOk, ran⟩ := Store.forkedBlockStateAtEpoch_ok_iff.mp forkedOk
  -- The store holds states of its one fork only.
  obtain ⟨base, rfl⟩ := reachable.blockState_of_fork found
  refine ⟨base, start, found, startOk, lookaheadState_eq_ok_iff.mpr ?_⟩
  rcases ran with ⟨atOrAfter, same⟩ | ⟨below, slotsOk⟩
  · simp only [ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at same
    exact .inr ⟨atOrAfter, same⟩
  · exact .inl ⟨below, processSlotsAcross_same slotsOk⟩

/-- The state at which an including block runs an attestation follows its parent state. -/
private theorem kept_inclusion {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {parent advanced input proposersDone first mid : BeaconState preset fork}
    {inclusion : BeaconBlock preset fork} {parentSlot : Slot}
    {earlier : List (Attestation preset fork)}
    -- The parent state advances to the slot of the block, as `advanced`.
    (slotsOk : processSlots config checks parent inclusion.slot = .ok advanced)
    -- The steps of the block before its operations take `advanced` to `input`.
    (started : OperationsInput config checks engine advanced inclusion input)
    -- The proposer slashings of the block take `input` to `proposersDone`.
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- The attester slashings of the block then give `first`.
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    -- The attestations before the one at hand then give `mid`.
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first = .ok mid) :
    -- The state `mid` keeps the committees and what a signature check reads at the parent state.
    Kept parent mid :=
  Kept.trans ⟨runKept_processSlots slotsOk, signingContextKept_processSlots slotsOk⟩
    (runKept_attestationsPrefix started proposers slashings attested)

/-- The target epoch of the shared data of accepted aggregates that join is that of its slot. -/
private theorem slotEpoch_of_joined
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {signedAggregates : List (SignedAggregateAndProof preset fork)} {data : AttestationData}
    {attestation : Attestation preset fork}
    -- Every signed aggregate carries the data `data`.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Gossip accepts each one, with BLS checks, on a store whose state at the target is `state`.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (gossipStore : Store preset)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen gossipStore statuses signed currentTimeMs =
        .ok .accept ∧
      gossipStore.blockStateAtEpoch config fork .bls data.beaconBlockRoot data.target.epoch =
        .ok state)
    -- The aggregates join into the on-chain aggregate `attestation`.
    (joined : computeOnChainAggregate electra (signedAggregates.map (·.message.aggregate)) =
      .ok (some attestation)) :
    -- The target epoch of the data is the epoch of its slot.
    data.target.epoch = computeEpochAtSlot preset data.slot := by
  -- The on-chain aggregate exists, so some signed aggregate was accepted.
  exact slotEpoch_of_gossip sameData
    (fun s m => let ⟨a, b, c, d, h, _⟩ := accepted s m; ⟨a, b, c, d, h⟩)
    (fun empty => by simp [empty, computeOnChainAggregate] at joined)

/-- **From Electra, the on-chain aggregate passes two checks at a state of an including block.**

They are the committee check and the indexed check, after a given list of earlier attestations.

At an actual inclusion, that list holds the attestations before the aggregate in the block.

The store holds the common block at or below the voted block and the including block's parent.

The fork is before PQ, where the aggregates carry BLS signatures. -/
theorem Store.ReachableAt.onChainAggregate_checks_of_gossip_of_ancestor
    (electra : .pectra ≤ fork) (before : fork < .pq)
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {data : AttestationData} {attestation : Attestation preset fork}
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {voteNode parentNode ancestor parentAncestor : ForkChoiceNode} {voteSlot parentSlotWalk : Slot}
    {common parent advanced input proposersDone first block : BeaconState preset fork}
    {inclusion : BeaconBlock preset fork} {parentSlot : Slot}
    {earlier : List (Attestation preset fork)}
    -- Assume that the signed aggregates share one data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Assume that gossip accepts each of them, at a store whose state for their vote is `state`.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (gossipStore : Store preset)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen gossipStore statuses signed currentTimeMs =
        .ok .accept ∧
      gossipStore.blockStateAtEpoch config fork .bls data.beaconBlockRoot data.target.epoch =
        .ok state)
    -- Assume that from Gloas the registry of `state` is within its limit.
    --
    -- Before Gloas its type bounds it.
    (within : .glamsterdam ≤ fork → state.RegistryWithinLimit)
    -- Assume that the preset allows fewer than `2^24` committees in an epoch.
    --
    -- Mainnet and minimal do.
    (small : (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 24)
    -- The preset shuffles with at least one round, as mainnet and minimal do.
    (shuffles : preset.SHUFFLE_ROUND_COUNT ≠ 0)
    -- Assume that their committees differ.
    (distinct : ((signedAggregates.map (·.message.aggregate)).flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- Assume that they join into `attestation`.
    (joined : computeOnChainAggregate electra (signedAggregates.map (·.message.aggregate)) =
      .ok (some attestation))
    -- Assume that the handlers build the store.
    --
    -- Assume that the anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- Assume that the store's state for the vote is `state`, as EthLib's gossip reads it.
    (voteState : store.blockStateAtEpoch config fork .bls data.beaconBlockRoot data.target.epoch =
      .ok state)
    -- Assume that the walks back from the voted block and the including block's parent meet.
    --
    -- The block where they meet has the state `common`.
    (voteRoot : voteNode.root = data.beaconBlockRoot)
    (voteWalk : store.getAncestor fork voteNode voteSlot = .ok ancestor)
    (parentRoot : parentNode.root = inclusion.parentRoot)
    (parentWalk : store.getAncestor fork parentNode parentSlotWalk = .ok parentAncestor)
    (sameAncestor : parentAncestor.root = ancestor.root)
    (commonFound : store.blockStates[ancestor.root]? = some ⟨fork, common⟩)
    -- Assume that the including block runs on its parent state, to `block` before the aggregate.
    (parentHeld : store.blockStates[inclusion.parentRoot]? = some ⟨fork, parent⟩)
    (slotsOk : processSlots config checks parent inclusion.slot = .ok advanced)
    (started : OperationsInput config checks engine advanced inclusion input)
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first = .ok block)
    -- Assume that the target epoch is at most the epoch of `common` plus `MIN_SEED_LOOKAHEAD`.
    --
    -- The bound is not only a limit of the proof.
    --
    -- Branches that split over `MIN_SEED_LOOKAHEAD` epochs before it can have other committees.
    (final : data.target.epoch.toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- Assume that the preset fixes activity at least as far ahead, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Assume that the vote state is before the seed's mix of the target epoch is written again.
    (voteInRing : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Assume the same of `block`.
    (blockInRing : (getCurrentEpoch block).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    checkAttestationCommittees config block attestation = .ok () ∧
      ∃ indexed, getIndexedAttestation config block attestation (.absent before) = .ok indexed ∧
        isValidIndexedAttestation config .bls block indexed = .ok true := by
  -- The store's runs from the common block keep the committees and what a check reads.
  have fromCommon : ∀ {node ancestorNode : ForkChoiceNode} {slot : Slot}
      {held : BeaconState preset fork}, store.getAncestor fork node slot = .ok ancestorNode →
      ancestorNode.root = ancestor.root →
      store.blockStates[node.root]? = some ⟨fork, held⟩ →
      Kept common held := fun walk same held =>
    reachable.relation_of_getAncestor Kept Kept.refl Kept.trans
      (fun ok => ⟨runKept_stateTransition ok, signingContextKept_stateTransition ok⟩)
      anchorSlot walk held (same ▸ commonFound)
  -- The vote state is the voted block's state, advanced to the start of the target epoch.
  obtain ⟨base, start, baseHeld, -, advancedOk⟩ :=
    lookaheadState_of_blockStateAtEpoch reachable voteState
  have toVote : Kept common state :=
    (fromCommon voteWalk rfl (voteRoot ▸ baseHeld)).trans (kept_lookaheadState advancedOk)
  -- The including block runs from its parent state to `block`.
  have toBlock : Kept common block :=
    (fromCommon parentWalk sameAncestor (parentRoot ▸ parentHeld)).trans
      (kept_inclusion slotsOk started proposers slashings attested)
  -- Gossip checked that the target epoch is the epoch of the slot.
  have slotEpoch := slotEpoch_of_joined electra sameData accepted joined
  rw [slotEpoch] at final voteInRing blockInRing
  exact onChainAggregate_checks_of_gossip_of_runKept electra before sameData accepted within small
    shuffles distinct joined toVote.1 toBlock.1 toVote.2 toBlock.2 final lookahead voteInRing
    blockInRing

/-- **From Electra, if two blocks share a target checkpoint, the aggregate passes two checks.** -/
theorem Store.ForwardReachableWith.onChainAggregate_checks_of_gossip_of_target
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) (beforePq : fork < .pq)
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {data : AttestationData} {attestation : Attestation preset fork}
    {engine : ExecutionEngine preset fork}
    {start : Slot} {parent advanced input proposersDone first block : BeaconState preset fork}
    {inclusion : BeaconBlock preset fork} {parentSlot : Slot}
    -- At an actual inclusion, `earlier` holds the attestations before the aggregate in the block.
    {earlier : List (Attestation preset fork)}
    -- Assume that the signed aggregates share one data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Assume that gossip accepts each of them, at a store whose state for their vote is `state`.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (gossipStore : Store preset)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen gossipStore statuses signed currentTimeMs =
        .ok .accept ∧
      gossipStore.blockStateAtEpoch config fork .bls data.beaconBlockRoot data.target.epoch =
        .ok state)
    -- Assume that from Gloas the registry of `state` is in its limit; before, its type bounds it.
    (within : .glamsterdam ≤ fork → state.RegistryWithinLimit)
    -- Assume that the preset allows under `2^24` committees in an epoch, as mainnet and minimal do.
    (small : (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 24)
    -- The preset shuffles with at least one round, as mainnet and minimal do.
    (shuffles : preset.SHUFFLE_ROUND_COUNT ≠ 0)
    -- Assume that their committees differ.
    (distinct : ((signedAggregates.map (·.message.aggregate)).flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- Assume that they join into `attestation`.
    (joined : computeOnChainAggregate electra (signedAggregates.map (·.message.aggregate)) =
      .ok (some attestation))
    -- Assume that the handlers build the store with the BLS checks, under a forward clock.
    -- Assume that the anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- Assume that the store's state for the vote is `state`, as EthLib's gossip reads it.
    (voteState : store.blockStateAtEpoch config fork .bls data.beaconBlockRoot data.target.epoch =
      .ok state)
    -- Assume that this store checks the target root for the voted block, as gossip's store did.
    (voteTarget : store.getCheckpointBlock fork data.beaconBlockRoot data.target.epoch =
      .ok data.target.root)
    -- Assume that it is also the ancestor of the including block's parent at that start.
    (parentTarget : store.getCheckpointBlock fork inclusion.parentRoot data.target.epoch =
      .ok data.target.root)
    -- Assume that the target epoch starts at the slot `start`.
    (startOk : computeStartSlotAtEpoch preset data.target.epoch = .ok start)
    -- Assume that the including block is after that start, as at any inclusion of the vote.
    (before : start < inclusion.slot)
    -- Assume that the store holds the state `parent` of the including block's parent.
    (parentHeld : store.blockStates[inclusion.parentRoot]? = some ⟨fork, parent⟩)
    -- Assume that the slots up to the including block's slot take `parent` to `advanced`.
    (slotsOk : processSlots config .bls parent inclusion.slot = .ok advanced)
    -- Assume that the including block starts its operations at `input`, from `advanced`.
    (started : OperationsInput config .bls engine advanced inclusion input)
    -- Assume that its proposer slashings take `input` to `proposersDone`.
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config .bls) input = .ok proposersDone)
    -- Assume that its attester slashings then take `proposersDone` to `first`.
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config .bls) proposersDone = .ok first)
    -- Assume that the attestations of `earlier` then take `first` to `block`.
    (attested : earlier.foldlM (processAttestation config .bls · parentSlot ·) first = .ok block)
    -- Assume that the preset fixes activity at least as far ahead, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Assume that the vote state is before the seed's mix of the target epoch is written again.
    (voteInRing : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Assume the same of `block`.
    (blockInRing : (getCurrentEpoch block).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The on-chain aggregate passes the committee check at `block`.
    checkAttestationCommittees config block attestation = .ok () ∧
      ∃ indexed,
        -- It has an indexed form `indexed` at `block`.
        getIndexedAttestation config block attestation (.absent beforePq) = .ok indexed ∧
        -- That indexed form passes the indexed check with the BLS checks at `block`.
        isValidIndexedAttestation config .bls block indexed = .ok true := by
  -- The common state is the state of the target checkpoint.
  have reachable := reached.reachable
  -- The target checkpoint block is held, with a state.
  have targetWalk := parentTarget
  simp only [Store.getCheckpointBlock, startOk, Except.mapError, bind, Except.bind] at targetWalk
  obtain ⟨targetNode, walked, targetWalk⟩ := map_ok_iff.mp targetWalk
  obtain ⟨targetBlock, targetFound, -⟩ := Store.getAncestor_le walked
  rw [targetWalk] at targetFound
  -- The store holds blocks of its one fork only.
  obtain ⟨targetValue, rfl⟩ := reachable.block_of_fork targetFound
  obtain ⟨targetBase, targetHeld, -, -⟩ := reachable.blockStatesFromParents targetFound
  -- The including side runs from the state of the target checkpoint to `block`.
  obtain ⟨boundary, boundaryOk, toAdvancedRun, toAdvancedKeys⟩ :=
    reached.target_run_of_parent anchorSlot parentHeld slotsOk startOk before parentTarget
      targetHeld
  have toBlock : Kept boundary block :=
    Kept.trans ⟨toAdvancedRun, toAdvancedKeys⟩
      (runKept_attestationsPrefix started proposers slashings attested)
  -- The vote side runs from the same state to the vote state.
  obtain ⟨base, start', baseHeld, startOk', advancedOk⟩ :=
    lookaheadState_of_blockStateAtEpoch reachable voteState
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  obtain ⟨voted, votedFound⟩ := reachable.known_of_blockState baseHeld
  have toVote : Kept boundary state := by
    by_cases atOrAfter : start ≤ voted.slot
    · obtain ⟨boundary', boundaryOk', toBase⟩ := reached.relation_of_checkpointPrefix
        (checkpoint := ⟨data.target.epoch, data.target.root⟩) Kept Kept.refl Kept.trans
        (fun ok => ⟨runKept_stateTransition ok, signingContextKept_stateTransition ok⟩)
        (fun midOk atOrAfter ok => relation_of_processSlots_of_stateTransition Kept Kept.trans
          (fun ok => ⟨runKept_processSlots ok, signingContextKept_processSlots ok⟩)
          (fun ok => ⟨runKept_processBlock ok, signingContextKept_processBlock ok⟩)
          midOk atOrAfter ok)
        anchorSlot voteTarget votedFound startOk atOrAfter targetHeld baseHeld
      rw [boundaryOk, Except.ok.injEq] at boundaryOk'
      subst boundaryOk'
      exact toBase.trans (kept_lookaheadState advancedOk)
    · -- A voted block before the start is its own target, and the vote state is the boundary.
      have early : voted.slot ≤ start := UInt64.le_of_lt (UInt64.not_le.mp atOrAfter)
      have own : data.target.root = data.beaconBlockRoot := by
        have own : store.getAncestor fork ⟨data.beaconBlockRoot, .pending⟩ start =
            .ok ⟨data.beaconBlockRoot, .pending⟩ :=
          Store.getAncestor_of_le (node := ⟨data.beaconBlockRoot, .pending⟩) votedFound early
        simp only [Store.getCheckpointBlock, startOk, Except.mapError, bind, Except.bind, own,
          pure, Except.pure, Except.ok.injEq] at voteTarget
        exact voteTarget.symm
      rw [own, baseHeld, Option.some.injEq] at targetHeld
      simp only [ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at targetHeld
      subst targetHeld
      rw [boundaryOk, Except.ok.injEq] at advancedOk
      subst advancedOk
      exact Kept.refl _
  -- Gossip checked that the target epoch is the epoch of the slot.
  have slotEpoch := slotEpoch_of_joined electra sameData accepted joined
  -- The state of the target checkpoint is at the target epoch start or later.
  have late : start ≤ boundary.slot := by
    rcases lookaheadState_eq_ok_iff.mp boundaryOk with ⟨-, slotsOk⟩ | ⟨late, rfl⟩
    · exact UInt64.le_of_eq (processSlots_slot slotsOk).2.symm
    · exact late
  -- So it is at the target epoch or later, and the epoch bound holds.
  have final : data.target.epoch.toNat ≤ (getCurrentEpoch boundary).toNat := by
    by_cases positive : 0 < preset.SLOTS_PER_EPOCH
    · rw [← computeEpochAtSlot_computeStartSlotAtEpoch positive startOk]
      exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp late)
    · -- With no slot in an epoch, every epoch is zero.
      have zero : preset.SLOTS_PER_EPOCH.toNat = 0 := by
        have := UInt64.lt_iff_toNat_lt.not.mp positive
        simp only [UInt64.toNat_zero] at this
        omega
      rw [slotEpoch, computeEpochAtSlot, UInt64.toNat_div, zero, Nat.div_zero]
      exact Nat.zero_le _
  rw [slotEpoch] at final voteInRing blockInRing
  exact onChainAggregate_checks_of_gossip_of_runKept electra beforePq sameData accepted within
    small shuffles distinct joined toVote.1 toBlock.1 toVote.2 toBlock.2 (by omega) lookahead
    voteInRing blockInRing

end EthLib.Consensus
