module

public import EthLib.Consensus.Proofs.OnChainAggregate
public import EthLib.Consensus.Proofs.ForkChoice.JustifiedVotes
public import EthLib.Consensus.Proofs.ForkChoice.StoreAgreement

/-!
# Proofs: from Electra, the common state of an on-chain aggregate from one store

Two checks of the on-chain aggregate at an endpoint state need a common state.

The endpoint is the state after the slots, the slashings and given attestations of a block.

This module takes the common state from one store, which also gives the runs from it.

The given attestations are a parameter, so the results apply at an actual inclusion in particular.

When the handlers build the gossip stores from any anchors, the checks pass or SHA-256 collides.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork} {state : BeaconState preset fork}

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
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (gossipStore : Store preset fork)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen gossipStore statuses signed currentTimeMs =
        .ok .accept ∧
      gossipStore.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch =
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

/-- **From Electra, the on-chain aggregate passes two checks at a state of an including block.** -/
theorem Store.Reachable.onChainAggregate_checks_of_gossip_of_ancestor
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {data : AttestationData} {attestation : Attestation preset fork}
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {voteNode parentNode ancestor parentAncestor : ForkChoiceNode} {voteSlot parentSlotWalk : Slot}
    {common parent advanced input proposersDone first block : BeaconState preset fork}
    {inclusion : BeaconBlock preset fork} {parentSlot : Slot}
    -- At an actual inclusion, `earlier` holds the attestations before the aggregate in the block.
    {earlier : List (Attestation preset fork)}
    -- Assume that the signed aggregates share one data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Assume that gossip accepts each of them, at a store whose state for their vote is `state`.
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (gossipStore : Store preset fork)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen gossipStore statuses signed currentTimeMs =
        .ok .accept ∧
      gossipStore.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch =
        .ok state)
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
    -- Assume that the anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Assume that the handlers build the store.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Assume that the store's state for the vote is `state`, as EthLib's gossip reads it.
    (voteState : store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch =
      .ok state)
    -- Assume that the node `voteNode` is the voted block.
    (voteRoot : voteNode.root = data.beaconBlockRoot)
    -- Assume that the walk back from the voted block to the slot `voteSlot` ends at `ancestor`.
    (voteWalk : store.getAncestor voteNode voteSlot = .ok ancestor)
    -- Assume that the node `parentNode` is the including block's parent.
    (parentRoot : parentNode.root = inclusion.parentRoot)
    -- Assume that the walk back from that parent to `parentSlotWalk` ends at `parentAncestor`.
    (parentWalk : store.getAncestor parentNode parentSlotWalk = .ok parentAncestor)
    -- Assume that the two walks meet: they end at one block.
    (sameAncestor : parentAncestor.root = ancestor.root)
    -- Assume that the store holds the state `common` of the block where they meet.
    (commonFound : store.blockStates[ancestor.root]? = some common)
    -- Assume that the store holds the state `parent` of the including block's parent.
    (parentHeld : store.blockStates[inclusion.parentRoot]? = some parent)
    -- Assume that the slots up to the including block's slot take `parent` to `advanced`.
    (slotsOk : processSlots config checks parent inclusion.slot = .ok advanced)
    -- Assume that the including block starts its operations at `input`, from `advanced`.
    (started : OperationsInput config checks engine advanced inclusion input)
    -- Assume that its proposer slashings take `input` to `proposersDone`.
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- Assume that its attester slashings then take `proposersDone` to `first`.
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    -- Assume that the attestations of `earlier` then take `first` to `block`.
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first = .ok block)
    -- Assume that the target epoch is at most the epoch of `common` plus `MIN_SEED_LOOKAHEAD`.
    (final : data.target.epoch.toNat ≤
      -- The bound is real: branches that split this far before the target can differ in committees.
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- Assume that the preset fixes activity at least as far ahead, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Assume that the vote state is before the seed's mix of the target epoch is written again.
    (voteInRing : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Assume the same of `block`.
    (blockInRing : (getCurrentEpoch block).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The on-chain aggregate passes the committee check at `block`.
    checkAttestationCommittees block attestation = .ok () ∧
      -- It has an indexed form `indexed` at `block`.
      ∃ indexed, getIndexedAttestation block attestation = .ok indexed ∧
        -- That indexed form passes the indexed check with the BLS checks at `block`.
        isValidIndexedAttestation config .bls block indexed = .ok true := by
  -- The store's runs from the common block keep the committees and what a check reads.
  have fromCommon : ∀ {node ancestorNode : ForkChoiceNode} {slot : Slot}
      {held : BeaconState preset fork}, store.getAncestor node slot = .ok ancestorNode →
      ancestorNode.root = ancestor.root → store.blockStates[node.root]? = some held →
      Kept common held := fun walk same held =>
    reachable.relation_of_getAncestor Kept Kept.refl Kept.trans
      (fun ok => ⟨runKept_stateTransition ok, signingContextKept_stateTransition ok⟩)
      anchorSlot walk held (same ▸ commonFound)
  -- The vote state is the voted block's state, advanced to the start of the target epoch.
  obtain ⟨base, start, baseHeld, -, advancedOk⟩ := Store.blockStateAtEpoch_eq_ok_iff.mp voteState
  have toVote : Kept common state :=
    (fromCommon voteWalk rfl (voteRoot ▸ baseHeld)).trans (kept_lookaheadState advancedOk)
  -- The including block runs from its parent state to `block`.
  have toBlock : Kept common block :=
    (fromCommon parentWalk sameAncestor (parentRoot ▸ parentHeld)).trans
      (kept_inclusion slotsOk started proposers slashings attested)
  -- Gossip checked that the target epoch is the epoch of the slot.
  have slotEpoch := slotEpoch_of_joined electra sameData accepted joined
  rw [slotEpoch] at final voteInRing blockInRing
  exact onChainAggregate_checks_of_gossip_of_runKept electra sameData accepted small shuffles
    distinct joined toVote.1 toBlock.1 toVote.2 toBlock.2 final lookahead voteInRing blockInRing

/-- **From Electra, the joined aggregate passes two checks, or two stores collide in SHA-256.**

Each signed aggregate names the store at which gossip accepted it. -/
theorem Store.Reachable.onChainAggregate_checks_or_collision_of_gossip
    -- The SSZ laws of blocks and states need these preset lengths to be positive.
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)]
    [NeZero preset.PTC_SIZE.toNat] [NeZero (2 * preset.SLOTS_PER_EPOCH.toNat)]
    [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)]
    [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {gossipStore : SignedAggregateAndProof preset fork → Store preset fork}
    {data : AttestationData} {attestation : Attestation preset fork}
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {voteNode parentNode ancestor parentAncestor : ForkChoiceNode} {voteSlot parentSlotWalk : Slot}
    {common parent advanced input proposersDone first block : BeaconState preset fork}
    {inclusion : BeaconBlock preset fork} {parentSlot : Slot}
    -- At an actual inclusion, `earlier` holds the attestations before the aggregate in the block.
    {earlier : List (Attestation preset fork)}
    -- Assume that the signed aggregates share one data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Assume that the handlers build each gossip store, from an anchor and config of its own,
    (accepted : ∀ signed ∈ signedAggregates,
      (∃ (gossipConfig : Config) (gossipAnchor : BeaconState preset fork)
        (gossipAnchorBlock : BeaconBlock preset fork),
        Store.Reachable gossipConfig gossipAnchor gossipAnchorBlock (gossipStore signed)) ∧
      -- and that gossip accepts it there under the including store's config, as one network does.
      ∃ (seen : Seen) (statuses : PayloadStatuses) (currentTimeMs : UInt64),
        validateAggregateAndProof config .bls seen (gossipStore signed) statuses signed
          currentTimeMs = .ok .accept)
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
    -- Assume that the anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Assume that the handlers build the including store.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Assume that the including store's state for the vote is `state`.
    (voteState : store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch =
      .ok state)
    -- Assume that the node `voteNode` is the voted block.
    (voteRoot : voteNode.root = data.beaconBlockRoot)
    -- Assume that the walk back from the voted block to the slot `voteSlot` ends at `ancestor`.
    (voteWalk : store.getAncestor voteNode voteSlot = .ok ancestor)
    -- Assume that the node `parentNode` is the including block's parent.
    (parentRoot : parentNode.root = inclusion.parentRoot)
    -- Assume that the walk back from that parent to `parentSlotWalk` ends at `parentAncestor`.
    (parentWalk : store.getAncestor parentNode parentSlotWalk = .ok parentAncestor)
    -- Assume that the two walks meet: they end at one block.
    (sameAncestor : parentAncestor.root = ancestor.root)
    -- Assume that the store holds the state `common` of the block where they meet.
    (commonFound : store.blockStates[ancestor.root]? = some common)
    -- Assume that the store holds the state `parent` of the including block's parent.
    (parentHeld : store.blockStates[inclusion.parentRoot]? = some parent)
    -- Assume that the slots up to the including block's slot take `parent` to `advanced`.
    (slotsOk : processSlots config checks parent inclusion.slot = .ok advanced)
    -- Assume that the including block starts its operations at `input`, from `advanced`.
    (started : OperationsInput config checks engine advanced inclusion input)
    -- Assume that its proposer slashings take `input` to `proposersDone`.
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- Assume that its attester slashings then take `proposersDone` to `first`.
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    -- Assume that the attestations of `earlier` then take `first` to `block`.
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first = .ok block)
    -- Assume that the target epoch is at most the epoch of `common` plus `MIN_SEED_LOOKAHEAD`.
    (final : data.target.epoch.toNat ≤
      -- The bound is real: branches that split this far before the target can differ in committees.
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- Assume that the preset fixes activity at least as far ahead, as mainnet and minimal do.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- Assume that the vote state is before the seed's mix of the target epoch is written again.
    (voteInRing : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Assume the same of `block`.
    (blockInRing : (getCurrentEpoch block).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The on-chain aggregate passes the committee check at `block`.
    (checkAttestationCommittees block attestation = .ok () ∧
      -- It has an indexed form `indexed` at `block`.
      ∃ indexed, getIndexedAttestation block attestation = .ok indexed ∧
        -- That indexed form passes the indexed check with the BLS checks at `block`.
        isValidIndexedAttestation config .bls block indexed = .ok true) ∨
    -- Or the store of one aggregate and the including store collide at the voted root.
    ∃ signed ∈ signedAggregates,
      Store.TreeCollisionAt store (gossipStore signed) data.beaconBlockRoot := by
  -- Either the store of some aggregate collides with the including store, or none does.
  by_cases collides : ∃ signed ∈ signedAggregates,
      Store.TreeCollisionAt store (gossipStore signed) data.beaconBlockRoot
  · exact .inr collides
  refine .inl (Store.Reachable.onChainAggregate_checks_of_gossip_of_ancestor electra sameData
    (fun signed member => ?_) small shuffles distinct joined anchorSlot reachable voteState
    voteRoot voteWalk parentRoot parentWalk sameAncestor commonFound parentHeld slotsOk started
    proposers slashings attested final lookahead voteInRing blockInRing)
  -- Gossip read a state of the voted block at its store.
  obtain ⟨⟨_, _, _, gossipReachable⟩, seen, statuses, currentTimeMs, acceptedOne⟩ :=
    accepted signed member
  obtain ⟨_, _, _, inCommittee⟩ :=
    (validateAggregateAndProof_eq_accept_iff_of_electra electra).mp acceptedOne
  obtain ⟨_, gossipRead, -⟩ := AggregateChecksPass.of_accept inCommittee
  rw [sameData signed member] at gossipRead
  obtain ⟨left, start, leftFound, startOk, advancedOk⟩ :=
    Store.blockStateAtEpoch_eq_ok_iff.mp voteState
  obtain ⟨right, -, rightFound, -⟩ := Store.blockStateAtEpoch_eq_ok_iff.mp gossipRead
  -- With no collision, that store holds the including store's state for the voted block.
  rcases reachable.blockStates_eq_or_collision gossipReachable leftFound rightFound with
    ⟨-, rfl⟩ | collision
  · exact ⟨seen, gossipStore signed, statuses, currentTimeMs, acceptedOne,
      Store.blockStateAtEpoch_eq_ok_iff.mpr ⟨left, start, rightFound, startOk, advancedOk⟩⟩
  · exact absurd ⟨signed, member, collision⟩ collides

/-- The state that gossip reads for a vote follows the state of its target checkpoint. -/
theorem Store.ForwardReachableWith.target_run_of_vote
    -- The handlers build the store with BLS checks and a forward clock.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- The anchor block is no later than the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The vote, the first slot of its target epoch and the state of the target block.
    {data : AttestationData} {start : Slot} {targetBase : BeaconState preset fork}
    -- The target epoch is the epoch of the vote.
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    -- The vote names the checkpoint of the voted block at the target epoch.
    (voteTarget : store.getCheckpointBlock data.beaconBlockRoot data.target.epoch =
      .ok data.target.root)
    -- Gossip reads the state of the voted block, advanced to the target epoch if needed.
    (voteState : store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch =
      .ok state)
    -- The target epoch starts at the slot `start`.
    (startOk : computeStartSlotAtEpoch preset data.target.epoch = .ok start)
    -- The store holds the state of the target block.
    (targetHeld : store.blockStates[data.target.root]? = some targetBase) :
    -- Advancing the target block's state to the start if needed gives the checkpoint state.
    ∃ boundary, lookaheadState config .bls targetBase start = .ok boundary ∧
      -- Its epoch is at least the target epoch.
      data.target.epoch.toNat ≤ (getCurrentEpoch boundary).toNat ∧
      -- The run to the vote state keeps the committee inputs.
      RunKept boundary state ∧
      -- It also keeps the keys, fork versions and genesis validators root.
      SigningContextKept boundary state := by
  obtain ⟨base, start', baseHeld, startOk', advancedOk⟩ :=
    Store.blockStateAtEpoch_eq_ok_iff.mp voteState
  rw [startOk, Except.ok.injEq] at startOk'
  subst startOk'
  obtain ⟨voted, votedFound⟩ := reached.reachable.known_of_blockState baseHeld
  obtain ⟨boundary, boundaryOk, kept⟩ : ∃ boundary,
      lookaheadState config .bls targetBase start = .ok boundary ∧ Kept boundary state := by
    by_cases atOrAfter : start ≤ voted.slot
    · obtain ⟨boundary, boundaryOk, toBase⟩ := reached.relation_of_checkpointPrefix
        (checkpoint := data.target) Kept Kept.refl Kept.trans
        (fun ok => ⟨runKept_stateTransition ok, signingContextKept_stateTransition ok⟩)
        (fun midOk atOrAfter ok => relation_of_processSlots_of_stateTransition Kept Kept.trans
          (fun ok => ⟨runKept_processSlots ok, signingContextKept_processSlots ok⟩)
          (fun ok => ⟨runKept_processBlock ok, signingContextKept_processBlock ok⟩)
          midOk atOrAfter ok)
        anchorSlot voteTarget votedFound startOk atOrAfter targetHeld baseHeld
      exact ⟨boundary, boundaryOk, toBase.trans (kept_lookaheadState advancedOk)⟩
    · -- A voted block before the start is its own target, and the vote state is the boundary.
      have early : voted.slot ≤ start := UInt64.le_of_lt (UInt64.not_le.mp atOrAfter)
      have own : data.target.root = data.beaconBlockRoot := by
        have own : store.getAncestor { root := data.beaconBlockRoot } start =
            .ok { root := data.beaconBlockRoot } :=
          Store.getAncestor_of_le (node := { root := data.beaconBlockRoot }) votedFound early
        simp only [Store.getCheckpointBlock, startOk, Except.mapError, bind, Except.bind, own,
          pure, Except.pure, Except.ok.injEq] at voteTarget
        exact voteTarget.symm
      rw [own, baseHeld, Option.some.injEq] at targetHeld
      subst targetHeld
      exact ⟨state, advancedOk, Kept.refl _⟩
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
  exact ⟨boundary, boundaryOk, final, kept⟩

/-- **From Electra, if two blocks share a target checkpoint, the aggregate passes two checks.** -/
theorem Store.ForwardReachableWith.onChainAggregate_checks_of_gossip_of_target
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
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
    (accepted : ∀ signed ∈ signedAggregates, ∃ (seen : Seen) (gossipStore : Store preset fork)
      (statuses : PayloadStatuses) (currentTimeMs : UInt64),
      validateAggregateAndProof config .bls seen gossipStore statuses signed currentTimeMs =
        .ok .accept ∧
      gossipStore.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch =
        .ok state)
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
    -- Assume that the anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Assume that the handlers build the store with the BLS checks, under a forward clock.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- Assume that the store's state for the vote is `state`, as EthLib's gossip reads it.
    (voteState : store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch =
      .ok state)
    -- Assume that this store checks the target root for the voted block, as gossip's store did.
    (voteTarget : store.getCheckpointBlock data.beaconBlockRoot data.target.epoch =
      .ok data.target.root)
    -- Assume that it is also the ancestor of the including block's parent at that start.
    (parentTarget : store.getCheckpointBlock inclusion.parentRoot data.target.epoch =
      .ok data.target.root)
    -- Assume that the target epoch starts at the slot `start`.
    (startOk : computeStartSlotAtEpoch preset data.target.epoch = .ok start)
    -- Assume that the including block is after that start, as at any inclusion of the vote.
    (before : start < inclusion.slot)
    -- Assume that the store holds the state `parent` of the including block's parent.
    (parentHeld : store.blockStates[inclusion.parentRoot]? = some parent)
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
    checkAttestationCommittees block attestation = .ok () ∧
      -- It has an indexed form `indexed` at `block`.
      ∃ indexed, getIndexedAttestation block attestation = .ok indexed ∧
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
  obtain ⟨targetBase, targetHeld, -, -⟩ := reachable.blockStatesFromParents targetFound
  -- The including side runs from the state of the target checkpoint to `block`.
  obtain ⟨boundary, boundaryOk, toAdvancedRun, toAdvancedKeys⟩ :=
    reached.target_run_of_parent anchorSlot parentHeld slotsOk startOk before parentTarget
      targetHeld
  have toBlock : Kept boundary block :=
    Kept.trans ⟨toAdvancedRun, toAdvancedKeys⟩
      (runKept_attestationsPrefix started proposers slashings attested)
  -- Gossip checked that the target epoch is the epoch of the slot.
  have slotEpoch := slotEpoch_of_joined electra sameData accepted joined
  -- The vote and the including block both follow the same checkpoint state.
  obtain ⟨other, otherOk, final, toVote⟩ :=
    reached.target_run_of_vote anchorSlot slotEpoch voteTarget voteState startOk targetHeld
  rw [boundaryOk, Except.ok.injEq] at otherOk
  subst otherOk
  rw [slotEpoch] at final voteInRing blockInRing
  exact onChainAggregate_checks_of_gossip_of_runKept electra sameData accepted small shuffles
    distinct joined toVote.1 toBlock.1 toVote.2 toBlock.2 (by omega) lookahead voteInRing
    blockInRing

end EthLib.Consensus
