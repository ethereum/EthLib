module

public import EthLib.Consensus.Proofs.Gossip.Attestation
public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
public import EthLib.Consensus.Proofs.ForkChoice.Network
import EthLib.Consensus.Proofs.OnChainAggregateStore

/-!
# From an accepted gossip aggregate to the wire attestation handler

Within one fork the voted block and its target checkpoint give the same indexed attestation.

At a later event, the vote must be past its slot and its target must still be recent.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork} {signed : SignedAggregateAndProof preset fork}
  {seen : Seen} {statuses : PayloadStatuses} {time : UInt64}

/-- With fixed checks, the cache returns the computed checkpoint state even on a hit. -/
private theorem storeTarget_of_computed {checks : SignatureChecks} {target : Checkpoint}
    {state : BeaconState preset fork}
    -- The handlers use the same signature checks throughout.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The target block's state advances to the checkpoint state if needed.
    (computed : store.computeCheckpointState config checks target = .ok state) :
    -- Storing the checkpoint succeeds.
    ∃ cached, store.storeTargetCheckpointState config checks target = .ok cached ∧
      -- The handler reads the computed state.
      cached.checkpointState target = .ok state := by
  obtain ⟨cached, read, stored, found⟩ :=
    Models.Network.Store.exists_storeTargetCheckpointState computed
  refine ⟨cached, stored, ?_⟩
  rcases Store.storeTargetCheckpointState_eq_ok_iff.mp stored with
    ⟨-, hit⟩ | ⟨fresh, -, freshOk, rfl⟩
  · -- An existing entry came from the same block state with the same checks.
    subst cached
    obtain ⟨base, start, held, startOk, origin⟩ :=
      reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp found)
    have same : store.computeCheckpointState config checks target = .ok read := by
      refine Store.blockStateAtEpoch_eq_ok_iff.mpr ⟨base, start, held, startOk, ?_⟩
      rcases origin with ⟨le, rfl⟩ | ⟨lt, _, rfl, slots⟩
      · exact lookaheadState_eq_ok_iff.mpr (.inr ⟨le, rfl⟩)
      · exact lookaheadState_eq_ok_iff.mpr (.inl ⟨lt, slots⟩)
    rw [computed, Except.ok.injEq] at same
    exact same.symm ▸ found
  · -- A miss inserts precisely the state just computed.
    rw [computed, Except.ok.injEq] at freshOk
    exact Store.checkpointState_ok_iff.mpr (by simp [freshOk])

/-- From Electra, a gossip aggregate in its own slot still has to wait for the next slot. -/
theorem onAttestation_notYetDue_of_gossip {gossipChecks handlerChecks : SignatureChecks}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Gossip accepts the signed aggregate in this store, with any signature checks.
    (accepted : validateAggregateAndProof config gossipChecks seen store statuses signed time =
      .ok .accept)
    -- The store clock is in the slot of the vote.
    (current : store.getCurrentSlot config = .ok signed.message.aggregate.data.slot)
    -- The next slot fits in 64 bits.
    (fits : signed.message.aggregate.data.slot.toNat + 1 < 2 ^ 64)
    -- The block that the vote names is no later than the vote.
    (notFuture : ∀ voted, store.blocks[signed.message.aggregate.data.beaconBlockRoot]? =
      some voted → voted.slot ≤ signed.message.aggregate.data.slot) :
    -- The handler, with any signature checks, stops at the due slot check.
    store.onAttestation config handlerChecks signed.message.aggregate false =
      .error (.attestationNotYetDue signed.message.aggregate.data.slot
        signed.message.aggregate.data.slot) := by
  obtain ⟨index, _, -, passed⟩ :=
    (validateAggregateAndProof_eq_accept_iff_of_electra electra).mp accepted
  obtain ⟨target, payload⟩ :=
    target_payload_of_voteOutcome (voteOutcome_of_validateAggregateInCommittee passed)
  obtain ⟨_, _, -, held, -, descends⟩ := Store.isAncestor_of_getCheckpointBlock target
  obtain ⟨voted, known, -⟩ := Store.slot_le_of_isAncestor held descends
  have epoch := slotEpoch_of_validateAggregateAndProof_eq_accept accepted
  have valid := Store.validateOnAttestation_eq_of_facts
    (attestation := signed.message.aggregate) current (.inl epoch) epoch known
    (notFuture voted known)
    (fun gloas => validatePayloadVote_of_attestationPayloadOutcome gloas
      (Store.block_ok_iff.mpr known) index payload) target fits
  simp [Store.onAttestation, valid, bind, Except.bind]

/-- The wire checks still pass if the handler keeps every block and the verified payload. -/
private theorem onAttestation_of_gossip_of_blocks {after : Store preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The anchor block and its state have the same slot.
    (aligned : anchorBlock.slot = anchorState.slot)
    -- The handlers build the gossip store with the BLS checks and a forward clock.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- The handler runs in a store built the same way.
    (later : Store.ForwardReachableWith config .bls anchorState anchorBlock after)
    -- The later store still has every block that the gossip store held.
    (blocks : ∀ {root : Root} {block : BeaconBlock preset fork},
      store.blocks[root]? = some block → after.blocks[root]? = some block)
    -- From Gloas the voted payload stays verified if it was verified at gossip.
    (payloads : ∀ g,
      store.isPayloadVerified g signed.message.aggregate.data.beaconBlockRoot = true →
      after.isPayloadVerified g signed.message.aggregate.data.beaconBlockRoot = true)
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Gossip accepts the signed aggregate in the first store with BLS checks.
    (accepted : validateAggregateAndProof config .bls seen store statuses signed time = .ok .accept)
    -- The block that the vote names is no later than the vote.
    (notFuture : ∀ voted, store.blocks[signed.message.aggregate.data.beaconBlockRoot]? =
      some voted → voted.slot ≤ signed.message.aggregate.data.slot)
    -- The later store clock reads the slot `current`.
    {current : Slot} (currentOk : after.getCurrentSlot config = .ok current)
    -- The slot of the vote has passed.
    (past : signed.message.aggregate.data.slot < current)
    -- The target epoch is still current or previous.
    (recent : signed.message.aggregate.data.target.epoch = computeEpochAtSlot preset current ∨
      signed.message.aggregate.data.target.epoch =
        saturatingSub (computeEpochAtSlot preset current) 1) :
    -- The handler receives the attestation inside the signed aggregate.
    let aggregate := signed.message.aggregate
    -- Gossip reads the state of the voted block, advanced to the target epoch if needed.
    ∃ state indexed cached boundary, store.blockStateAtEpoch config .bls
        aggregate.data.beaconBlockRoot aggregate.data.target.epoch = .ok state ∧
      -- Gossip reads this indexed attestation there.
      getIndexedAttestation state aggregate = .ok indexed ∧
      -- Gossip validates the indexed attestation under the BLS checks.
      isValidIndexedAttestation config .bls state indexed = .ok true ∧
      -- The handler stores the checkpoint state unless it is already cached.
      after.storeTargetCheckpointState config .bls aggregate.data.target = .ok cached ∧
      -- It reads the state of the target checkpoint.
      cached.checkpointState aggregate.data.target = .ok boundary ∧
      -- The committee check passes there.
      checkAttestationCommittees boundary aggregate = .ok () ∧
      -- The handler reads the same indexed attestation as gossip.
      getIndexedAttestation boundary aggregate = .ok indexed ∧
      -- The signature check passes there.
      isValidIndexedAttestation config .bls boundary indexed = .ok true ∧
      -- The wire handler applies the latest message rule to exactly those indices.
      after.onAttestation config .bls aggregate false =
        .ok (cached.updateLatestMessages indexed.attestingIndices.data.toList aggregate) := by
  intro aggregate
  obtain ⟨index, committee, one, passed⟩ :=
    (validateAggregateAndProof_eq_accept_iff_of_electra electra).mp accepted
  obtain ⟨state, voteState, checks, -⟩ := AggregateChecksPass.of_accept passed
  change AggregateChecksPass config .bls state aggregate committee at checks
  obtain ⟨target, payload⟩ :=
    target_payload_of_voteOutcome (voteOutcome_of_validateAggregateInCommittee passed)
  -- Both roots are known on the branch of the vote, whatever head the receiver prefers.
  obtain ⟨start, _, startOk, held, -⟩ := Store.isAncestor_of_getCheckpointBlock target
  obtain ⟨targetBase, targetHeld, -⟩ := reached.reachable.blockStatesFromParents held
  obtain ⟨base, first, found, firstOk, advanced⟩ := Store.blockStateAtEpoch_eq_ok_iff.mp voteState
  obtain ⟨voted, known⟩ := reached.reachable.known_of_blockState found
  have before := notFuture voted known
  have fits : aggregate.data.slot.toNat + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (UInt64.lt_iff_toNat_lt.mp past) current.toNat_lt
  -- The wire check only needs the verified payload at index 1.
  have validPayload (g : .glamsterdam ≤ fork) :
      after.validatePayloadVote g aggregate voted = .ok () := by
    have passed := validatePayloadVote_of_attestationPayloadOutcome (attestation := aggregate)
      g (Store.block_ok_iff.mpr known) index payload
    obtain ⟨range, sameSlot, verified⟩ := Store.validatePayloadVote_ok_iff.mp passed
    exact Store.validatePayloadVote_ok_iff.mpr
      ⟨range, sameSlot, fun one => payloads g (verified one)⟩
  have valid := Store.validateOnAttestation_eq_of_facts
    (attestation := aggregate) currentOk recent checks.slotEpoch (blocks known) before
    validPayload (Store.getCheckpointBlock_of_blocks blocks target) fits
  rw [ite_eq_left past] at valid
  -- Use the prefix ending at the epoch start even if that slot held no block.
  obtain ⟨boundary, boundaryOk, lower, run, keys⟩ :=
    reached.target_run_of_vote (UInt64.le_of_eq aligned) checks.slotEpoch target voteState
      startOk targetHeld
  -- The same target block gives the same post-state in both stores.
  obtain ⟨other, otherHeld, -⟩ := later.reachable.blockStatesFromParents (blocks held)
  have eq : targetBase = other := by
    rcases reached.blockStates_eq_or_collision later targetHeld otherHeld with same |
        ⟨_, ⟨_, _, _⟩, collision⟩
    · exact same
    -- A collision would replace a block that the handler still holds.
    obtain ⟨old, new, different⟩ := Store.findBlockCollision_held collision
    exact absurd (Option.some.inj ((blocks old).symm.trans new)) different
  subst other
  have computed : after.computeCheckpointState config .bls aggregate.data.target = .ok boundary :=
    Store.blockStateAtEpoch_eq_ok_iff.mpr ⟨targetBase, start, otherHeld, startOk, boundaryOk⟩
  obtain ⟨cached, stored, read⟩ := storeTarget_of_computed later computed
  -- The vote state is at the epoch start or at the voted block's slot.
  have upper : state.slot ≤ aggregate.data.slot := by
    rcases lookaheadState_eq_ok_iff.mp advanced with ⟨-, slots⟩ | ⟨-, rfl⟩
    · rw [(processSlots_slot slots).2]
      exact computeStartSlotAtEpoch_le_of_epoch_le firstOk
        (Nat.le_of_eq (congrArg UInt64.toNat checks.slotEpoch))
    · rw [reached.reachable.blockState_slot_eq aligned known found]
      exact before
  have last := epoch_le_of_slot_le (preset := preset) _ _ (UInt64.le_iff_toNat_le.mp upper)
  change (getCurrentEpoch state).toNat ≤ (computeEpochAtSlot preset aggregate.data.slot).toNat
    at last
  change aggregate.data.target.epoch.toNat ≤ (getCurrentEpoch boundary).toNat at lower
  rw [checks.slotEpoch] at lower
  have ordered := UInt64.le_iff_toNat_le.mp run.later
  have fixed := UInt64.le_trans (UInt64.le_iff_toNat_le.mpr lower)
    (getCurrentEpoch_le_activityFixedEpoch boundary)
  -- Carry the committee and signature checks back along this run.
  have checked := checks.checkAttestationCommittees electra index one
  obtain ⟨committees, indexed, indexedOk, signedOk⟩ :=
    run.attestationChecks electra (RunKept.refl boundary) keys (SigningContextKept.refl boundary)
      (by omega) fixed (by omega) (by omega) checks.slotEpoch checked checks.valid
  -- The identical committee shuffle gives the same indices, in the same order.
  have same : getIndexedAttestation state aggregate = .ok indexed := by
    rw [getIndexedAttestation, run.getAttestingIndices_eq (by omega) fixed (by omega)]
    exact indexedOk
  obtain ⟨other, otherOk, validAtVote⟩ := checks.valid
  rw [same, Except.ok.injEq] at otherOk
  subst other
  refine ⟨state, indexed, cached, boundary, voteState, same, validAtVote, stored, read,
    committees, indexedOk, signedOk, ?_⟩
  simp [Store.onAttestation, valid, stored, read, committees, indexedOk, signedOk, bind,
    Except.bind, Except.mapError, pure, Except.pure]

/-- From Electra, a due gossip aggregate passes the wire handler with the same signers. -/
theorem Store.ForwardReachableWith.onAttestation_of_gossip
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The anchor block and its state have the same slot.
    (aligned : anchorBlock.slot = anchorState.slot)
    -- The handlers build the store with the BLS checks and a forward clock.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Gossip accepts the signed aggregate with the BLS checks in this store.
    (accepted : validateAggregateAndProof config .bls seen store statuses signed time = .ok .accept)
    -- The block that the vote names is no later than the vote.
    (notFuture : ∀ voted, store.blocks[signed.message.aggregate.data.beaconBlockRoot]? =
      some voted → voted.slot ≤ signed.message.aggregate.data.slot)
    -- The store clock reads the slot `current`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- The slot of the vote has passed.
    (past : signed.message.aggregate.data.slot < current)
    -- The target epoch is still current or previous.
    (recent : signed.message.aggregate.data.target.epoch = computeEpochAtSlot preset current ∨
      signed.message.aggregate.data.target.epoch =
        saturatingSub (computeEpochAtSlot preset current) 1) :
    -- The handler receives the attestation inside the signed aggregate.
    let aggregate := signed.message.aggregate
    -- Gossip reads the state of the voted block, advanced to the target epoch if needed.
    ∃ state indexed cached boundary, store.blockStateAtEpoch config .bls
        aggregate.data.beaconBlockRoot aggregate.data.target.epoch = .ok state ∧
      -- Gossip reads this indexed attestation there.
      getIndexedAttestation state aggregate = .ok indexed ∧
      -- Gossip validates the indexed attestation under the BLS checks.
      isValidIndexedAttestation config .bls state indexed = .ok true ∧
      -- The handler stores the checkpoint state unless it is already cached.
      store.storeTargetCheckpointState config .bls aggregate.data.target = .ok cached ∧
      -- It reads the state of the target checkpoint.
      cached.checkpointState aggregate.data.target = .ok boundary ∧
      -- The committee check passes there.
      checkAttestationCommittees boundary aggregate = .ok () ∧
      -- The handler reads the same indexed attestation as gossip.
      getIndexedAttestation boundary aggregate = .ok indexed ∧
      -- The signature check passes there.
      isValidIndexedAttestation config .bls boundary indexed = .ok true ∧
      -- The wire handler applies the latest message rule to exactly those indices.
      store.onAttestation config .bls aggregate false =
        .ok (cached.updateLatestMessages indexed.attestingIndices.data.toList aggregate) :=
  onAttestation_of_gossip_of_blocks electra aligned reached reached (fun h => h) (fun _ h => h)
    ring accepted notFuture currentOk past recent

namespace Models.Network

/-- A due aggregate passes the wire handler at a later event of the node that accepted it. -/
theorem Execution.onAttestation_of_gossip_of_le {ν κ : Type*} [DecidableEq ν]
    -- The node runs fork choice with BLS checks throughout the execution.
    {sources : BlockSources preset fork} {signers : Message preset fork → Set (ν × κ)}
    {sends : ν → ℕ → Set (Message preset fork) → Store preset fork → Message preset fork → Prop}
    {J : Set ν} (e : Execution (forkChoice config .bls sources signers sends) J)
    -- The node checks gossip after n events and runs the handler after k events.
    {u : ν} {n k : ℕ} (later : n ≤ k)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The anchor block and its state have the same slot.
    (aligned : anchorBlock.slot = anchorState.slot)
    -- The handlers built the gossip store from this anchor with BLS checks and a forward clock.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock
      ((e.world n).state u))
    -- The ring of mixes is longer than the minimum lookahead plus one epoch.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Gossip accepts the aggregate at the earlier event.
    (accepted : validateAggregateAndProof config .bls seen ((e.world n).state u) statuses signed
      time = .ok .accept)
    -- The block that the vote names is no later than the vote.
    (notFuture : ∀ voted,
      ((e.world n).state u).blocks[signed.message.aggregate.data.beaconBlockRoot]? = some voted →
        voted.slot ≤ signed.message.aggregate.data.slot)
    -- The later store clock reads the slot `current`.
    {current : Slot} (currentOk : ((e.world k).state u).getCurrentSlot config = .ok current)
    -- The slot of the vote has passed.
    (past : signed.message.aggregate.data.slot < current)
    -- The target epoch is still current or previous.
    (recent : signed.message.aggregate.data.target.epoch = computeEpochAtSlot preset current ∨
      signed.message.aggregate.data.target.epoch =
        saturatingSub (computeEpochAtSlot preset current) 1) :
    -- The handler receives the attestation inside the signed aggregate.
    let aggregate := signed.message.aggregate
    -- Gossip reads the state of the voted block, advanced to the target epoch if needed.
    ∃ state indexed cached boundary, ((e.world n).state u).blockStateAtEpoch config .bls
        aggregate.data.beaconBlockRoot aggregate.data.target.epoch = .ok state ∧
      -- Gossip reads this indexed attestation there.
      getIndexedAttestation state aggregate = .ok indexed ∧
      -- Gossip validates the indexed attestation under the BLS checks.
      isValidIndexedAttestation config .bls state indexed = .ok true ∧
      -- The handler stores the checkpoint state unless it is already cached.
      ((e.world k).state u).storeTargetCheckpointState config .bls aggregate.data.target =
        .ok cached ∧
      -- It reads the state of the target checkpoint.
      cached.checkpointState aggregate.data.target = .ok boundary ∧
      -- The committee check passes there.
      checkAttestationCommittees boundary aggregate = .ok () ∧
      -- The handler reads the same indexed attestation as gossip.
      getIndexedAttestation boundary aggregate = .ok indexed ∧
      -- The signature check passes there.
      isValidIndexedAttestation config .bls boundary indexed = .ok true ∧
      -- The wire handler applies the latest message rule to exactly those indices.
      ((e.world k).state u).onAttestation config .bls aggregate false =
        .ok (cached.updateLatestMessages indexed.attestingIndices.data.toList aggregate) := by
  -- Only moves of this node can change its store.
  have forward : Store.ForwardReachableWith config .bls anchorState anchorBlock
      ((e.world k).state u) := by
    clear currentOk
    induction k, later using Nat.le_induction with
    | base => exact reached
    | succ k _ ih =>
      rcases e.state_succ k u with same | ⟨_, moved⟩
      · exact same ▸ ih
      · exact Handles.forwardReachableWith moved ih
  exact onAttestation_of_gossip_of_blocks electra aligned reached forward
    (fun h => e.blocks_of_le later h) (fun _ h => e.isPayloadVerified_of_le later h)
    ring accepted notFuture currentOk past recent

end Models.Network

end EthLib.Consensus
