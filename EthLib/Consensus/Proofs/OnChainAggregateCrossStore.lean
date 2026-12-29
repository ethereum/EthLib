module

public import EthLib.Consensus.Proofs.OnChainAggregateStore
public import EthLib.Serialization.Proofs.Ssz.Typed.Root
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.ForkChoice.BlockStates

/-!
# Proofs: cross-store on-chain aggregate checks

Two handler-reachable stores agree at any shared block root, or yield a SHA-256 collision.

Gossip-accepted aggregates from other reachable stores pass on-chain checks here, or collide.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Cryptography.Bls
open EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork}

private theorem blockStateAtEpoch_congr {first second : Store preset fork} {root : Root}
    (same : first.blockStates[root]? = second.blockStates[root]?)
    (config : Config) (checks : SignatureChecks) (epoch : Epoch) :
    first.blockStateAtEpoch config checks root epoch =
      second.blockStateAtEpoch config checks root epoch := by
  unfold Store.blockStateAtEpoch Store.blockState
  rw [same]

variable [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
  [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
  [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
  [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
  [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)]
  [NeZero preset.PTC_SIZE.toNat] [NeZero (2 * preset.SLOTS_PER_EPOCH.toNat)]
  [NeZero ((preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)]
  [NeZero preset.MAX_COMMITTEES_PER_SLOT.toNat]

/-- Two reachable stores agree on the block and state at a shared root, or yield a collision. -/
theorem Store.Reachable.blockStateAtEpoch_eq_or_collision
    {firstConfig secondConfig : Config}
    {firstAnchor secondAnchor : BeaconState preset fork}
    {firstAnchorBlock secondAnchorBlock : BeaconBlock preset fork}
    {first second : Store preset fork}
    -- The first store is reachable from its anchor by the fork-choice handlers.
    (firstReachable : Store.Reachable firstConfig firstAnchor firstAnchorBlock first)
    -- The second store is reachable from its anchor by the fork-choice handlers.
    (secondReachable : Store.Reachable secondConfig secondAnchor secondAnchorBlock second)
    {root : Root} {left right : BeaconState preset fork}
    -- The first store holds `left` at `root`.
    (leftHeld : first.blockStates[root]? = some left)
    -- The second store holds `right` at `root`.
    (rightHeld : second.blockStates[root]? = some right) :
    -- Either both stores agree on the block, state, and every epoch-advanced state at `root`.
    (first.blocks[root]? = second.blocks[root]? ∧ left = right ∧
      ∀ (config : Config) (checks : SignatureChecks) (epoch : Epoch),
        first.blockStateAtEpoch config checks root epoch =
          second.blockStateAtEpoch config checks root epoch) ∨
    -- Or their block or state SSZ trees yield a SHA-256 message collision.
    ∃ leftTree rightTree x y,
      ((∃ leftBlock rightBlock : BeaconBlock preset fork,
          first.blocks[root]? = some leftBlock ∧
          second.blocks[root]? = some rightBlock ∧
          valueTree (SszType.desc (BeaconBlock preset fork)) (SszType.toValue leftBlock) =
            .ok leftTree ∧
          valueTree (SszType.desc (BeaconBlock preset fork)) (SszType.toValue rightBlock) =
            .ok rightTree) ∨
        (valueTree (SszType.desc (BeaconState preset fork)) (SszType.toValue left) =
            .ok leftTree ∧
          valueTree (SszType.desc (BeaconState preset fork)) (SszType.toValue right) =
            .ok rightTree)) ∧
      findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
      x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧ MessageCollision x y := by
  obtain ⟨leftBlock, leftKnown⟩ := firstReachable.known_of_blockState leftHeld
  obtain ⟨rightBlock, rightKnown⟩ := secondReachable.known_of_blockState rightHeld
  have leftRoot := firstReachable.root leftKnown
  have rightRoot := secondReachable.root rightKnown
  rcases SszType.hashTreeRoot_binding (SszType.sized_of_hashTreeRoot leftRoot)
      (SszType.sized_of_hashTreeRoot rightRoot) leftRoot rightRoot with
    sameBlock | ⟨leftTree, rightTree, leftOk, rightOk, x, y, collision⟩
  · subst sameBlock
    have leftStateRoot := firstReachable.blockState_root leftKnown leftHeld
    have rightStateRoot := secondReachable.blockState_root rightKnown rightHeld
    rcases SszType.hashTreeRoot_binding (SszType.sized_of_hashTreeRoot leftStateRoot)
        (SszType.sized_of_hashTreeRoot rightStateRoot) leftStateRoot rightStateRoot with
      sameState | ⟨leftTree, rightTree, leftOk, rightOk, x, y, collision⟩
    · subst sameState
      exact .inl ⟨leftKnown.trans rightKnown.symm, rfl,
        blockStateAtEpoch_congr (leftHeld.trans rightHeld.symm)⟩
    · exact .inr ⟨leftTree, rightTree, x, y, .inr ⟨leftOk, rightOk⟩, collision⟩
  · exact .inr ⟨leftTree, rightTree, x, y,
      .inl ⟨leftBlock, rightBlock, leftKnown, rightKnown, leftOk, rightOk⟩, collision⟩

/-- Aggregates accepted at other reachable stores pass on-chain checks here, or a hash collides. -/
theorem Store.Reachable.onChainAggregate_checks_of_gossip_cross_store
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {config : Config} {anchorState state : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    {signedAggregates : List (SignedAggregateAndProof preset fork)}
    {data : AttestationData} {attestation : Attestation preset fork}
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {voteNode parentNode ancestor parentAncestor : ForkChoiceNode} {voteSlot parentSlotWalk : Slot}
    {common parent advanced input proposersDone first block : BeaconState preset fork}
    {inclusion : BeaconBlock preset fork} {parentSlot : Slot}
    {earlier : List (Attestation preset fork)}
    -- All signed aggregates share one attestation data.
    (sameData : ∀ signed ∈ signedAggregates, signed.message.aggregate.data = data)
    -- Each aggregate is accepted on gossip at some handler-reachable store with its own anchor.
    (accepted : ∀ signed ∈ signedAggregates,
      ∃ (gossipConfig : Config) (gossipAnchor : BeaconState preset fork)
        (gossipAnchorBlock : BeaconBlock preset fork) (seen : Seen)
        (gossipStore : Store preset fork) (statuses : PayloadStatuses) (currentTimeMs : UInt64),
        Store.Reachable gossipConfig gossipAnchor gossipAnchorBlock gossipStore ∧
        validateAggregateAndProof config .bls seen gossipStore statuses signed currentTimeMs =
          .ok .accept)
    -- The preset allows under `2^24` committees in an epoch.
    (small : (max 1 preset.MAX_COMMITTEES_PER_SLOT).toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 24)
    -- The preset shuffles with at least one round.
    (shuffles : preset.SHUFFLE_ROUND_COUNT ≠ 0)
    -- Their committees are pairwise distinct.
    (distinct : ((signedAggregates.map (·.message.aggregate)).flatMap fun aggregate =>
        getCommitteeIndices (aggregate.committeeBits electra)).Nodup)
    -- The aggregates join into `attestation`.
    (joined : computeOnChainAggregate electra (signedAggregates.map (·.message.aggregate)) =
      .ok (some attestation))
    -- The anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The including store is reachable from its own anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The including store reads `state` for the vote.
    (voteState : store.blockStateAtEpoch config .bls data.beaconBlockRoot data.target.epoch =
      .ok state)
    -- The node `voteNode` is the voted block.
    (voteRoot : voteNode.root = data.beaconBlockRoot)
    -- The walk back from `voteNode` to `voteSlot` ends at `ancestor`.
    (voteWalk : store.getAncestor voteNode voteSlot = .ok ancestor)
    -- The node `parentNode` is the including block's parent.
    (parentRoot : parentNode.root = inclusion.parentRoot)
    -- The walk back from `parentNode` to `parentSlotWalk` ends at `parentAncestor`.
    (parentWalk : store.getAncestor parentNode parentSlotWalk = .ok parentAncestor)
    -- The two walks meet at one block.
    (sameAncestor : parentAncestor.root = ancestor.root)
    -- The store holds `common` at the meeting block.
    (commonFound : store.blockStates[ancestor.root]? = some common)
    -- The store holds `parent` at the including block's parent.
    (parentHeld : store.blockStates[inclusion.parentRoot]? = some parent)
    -- Advancing slots to the including block's slot takes `parent` to `advanced`.
    (slotsOk : processSlots config checks parent inclusion.slot = .ok advanced)
    -- Block operations start at `input` from `advanced`.
    (started : OperationsInput config checks engine advanced inclusion input)
    -- Proposer slashings take `input` to `proposersDone`.
    (proposers : inclusion.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- Attester slashings take `proposersDone` to `first`.
    (slashings : inclusion.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    -- Earlier attestations take `first` to `block`.
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first = .ok block)
    -- The target epoch lies within the seed lookahead of `common`.
    (final : data.target.epoch.toNat ≤
      (getCurrentEpoch common).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The preset fixes activity at least as far ahead as the seed lookahead.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The vote state still holds the RANDAO mix for the target epoch.
    (voteInRing : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The including block state still holds the RANDAO mix for the target epoch.
    (blockInRing : (getCurrentEpoch block).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      data.target.epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- Either the on-chain aggregate passes both committee and indexed-attestation checks.
    (checkAttestationCommittees block attestation = .ok () ∧
      ∃ indexed, getIndexedAttestation block attestation = .ok indexed ∧
        isValidIndexedAttestation config .bls block indexed = .ok true) ∨
    -- Or some gossip store and the including store yield a SHA-256 message collision.
    ∃ gossipStore : Store preset fork, ∃ leftTree rightTree x y,
      ((∃ leftBlock rightBlock : BeaconBlock preset fork,
          store.blocks[data.beaconBlockRoot]? = some leftBlock ∧
          gossipStore.blocks[data.beaconBlockRoot]? = some rightBlock ∧
          valueTree (SszType.desc (BeaconBlock preset fork)) (SszType.toValue leftBlock) =
            .ok leftTree ∧
          valueTree (SszType.desc (BeaconBlock preset fork)) (SszType.toValue rightBlock) =
            .ok rightTree) ∨
        (∃ leftState rightState : BeaconState preset fork,
          store.blockStates[data.beaconBlockRoot]? = some leftState ∧
          gossipStore.blockStates[data.beaconBlockRoot]? = some rightState ∧
          valueTree (SszType.desc (BeaconState preset fork)) (SszType.toValue leftState) =
            .ok leftTree ∧
          valueTree (SszType.desc (BeaconState preset fork)) (SszType.toValue rightState) =
            .ok rightTree)) ∧
      findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
      x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧ MessageCollision x y := by
  by_cases hcol : ∃ gossipStore : Store preset fork, ∃ leftTree rightTree x y,
      ((∃ leftBlock rightBlock : BeaconBlock preset fork,
          store.blocks[data.beaconBlockRoot]? = some leftBlock ∧
          gossipStore.blocks[data.beaconBlockRoot]? = some rightBlock ∧
          valueTree (SszType.desc (BeaconBlock preset fork)) (SszType.toValue leftBlock) =
            .ok leftTree ∧
          valueTree (SszType.desc (BeaconBlock preset fork)) (SszType.toValue rightBlock) =
            .ok rightTree) ∨
        (∃ leftState rightState : BeaconState preset fork,
          store.blockStates[data.beaconBlockRoot]? = some leftState ∧
          gossipStore.blockStates[data.beaconBlockRoot]? = some rightState ∧
          valueTree (SszType.desc (BeaconState preset fork)) (SszType.toValue leftState) =
            .ok leftTree ∧
          valueTree (SszType.desc (BeaconState preset fork)) (SszType.toValue rightState) =
            .ok rightTree)) ∧
      findMessageCollision leftTree.messages rightTree.messages = some (x, y) ∧
      x ∈ leftTree.messages ∧ y ∈ rightTree.messages ∧ MessageCollision x y
  · exact .inr hcol
  · refine .inl (Store.Reachable.onChainAggregate_checks_of_gossip_of_ancestor electra sameData
      (fun signed hmem => ?_) small shuffles distinct joined anchorSlot reachable voteState
      voteRoot voteWalk parentRoot parentWalk sameAncestor commonFound parentHeld slotsOk started
      proposers slashings attested final lookahead voteInRing blockInRing)
    obtain ⟨gossipConfig, gossipAnchor, gossipAnchorBlock, seen, gossipStore, statuses,
      currentTimeMs, gossipReachable, hacc⟩ := accepted signed hmem
    obtain ⟨_, _, _, inCommittee⟩ :=
      (validateAggregateAndProof_eq_accept_iff_of_electra electra).mp hacc
    obtain ⟨_, otherOk, -⟩ := AggregateChecksPass.of_accept inCommittee
    rw [sameData signed hmem] at otherOk
    obtain ⟨leftState, _, leftHeld, -⟩ := Store.blockStateAtEpoch_eq_ok_iff.mp voteState
    obtain ⟨rightState, _, rightHeld, -⟩ := Store.blockStateAtEpoch_eq_ok_iff.mp otherOk
    rcases Store.Reachable.blockStateAtEpoch_eq_or_collision reachable gossipReachable
        leftHeld rightHeld with same | ⟨leftTree, rightTree, x, y, trees, col⟩
    · exact ⟨seen, gossipStore, statuses, currentTimeMs, hacc,
        (same.2.2 config .bls data.target.epoch).symm.trans voteState⟩
    · exfalso
      apply hcol
      refine ⟨gossipStore, leftTree, rightTree, x, y, ?_, col⟩
      rcases trees with blocks | states
      · exact .inl blocks
      · exact .inr ⟨leftState, rightState, leftHeld, rightHeld, states⟩

end EthLib.Consensus
