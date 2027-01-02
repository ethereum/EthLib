module

public import EthLib.Consensus.Proofs.BeaconApi.ChainEvents
public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.Handlers
import EthLib.Consensus.Proofs.ForkChoice.DependentRoot
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: attester dependent roots from head events

The [attester API] compares a duty answer with a dependent root field of a [head event].

One comparison covers all votes with the same target, even when they arrive later.

[attester API]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/validator/duties/attester.yaml#L10-L21
[head event]: https://github.com/ethereum/beacon-APIs/blob/0145e001d497de23313ea9263469f43077067afd/apis/eventstream/index.yaml
-/

@[expose] public section

open EthLib.Base EthLib.Consensus EthLib.Consensus.BeaconApi

namespace EthLib.Consensus.BeaconApi

variable {preset : Preset} {fork : Fork} {config : Config}
  {optimistic : OptimisticStore preset fork} {before after : Store preset fork}
  {genesisRoot : Root} {events : List ChainEvent} {event : HeadEvent}

/-- The new store produced each head event in the list. -/
private theorem emitted_head
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    (listed : .head event ∈ events) :
    ∃ previous head, headEvent config after optimistic genesisRoot previous head = .ok event := by
  unfold chainEvents at made
  simp only [bind_ok_iff] at made
  obtain ⟨_, -, new, -, block, -, run⟩ := made
  refine ⟨block.slot, new, ?_⟩
  -- Neither the reorganization nor the finalization step adds another head event.
  repeat' first | obtain ⟨_, _, run⟩ := bind_ok_iff.mp run | split at run
  all_goals
    cases run
    simp at listed
  all_goals
    subst event
    assumption

/-- The head event takes both dependent roots from the stored state of its block. -/
private theorem event_reads
    -- The event stream succeeds.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- One of the emitted events is `event`.
    (listed : .head event ∈ events) :
    -- The new store holds the state of the head block, from which both roots are read.
    ∃ state : BeaconState preset fork, after.blockStates[event.block]? = some state ∧
      dependentRoot state 1 (computeEpochAtSlot preset event.slot) genesisRoot =
        .ok event.currentEpochDependentRoot ∧
      dependentRoot state 0 (computeEpochAtSlot preset event.slot) genesisRoot =
        .ok event.nextEpochDependentRoot := by
  obtain ⟨_, _, emitted⟩ := emitted_head made listed
  unfold headEvent at emitted
  obtain ⟨_, -, emitted⟩ := bind_ok_iff.mp emitted
  obtain ⟨state, stored, emitted⟩ := bind_ok_iff.mp emitted
  obtain ⟨_, read, emitted⟩ := bind_ok_iff.mp emitted
  obtain ⟨_, readNext, emitted⟩ := bind_ok_iff.mp emitted
  cases emitted
  exact ⟨state, Store.blockState_ok_iff.mp (mapError_ok_iff.mp stored),
    mapError_ok_iff.mp read, mapError_ok_iff.mp readNext⟩

/-- The event and the shuffling read the same slot when their lookahead epochs agree. -/
private theorem shufflingSlot_of_dependentRoot {state : BeaconState preset fork}
    {anchor : Slot} {epoch headEpoch : Epoch} {offset : Nat} {dependent : Root}
    -- The shuffling uses one epoch of lookahead.
    (lag : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The anchor precedes the start of the lookahead.
    (history : anchor.toNat < (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat)
    -- The event offset aligns the head epoch with the duty epoch.
    (aligned : headEpoch.toNat + 1 = epoch.toNat + offset)
    -- The state reads `dependent` for the event field.
    (read : dependentRoot state offset headEpoch genesisRoot = .ok dependent) :
    -- The shuffling slot exists at or after `anchor` and reads `dependent`.
    ∃ slot, computeShufflingDependentSlot preset epoch = .ok slot ∧
      anchor ≤ slot ∧ getBlockRootAtSlot state slot = .ok dependent := by
  have late : 1 < epoch.toNat :=
    Nat.lt_of_sub_pos (Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) history))
  have fits : offset ≤ headEpoch.toNat := by omega
  have cast := Uint64.toNat_toUInt64 (Nat.lt_of_le_of_lt fits headEpoch.toNat_lt)
  have le : offset.toUInt64 ≤ headEpoch := UInt64.le_iff_toNat_le.mpr (by rwa [cast])
  have same : headEpoch - offset.toUInt64 =
      Uint64.saturatingSub epoch preset.MIN_SEED_LOOKAHEAD := by
    rw [← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ le, cast, Uint64.toNat_saturatingSub,
      lag, UInt64.toNat_one]
    omega
  simp only [dependentRoot, Nat.not_lt.mpr fits, ↓reduceIte, same] at read
  obtain ⟨start, started, read⟩ := bind_ok_iff.mp read
  have computed := mapError_ok_iff.mp started
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp computed).2
  rw [Uint64.toNat_saturatingSub, lag, UInt64.toNat_one] at startNat
  have afterAnchor : anchor.toNat < start.toNat := startNat ▸ history
  have positive : 1 ≤ start :=
    UInt64.le_iff_toNat_le.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) afterAnchor)
  have nonzero := UInt64.pos_iff_ne_zero.mp (UInt64.lt_of_lt_of_le (by decide) positive)
  rw [ite_eq_right nonzero] at read
  refine ⟨start - 1, ?_, ?_, mapError_ok_iff.mp read⟩
  · have eq : Uint64.saturatingSub start 1 = start - 1 := by
      rw [← UInt64.toNat_inj, Uint64.toNat_saturatingSub, UInt64.toNat_sub_of_le _ _ positive]
    exact bind_ok_iff.mpr ⟨start, computed, congrArg Except.ok eq⟩
  · rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ positive, UInt64.toNat_one]
    exact Nat.le_sub_one_of_lt afterAnchor

/-- Internal helper returning both the shuffling dependent root and its slot. -/
private theorem chainEvents_getShufflingDependentRoot_and_slot
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {epoch : Epoch} {dependent : Root}
    -- The handlers built the new store from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock after)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state precedes the lookahead.
    (history : anchorState.slot.toNat < (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat)
    -- All held blocks have nonzero state roots.
    (nonzero : ∀ (root : Root) (block : BeaconBlock preset fork),
      after.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0)
    -- The shuffling uses one epoch of lookahead.
    (lag : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The event stream succeeds.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- One of the emitted events names a head.
    (listed : .head event ∈ events)
    -- Choose the field for the head epoch or the next epoch.
    (field : (computeEpochAtSlot preset event.slot = epoch ∧
        dependent = event.currentEpochDependentRoot) ∨
      ((computeEpochAtSlot preset event.slot).toNat + 1 = epoch.toNat ∧
        dependent = event.nextEpochDependentRoot)) :
    -- The store recovers `dependent` and its shuffling slot lies at or after the anchor.
    after.getShufflingDependentRoot event.block epoch = .ok dependent ∧
      ∃ slot, computeShufflingDependentSlot preset epoch = .ok slot ∧ anchorState.slot ≤ slot := by
  obtain ⟨state, stored, current, next⟩ := event_reads made listed
  have root : ∃ slot, computeShufflingDependentSlot preset epoch = .ok slot ∧
      anchorState.slot ≤ slot ∧ getBlockRootAtSlot state slot = .ok dependent := by
    rcases field with ⟨same, rfl⟩ | ⟨succ, rfl⟩
    · exact shufflingSlot_of_dependentRoot lag history (by rw [same]) current
    · exact shufflingSlot_of_dependentRoot lag history succ next
  obtain ⟨slot, computed, above, read⟩ := root
  have walk := reached.blockState_history_ancestor anchorSlot nonzero stored read above .pending
  exact ⟨bind_ok_iff.mpr ⟨slot, mapError_ok_iff.mpr computed, walk⟩, slot, computed, above⟩

/-- Fork choice recovers the chosen attester root from the head block named in the event. -/
theorem chainEvents_getShufflingDependentRoot
    -- The anchor, the duty epoch and its dependent root.
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {epoch : Epoch} {dependent : Root}
    -- The handlers built the new store from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock after)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state precedes the lookahead, so the chosen field comes from state history.
    (history : anchorState.slot.toNat < (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat)
    -- All held blocks have nonzero state roots.
    (nonzero : ∀ (root : Root) (block : BeaconBlock preset fork),
      after.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0)
    -- The shuffling uses one epoch of lookahead.
    (lag : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The event stream succeeds.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- One of the emitted events names a head.
    (listed : .head event ∈ events)
    -- Choose the field for the head epoch or the next epoch, with no wraparound.
    (field : (computeEpochAtSlot preset event.slot = epoch ∧
        dependent = event.currentEpochDependentRoot) ∨
      ((computeEpochAtSlot preset event.slot).toNat + 1 = epoch.toNat ∧
        dependent = event.nextEpochDependentRoot)) :
    -- The store finds that field on the branch of the head.
    after.getShufflingDependentRoot event.block epoch = .ok dependent :=
  (chainEvents_getShufflingDependentRoot_and_slot reached anchorSlot history nonzero lag made
    listed field).1

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- A held block above the anchor has a parent, even when the anchor's parent is known. -/
private theorem parent_above
    (reached : Store.Reachable config anchorState anchorBlock after)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {root : Root} {block : BeaconBlock preset fork}
    (held : after.blocks[root]? = some block) (above : anchorState.slot < block.slot) :
    ∃ parent, after.blocks[block.parentRoot]? = some parent ∧ parent.slot < block.slot :=
  reached.parent_of_ne_anchor anchorSlot held fun same =>
    UInt64.not_lt.mpr anchorSlot (same ▸ above)

/-- The walk to any slot at or above the anchor state succeeds on each held branch. -/
private theorem walk_to_boundary
    (reached : Store.Reachable config anchorState anchorBlock after)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {node : ForkChoiceNode} {block : BeaconBlock preset fork} {slot : Slot}
    (held : after.blocks[node.root]? = some block) (above : anchorState.slot ≤ slot) :
    ∃ checkpoint, after.getAncestor node slot = .ok checkpoint := by
  generalize size : block.slot.toNat = n
  induction n using Nat.strongRecOn generalizing block node with
  | ind n ih =>
    by_cases le : block.slot ≤ slot
    · exact ⟨node, Store.getAncestor_of_le held le⟩
    obtain ⟨parent, found, lower⟩ :=
      parent_above reached anchorSlot held (UInt64.lt_of_le_of_lt above (UInt64.not_le.mp le))
    rw [Store.getAncestor_step held le found lower]
    exact ih _ (size ▸ UInt64.lt_iff_toNat_lt.mp lower) found rfl

/-- The last block before the boundary is the checkpoint unless that slot holds a block. -/
private theorem walk_before_boundary
    -- The handlers built the store from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock after)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {node checkpoint : ForkChoiceNode} {start slot : Slot} {block : BeaconBlock preset fork}
    -- The ancestor walk finds the checkpoint at `start`.
    (walk : after.getAncestor node start = .ok checkpoint)
    -- The store holds the checkpoint block at or before `start`.
    (held : after.blocks[checkpoint.root]? = some block) (le : block.slot ≤ start)
    -- The slot just before `start` is at or after the anchor.
    (above : anchorState.slot ≤ slot) (adjacent : start.toNat = slot.toNat + 1) :
    -- The walk stops one block earlier only when `block` occupies `start`.
    (·.root) <$> after.getAncestor node slot =
      .ok (if block.slot = start then block.parentRoot else checkpoint.root) := by
  have lt : slot < start := UInt64.lt_iff_toNat_lt.mpr (by omega)
  rw [Store.getAncestor_trans (UInt64.le_of_lt lt) walk]
  split
  · rename_i same
    have high : slot < block.slot := by rwa [same]
    obtain ⟨parent, found, lower⟩ :=
      parent_above reached anchorSlot held (UInt64.lt_of_le_of_lt above high)
    have below : parent.slot ≤ slot := by
      rw [UInt64.le_iff_toNat_le]
      rw [same, UInt64.lt_iff_toNat_lt] at lower
      omega
    rw [Store.getAncestor_step held (UInt64.not_le.mpr high) found lower,
      Store.getAncestor_of_le found below]
    rfl
  · rename_i earlier
    have below : block.slot ≤ slot := by
      rw [UInt64.le_iff_toNat_le]
      rw [UInt64.le_iff_toNat_le] at le
      rw [← UInt64.toNat_inj] at earlier
      omega
    rw [Store.getAncestor_of_le held below]
    rfl

/-- The previous checkpoint and its parent decide which votes share a dependent root. -/
private theorem target_test {epoch : Epoch} {slot : Slot} {voted target dependent : Root}
    -- The handlers built the store from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock after)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The preceding epoch starts after the anchor state.
    (history : anchorState.slot.toNat < (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat)
    -- The shuffling uses one epoch of lookahead.
    (lag : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The shuffling dependent slot is `slot`.
    (computed : computeShufflingDependentSlot preset epoch = .ok slot)
    -- The walk stops at or above the anchor.
    (above : anchorState.slot ≤ slot)
    -- The voted branch gives `target` at `epoch`.
    (vote : after.getCheckpointBlock voted epoch = .ok target) :
    -- The preceding checkpoint and its block decide the dependent root for any later store.
    ∃ start previous block,
      computeStartSlotAtEpoch preset (epoch - 1) = .ok start ∧
      after.getCheckpointBlock target (epoch - 1) = .ok previous ∧
      after.blocks[previous]? = some block ∧
      ∀ later : Store preset fork,
        (∀ {r : Root} {b : BeaconBlock preset fork},
          after.blocks[r]? = some b → later.blocks[r]? = some b) →
        ∀ root, later.getCheckpointBlock root epoch = .ok target →
          (later.getShufflingDependentRoot root epoch = .ok dependent ↔
            (if block.slot = start then block.parentRoot else previous) = dependent) := by
  have late : 1 < epoch.toNat :=
    Nat.lt_of_sub_pos (Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) history))
  have pos : 1 ≤ epoch := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt late)
  have back : (epoch - 1).toNat = epoch.toNat - 1 := UInt64.toNat_sub_of_le _ _ pos
  have lagged : Uint64.saturatingSub epoch preset.MIN_SEED_LOOKAHEAD = epoch - 1 := by
    rw [← UInt64.toNat_inj, lag, Uint64.toNat_saturatingSub, back, UInt64.toNat_one]
  obtain ⟨start, startOk, sub⟩ := bind_ok_iff.mp computed
  rw [computeShufflingLookaheadStartSlot, lagged] at startOk
  have adjacent : start.toNat = slot.toNat + 1 := by
    have nat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    rw [back] at nat
    have eq : Uint64.saturatingSub start 1 = slot := Except.ok.inj sub
    rw [← eq, Uint64.toNat_saturatingSub, UInt64.toNat_one]
    omega
  obtain ⟨_, tip, -, walked, same⟩ := Store.getCheckpointBlock_walk_root vote
  obtain ⟨_, found, -⟩ := Store.getAncestor_le walked
  rw [same] at found
  have atStart : anchorState.slot ≤ start := by
    rw [UInt64.le_iff_toNat_le] at above ⊢
    omega
  obtain ⟨checkpoint, walk⟩ :=
    walk_to_boundary reached anchorSlot (node := { root := target }) found atStart
  obtain ⟨block, held, le⟩ := Store.getAncestor_le walk
  have previous : after.getCheckpointBlock target (epoch - 1) = .ok checkpoint.root := by
    exact bind_ok_iff.mpr ⟨start, mapError_ok_iff.mpr startOk, bind_ok_iff.mpr ⟨_, walk, rfl⟩⟩
  refine ⟨start, checkpoint.root, block, startOk, previous, held, ?_⟩
  have read := walk_before_boundary reached anchorSlot walk held le above adjacent
  obtain ⟨ancestor, reachedSlot, expected⟩ := map_ok_iff.mp read
  intro later kept root other
  have replay := Store.getAncestor_of_blocks (after := later) kept reachedSlot
  obtain ⟨boundary, high, ok, toTarget, sameTarget⟩ := Store.getCheckpointBlock_walk_root other
  have lower : slot ≤ boundary := by
    have earlier := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat (Nat.sub_le epoch.toNat 1)
    have nat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    rw [back] at nat
    rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp ok).2]
    omega
  have value : later.getShufflingDependentRoot root epoch =
      (·.root) <$> later.getAncestor { root } slot := by
    simp only [Store.getShufflingDependentRoot, computed, Except.mapError, bind, Except.bind]
    rfl
  rw [value, Store.getAncestor_trans lower toTarget, Store.getAncestor_root high .pending,
    sameTarget, replay]
  change Except.ok (ε := ForkChoiceError) ancestor.root = .ok dependent ↔ _
  rw [Except.ok.injEq, expected]

/-- One checkpoint comparison decides when votes with the same target match a head event. -/
theorem chainEvents_attester_target
    -- The store when a vote arrives need not be the store at the event.
    {voting : Store preset fork}
    -- An attestation and the root to compare for its epoch.
    {attestation : Attestation preset fork} {isFromBlock : Bool}
    {epoch : Epoch} {dependent : Root}
    -- The handlers built the new store from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock after)
    -- The store that checks the vote has the same anchor.
    (checked : Store.Reachable config anchorState anchorBlock voting)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state precedes the lookahead, so the chosen field comes from state history.
    (history : anchorState.slot.toNat < (epoch.toNat - 1) * preset.SLOTS_PER_EPOCH.toNat)
    -- The blocks held at the event have nonzero state roots.
    (nonzero : ∀ (root : Root) (block : BeaconBlock preset fork),
      after.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0)
    -- The shuffling uses one epoch of lookahead.
    (lag : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The event stream succeeds.
    (made : chainEvents config optimistic genesisRoot before after = .ok events)
    -- One of the emitted events names a head.
    (listed : .head event ∈ events)
    -- Choose the field for the head epoch or the next epoch, with no wraparound.
    (field : (computeEpochAtSlot preset event.slot = epoch ∧
        dependent = event.currentEpochDependentRoot) ∨
      ((computeEpochAtSlot preset event.slot).toNat + 1 = epoch.toNat ∧
        dependent = event.nextEpochDependentRoot))
    -- The store checked this vote against its target.
    (valid : voting.validateOnAttestation config attestation isFromBlock = .ok ())
    -- The target epoch is the one for which the client chose the field.
    (duty : attestation.data.target.epoch = epoch) :
    -- The target gives a checkpoint block for the preceding epoch.
    ∃ start previous block,
      computeStartSlotAtEpoch preset (epoch - 1) = .ok start ∧
      voting.getCheckpointBlock attestation.data.target.root (epoch - 1) = .ok previous ∧
      voting.blocks[previous]? = some block ∧
      -- The comparison still applies as the voting store admits new blocks.
      ∀ later : Store preset fork,
        (∀ {r : Root} {b : BeaconBlock preset fork},
          voting.blocks[r]? = some b → later.blocks[r]? = some b) →
        -- A later vote may name a new block with the same target.
        ∀ root, later.getCheckpointBlock root epoch = .ok attestation.data.target.root →
          (later.getShufflingDependentRoot root epoch = .ok dependent ↔
            -- Only a block in the first slot makes us take its parent.
            (if block.slot = start then block.parentRoot else previous) = dependent) := by
  obtain ⟨_, slot, computed, above⟩ :=
    chainEvents_getShufflingDependentRoot_and_slot reached anchorSlot history nonzero lag made
      listed field
  have vote := (Store.validateOnAttestation_ok valid).2.2.1
  rw [duty] at vote
  exact target_test checked anchorSlot history lag computed above vote

end EthLib.Consensus.BeaconApi
