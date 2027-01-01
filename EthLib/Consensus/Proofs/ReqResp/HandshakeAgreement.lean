module

public import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
public import EthLib.Consensus.Proofs.ForkChoice.SharedAncestry
public import EthLib.Consensus.Proofs.ReqResp.Handshake
import EthLib.Consensus.Proofs.Preset

/-!
# Proofs: status handshake agreement across independent anchors

Take two fork choice stores reached from their own anchors on the same fork.

Under conditions on the anchors, they keep each other iff fork digests and finalized chains agree.

This can fail only if the two stores hold different blocks under one root.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Handshake

open EthLib.Base EthLib.Consensus

variable {preset : Preset} {fork : Fork} {config : Config}
  {state : BeaconState preset fork} {anchor : BeaconBlock preset fork} {store : Store preset fork}

/-- A block at or before the epoch start is no later than the state. -/
private theorem anchor_le_state (early : anchor.slot.toNat ≤ currentEpochStart state) :
    anchor.slot ≤ state.slot := by
  refine UInt64.le_iff_toNat_le.mpr (Nat.le_trans early ?_)
  rw [currentEpochStart, getCurrentEpoch_toNat]
  exact Nat.div_mul_le_self _ _

/-- Each finalized checkpoint names a held block no later than the start of its epoch. -/
private theorem finalized_block_le_start
    -- The handlers build the store from the anchor.
    (reachable : Store.Reachable config state anchor store)
    -- The anchor state satisfies the transition invariant.
    (sound : Invariant state)
    -- The anchor block is no later than the start of that epoch.
    (early : anchor.slot.toNat ≤ currentEpochStart state)
    -- The state root of the anchor is not zero.
    (nonzero : anchor.stateRoot ≠ ZERO_HASH)
    -- The state retains at least two epochs of roots.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    -- The first slot of the finalized epoch fits in a slot number.
    ∃ slot block, computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok slot ∧
      -- The store holds the finalized block.
      store.blocks[store.finalizedCheckpoint.root]? = some block ∧
      -- The block may precede the boundary if a slot was skipped.
      block.slot ≤ slot := by
  -- Finality starts at the anchor and can move to a later checkpoint read from a chain.
  by_cases old : store.finalizedCheckpoint.epoch ≤ getCurrentEpoch state
  · obtain ⟨epoch, hash⟩ := reachable.finalized_eq_anchor_of_epoch_le old
    obtain ⟨root, rooted, held⟩ := reachable.anchor_known
    rw [hash, Except.ok.injEq] at rooted
    subst root
    rw [epoch]
    have start := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) state.slot
    refine ⟨_, _, start, held, UInt64.le_iff_toNat_le.mpr ?_⟩
    rw [(computeStartSlotAtEpoch_ok_iff.mp start).2]
    exact early
  · obtain ⟨_, read⟩ := reachable.finalized_read sound (anchor_le_state early)
      preset.slotsPerEpoch_toNat_pos window
      (fun zero => nonzero (Except.ok.inj (reachable.anchorState_root.symm.trans zero)))
      (UInt64.not_le.mp old)
    obtain ⟨slot, block, start, held, le, _⟩ := Store.isAncestor_of_getCheckpointBlock read
    exact ⟨slot, block, start, held, le⟩

/-- Every walk below the anchor stops at its absent parent, whichever branch it starts on. -/
private theorem missing_below_anchor
    -- The handlers build the store from the anchor.
    (reachable : Store.Reachable config state anchor store)
    -- The anchor block is no later than its state.
    (early : anchor.slot ≤ state.slot)
    -- The store lacks the parent of the anchor.
    (missing : store.blocks[anchor.parentRoot]? = none)
    -- The target slot is before the anchor block.
    {slot : Slot} (below : ¬ anchor.slot ≤ slot) {node : ForkChoiceNode}
    -- The store holds the block of the starting node.
    {block : BeaconBlock preset fork} (held : store.blocks[node.root]? = some block) :
    -- The walk fails at the parent of the anchor.
    store.getAncestor node slot = .error (.unknownBlock anchor.parentRoot) := by
  suffices ∀ n : Nat, ∀ (start : ForkChoiceNode) (value : BeaconBlock preset fork),
      value.slot.toNat = n → store.blocks[start.root]? = some value →
      store.getAncestor start slot = .error (.unknownBlock anchor.parentRoot) from
    this _ node block rfl held
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro start value size found
    have above : ¬ value.slot ≤ slot := fun le =>
      below (UInt64.le_trans (reachable.anchorSlot_le early found) le)
    by_cases same : value = anchor
    · subst value
      rw [Store.getAncestor, found]
      dsimp only
      rw [ite_eq_right above, missing]
      rfl
    -- Every other block has a known parent at a strictly lower slot.
    obtain ⟨parent, known, lower⟩ := reachable.parent_of_ne_anchor early found same
    rw [Store.getAncestor_step found above known lower]
    exact ih _ (size ▸ UInt64.lt_iff_toNat_lt.mp lower) _ _ rfl known

variable {other : Store preset fork} {otherState : BeaconState preset fork}
  {otherAnchor : BeaconBlock preset fork}

/-- One node keeps its peer iff digests match and both chains agree to the peer's epoch start. -/
private theorem keep_iff_agree
    -- The handlers build the local store from its anchor.
    (reachable : Store.Reachable config state anchor store)
    -- The peer reached its store from its own anchor.
    (remote : Store.Reachable config otherState otherAnchor other)
    -- Each anchor block is no later than its state.
    (early : anchor.slot ≤ state.slot) (otherEarly : otherAnchor.slot ≤ otherState.slot)
    -- The local store lacks the parent of its anchor.
    (missing : store.blocks[anchor.parentRoot]? = none)
    -- A block held under the same root in both stores is the same block.
    (same : ∀ (key : Root) (left right : BeaconBlock preset fork),
      store.blocks[key]? = some left → other.blocks[key]? = some right → left = right)
    {block remoteBlock : BeaconBlock preset fork} {start : Slot}
    -- The local store holds its finalized block.
    (held : store.blocks[store.finalizedCheckpoint.root]? = some block)
    -- The peer holds its finalized block.
    (known : other.blocks[other.finalizedCheckpoint.root]? = some remoteBlock)
    -- The finalized epoch of the peer starts at this slot.
    (boundary : computeStartSlotAtEpoch preset other.finalizedCheckpoint.epoch = .ok start)
    -- The block of the peer is at or before that slot.
    (bounded : remoteBlock.slot ≤ start)
    -- The local fork digest.
    (digest : ForkDigest)
    -- The status message of the peer.
    {peerWire : Fork} (peer : Status peerWire)
    -- The peer sends its finalized epoch.
    (epoch : peer.finalizedEpoch = other.finalizedCheckpoint.epoch)
    -- It sends its finalized root, with zero for genesis.
    (root : peer.finalizedRoot = if peer.finalizedEpoch = GENESIS_EPOCH then ZERO_HASH
      else other.finalizedCheckpoint.root) :
    -- The local call returns a verdict.
    ∃ verdict, statusVerdict digest store peer = .ok verdict ∧
      -- Keeping the peer requires equal digests and exactly the following agreement.
      (verdict = .keep ↔ peer.forkDigest = digest ∧
        -- A peer checkpoint later than ours, or the zero root at genesis, needs no comparison.
        (other.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch →
          other.finalizedCheckpoint.epoch ≠ GENESIS_EPOCH →
          -- Take each common slot through the first slot of the peer's finalized epoch.
          ∀ slot : Slot, anchor.slot ≤ slot → otherAnchor.slot ≤ slot →
            slot.toNat ≤ other.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat →
            -- Both finalized chains give the same root at the slot.
            ∃ root, store.ancestorRoots store.finalizedCheckpoint.root slot root ∧
              other.ancestorRoots other.finalizedCheckpoint.root slot root)) := by
  by_cases digestEq : peer.forkDigest = digest
  case neg => exact ⟨_, statusVerdict_of_forkDigest_ne digestEq, by simp [digestEq]⟩
  simp only [digestEq, true_and]
  by_cases order : other.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch
  case neg =>
    have later : store.finalizedCheckpoint.epoch < peer.finalizedEpoch :=
      epoch.symm ▸ UInt64.not_le.mp order
    exact ⟨_, statusVerdict_of_finalizedEpoch_lt digestEq later, by simp [order]⟩
  simp only [order, forall_const]
  by_cases genesis : other.finalizedCheckpoint.epoch = GENESIS_EPOCH
  · have zero := epoch.trans genesis
    exact ⟨_, statusVerdict_of_genesis digestEq zero (root.trans (ite_eq_left zero)),
      by simp [genesis]⟩
  have notZero := mt (epoch.symm.trans ·) genesis
  have rooted := root.trans (ite_eq_right notZero)
  have atMost : peer.finalizedEpoch ≤ store.finalizedCheckpoint.epoch := epoch.symm ▸ order
  have size := (computeStartSlotAtEpoch_ok_iff.mp boundary).2
  simp only [genesis, ne_eq, not_false_eq_true, forall_const, ← size, ← UInt64.le_iff_toNat_le]
  let tip : ForkChoiceNode := { root := store.finalizedCheckpoint.root }
  by_cases above : anchor.slot ≤ start
  · obtain ⟨node, walked⟩ := reachable.getAncestor_ok (node := tip) early missing held above
    have read : store.getCheckpointBlock store.finalizedCheckpoint.root peer.finalizedEpoch =
        .ok node.root := by
      rw [Store.getCheckpointBlock, epoch, boundary]
      change (·.root) <$> store.getAncestor tip start = .ok node.root
      rw [walked]
      rfl
    refine ⟨_, statusVerdict_of_getCheckpointBlock digestEq atMost (fun h => notZero h.1) read,
      ?_⟩
    rw [rooted]
    have stop := Store.getAncestor_of_le
      (node := { root := other.finalizedCheckpoint.root }) known bounded
    constructor
    · intro keep slot aboveFirst aboveSecond le
      have eq : node.root = other.finalizedCheckpoint.root := by
        split at keep
        · assumption
        · cases keep
      obtain ⟨ancestor, lower⟩ := reachable.getAncestor_ok (node := tip) early missing held
        aboveFirst
      -- Factor the walk through the boundary even if there is no block at that slot.
      have through := (Store.getAncestor_trans le walked).symm.trans lower
      -- From Gloas the boundary node may differ from the pending node in payload status.
      obtain ⟨visited, pending, equal⟩ := Store.getAncestor_pending_root through
      rw [eq] at pending
      exact ⟨ancestor.root, ⟨ancestor, lower, rfl⟩, visited,
        Store.getAncestor_of_same_blocks remote same aboveSecond ⟨_, known⟩ pending, equal⟩
    · -- At the boundary the peer's own finalized block is its last ancestor.
      intro prefixAgreement
      obtain ⟨_, ⟨a, aWalk, aRoot⟩, b, bWalk, bRoot⟩ :=
        prefixAgreement start above (UInt64.le_trans (remote.anchorSlot_le otherEarly known)
          bounded) (UInt64.le_refl _)
      have aEq := Except.ok.inj (walked.symm.trans aWalk)
      have bEq := Except.ok.inj (stop.symm.trans bWalk)
      subst a b
      exact ite_eq_left (aRoot.trans bRoot.symm)
  · -- Below the anchor the missing block cannot be the held finalized block.
    have stopped := missing_below_anchor (node := tip) reachable early missing above held
    have read : store.getCheckpointBlock store.finalizedCheckpoint.root peer.finalizedEpoch =
        .error (.unknownBlock anchor.parentRoot) := by
      rw [Store.getCheckpointBlock, epoch, boundary]
      change (·.root) <$> store.getAncestor tip start =
        .error (.unknownBlock anchor.parentRoot)
      rw [stopped]
      rfl
    have older : anchor.parentRoot ≠ store.finalizedCheckpoint.root := by
      intro eq
      rw [eq, held] at missing
      cases missing
    exact ⟨_, statusVerdict_of_unknownBlock digestEq read older,
      iff_of_true rfl fun _ lo _ hi => (above (UInt64.le_trans lo hi)).elim⟩

/-- Two nodes keep each other iff fork digests match and finalized chains agree above both anchors.

Under the anchor conditions, this can fail only if the stores differ at one root.

Each node uses the fork digest it sends as its local digest. -/
theorem statusVerdict_keep_both_iff_or_collision {ownWire peerWire : Fork} (own : Status ownWire)
    (peer : Status peerWire)
    -- The first node reached its store from its anchor.
    (reached : Store.Reachable config state anchor store)
    -- The second node reached its store from an independent anchor.
    (remote : Store.Reachable config otherState otherAnchor other)
    -- At least two epochs of roots fit in the history window.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Both anchor states satisfy the transition invariant.
    (sound : Invariant state) (otherSound : Invariant otherState)
    -- The first anchor block is no later than the start of its state epoch.
    (early : anchor.slot.toNat ≤ currentEpochStart state)
    -- The second anchor block meets the same bound for its own state.
    (otherEarly : otherAnchor.slot.toNat ≤ currentEpochStart otherState)
    -- Both anchor blocks have nonzero state roots.
    (nonzero : anchor.stateRoot ≠ ZERO_HASH) (otherNonzero : otherAnchor.stateRoot ≠ ZERO_HASH)
    -- The first store lacks the parent of its anchor.
    (missing : store.blocks[anchor.parentRoot]? = none)
    -- The second store lacks the parent of its anchor.
    (otherMissing : other.blocks[otherAnchor.parentRoot]? = none)
    -- The first node sends its finalized epoch.
    (ownEpoch : own.finalizedEpoch = store.finalizedCheckpoint.epoch)
    -- The second node sends its finalized epoch.
    (peerEpoch : peer.finalizedEpoch = other.finalizedCheckpoint.epoch)
    -- The first node sends its finalized root or zero at genesis.
    (ownRoot : own.finalizedRoot = if own.finalizedEpoch = GENESIS_EPOCH then ZERO_HASH
      else store.finalizedCheckpoint.root)
    -- The second node follows the same rule for its own checkpoint.
    (peerRoot : peer.finalizedRoot = if peer.finalizedEpoch = GENESIS_EPOCH then ZERO_HASH
      else other.finalizedCheckpoint.root) :
    -- Both nodes return verdicts and keep each other iff digests and finalized histories agree.
    (∃ ours theirs,
      statusVerdict own.forkDigest store peer = .ok ours ∧
      statusVerdict peer.forkDigest other own = .ok theirs ∧
      (ours = .keep ∧ theirs = .keep ↔ own.forkDigest = peer.forkDigest ∧
        -- Outside genesis, take each slot from the later anchor to the earlier finalized epoch.
        (min store.finalizedCheckpoint.epoch other.finalizedCheckpoint.epoch ≠ GENESIS_EPOCH →
          ∀ slot : Slot, anchor.slot ≤ slot → otherAnchor.slot ≤ slot →
            slot.toNat ≤
              (min store.finalizedCheckpoint.epoch other.finalizedCheckpoint.epoch).toNat *
                preset.SLOTS_PER_EPOCH.toNat →
            -- Both chains give the same last block root, even at a skipped slot.
            ∃ root, store.ancestorRoots store.finalizedCheckpoint.root slot root ∧
              other.ancestorRoots other.finalizedCheckpoint.root slot root))) ∨
    -- Or a search names a root where the two stores hold different blocks.
    ∃ root collision, Store.findBlockCollision store other [root] = some collision := by
  classical
  by_cases agree : ∀ (key : Root) (left right : BeaconBlock preset fork),
      store.blocks[key]? = some left → other.blocks[key]? = some right → left = right
  · left
    obtain ⟨_, _, start, held, bound⟩ :=
      finalized_block_le_start reached sound early nonzero window
    obtain ⟨_, _, otherStart, otherHeld, otherBound⟩ :=
      finalized_block_le_start remote otherSound otherEarly otherNonzero window
    obtain ⟨ours, first, firstKeep⟩ := keep_iff_agree reached remote (anchor_le_state early)
      (anchor_le_state otherEarly) missing agree held otherHeld otherStart otherBound
      own.forkDigest peer peerEpoch peerRoot
    obtain ⟨theirs, second, secondKeep⟩ := keep_iff_agree remote reached
      (anchor_le_state otherEarly) (anchor_le_state early) otherMissing
      (fun key left right firstBlock secondBlock =>
        (agree key right left secondBlock firstBlock).symm)
      otherHeld held start bound peer.forkDigest own ownEpoch ownRoot
    refine ⟨ours, theirs, first, second, ?_⟩
    rw [firstKeep, secondKeep]
    have leftMin {a b : Epoch} (le : a ≤ b) : min a b = a := by
      rw [UInt64.min_def, ite_eq_left le]
    have rightMin {a b : Epoch} (le : b ≤ a) : min a b = b := by
      rw [UInt64.min_def]
      split
      · exact UInt64.le_antisymm (by assumption) le
      · rfl
    constructor
    · rintro ⟨⟨_, left⟩, digests, right⟩
      refine ⟨digests, ?_⟩
      rcases UInt64.le_total other.finalizedCheckpoint.epoch store.finalizedCheckpoint.epoch with
        le | le
      · rw [rightMin le]
        exact left le
      · rw [leftMin le]
        intro notGenesis slot above above' below
        obtain ⟨root, a, b⟩ := right le notGenesis slot above' above below
        exact ⟨root, b, a⟩
    · rintro ⟨digests, agrees⟩
      refine ⟨⟨digests.symm, fun le => ?_⟩, digests, fun le => ?_⟩
      · rw [rightMin le] at agrees
        exact agrees
      · rw [leftMin le] at agrees
        intro notGenesis slot above' above below
        obtain ⟨root, a, b⟩ := agrees notGenesis slot above above' below
        exact ⟨root, b, a⟩
  · right
    push Not at agree
    obtain ⟨root, left, right, heldLeft, heldRight, different⟩ := agree
    exact ⟨root, (root, left, right), by simp [Store.findBlockCollision, heldLeft, heldRight,
      different]⟩

end EthLib.Consensus.Proofs.ReqResp.Handshake
