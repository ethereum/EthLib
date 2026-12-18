module

public import EthLib.Consensus.ReqResp.Handshake

/-!
# `Consensus.Proofs.ReqResp.Handshake`

What the verdict of the status handshake says, case by case.

A disconnect for another finalized block names the block that the local chain holds at that epoch.

At most one side of a handshake syncs from the other.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.ReqResp.Handshake

open EthLib.Consensus

variable {preset : Preset} {storeFork fork ownFork : Base.Fork} {localDigest : ForkDigest}
  {store : Store preset} {peer : Status fork}

/-- A peer with another fork digest is on another fork. -/
theorem statusVerdict_of_forkDigest_ne (other : peer.forkDigest ≠ localDigest) :
    statusVerdict storeFork localDigest store peer = .ok .otherFork := by
  simp [statusVerdict, other, pure, Except.pure]

/-- The verdict is another fork exactly when the fork digest of the peer is not the local one. -/
theorem statusVerdict_eq_otherFork_iff :
    statusVerdict storeFork localDigest store peer = .ok .otherFork ↔
      peer.forkDigest ≠ localDigest := by
  constructor
  · intro verdict same
    unfold statusVerdict at verdict
    simp only [same, ne_eq, not_true_eq_false, ↓reduceIte] at verdict
    split at verdict <;> (try split at verdict) <;> (try split at verdict) <;>
      (try split at verdict) <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · exact statusVerdict_of_forkDigest_ne

/-- A peer on the same fork whose finalized epoch is after the local one is kept. -/
theorem statusVerdict_of_finalizedEpoch_lt (same : peer.forkDigest = localDigest)
    (later : store.finalizedCheckpoint.epoch < peer.finalizedEpoch) :
    statusVerdict storeFork localDigest store peer = .ok .keep := by
  simp [statusVerdict, same, later, pure, Except.pure]

/-- A peer on the same fork that sends the zero root at the genesis epoch is kept. -/
theorem statusVerdict_of_genesis (same : peer.forkDigest = localDigest)
    (epoch : peer.finalizedEpoch = GENESIS_EPOCH) (zero : peer.finalizedRoot = Base.ZERO_HASH) :
    statusVerdict storeFork localDigest store peer = .ok .keep := by
  by_cases later : store.finalizedCheckpoint.epoch < peer.finalizedEpoch
  · exact statusVerdict_of_finalizedEpoch_lt same later
  · simp [statusVerdict, same, epoch, zero, pure, Except.pure]

/-- Up to the local finalized epoch, the verdict compares the peer's root with the local block.

The zero root at the genesis epoch is left out: it stands for the genesis checkpoint. -/
theorem statusVerdict_of_getCheckpointBlock {root : Root} (same : peer.forkDigest = localDigest)
    (notLater : peer.finalizedEpoch ≤ store.finalizedCheckpoint.epoch)
    (notGenesis : ¬ (peer.finalizedEpoch = GENESIS_EPOCH ∧ peer.finalizedRoot = Base.ZERO_HASH))
    (walk : store.getCheckpointBlock storeFork store.finalizedCheckpoint.root peer.finalizedEpoch =
      .ok root) :
    statusVerdict storeFork localDigest store peer =
      .ok (if root = peer.finalizedRoot then .keep else .otherFinalized root) := by
  have notLt : ¬ store.finalizedCheckpoint.epoch < peer.finalizedEpoch := by
    simpa [UInt64.not_lt] using notLater
  simp only [statusVerdict, same, ne_eq, not_true_eq_false, ↓reduceIte, notLt, notGenesis, walk]
  split <;> rfl

/-- A peer on the same fork is kept when the walk of the local chain stops at a missing block.

That block is not the local finalized block, as after a checkpoint sync. -/
theorem statusVerdict_of_unknownBlock {missing : Root} (same : peer.forkDigest = localDigest)
    (walk : store.getCheckpointBlock storeFork store.finalizedCheckpoint.root peer.finalizedEpoch =
      .error (.unknownBlock missing))
    (older : missing ≠ store.finalizedCheckpoint.root) :
    statusVerdict storeFork localDigest store peer = .ok .keep := by
  -- A later epoch or the genesis zero root keeps the peer before the walk.
  by_cases later : store.finalizedCheckpoint.epoch < peer.finalizedEpoch
  · exact statusVerdict_of_finalizedEpoch_lt same later
  by_cases genesis : peer.finalizedEpoch = GENESIS_EPOCH ∧ peer.finalizedRoot = Base.ZERO_HASH
  · exact statusVerdict_of_genesis same genesis.1 genesis.2
  simp [statusVerdict, same, later, genesis, walk, older, pure, Except.pure]

/-- A disconnect for another finalized block names the local block at the peer's epoch.

It happens exactly when the peer is on the same fork and its epoch is not after the local one.

The peer does not send the zero root at genesis.

The local chain holds a block at that epoch, and that block is not the peer's. -/
theorem statusVerdict_eq_otherFinalized_iff {root : Root} :
    statusVerdict storeFork localDigest store peer = .ok (.otherFinalized root) ↔
      peer.forkDigest = localDigest ∧ peer.finalizedEpoch ≤ store.finalizedCheckpoint.epoch ∧
        ¬ (peer.finalizedEpoch = GENESIS_EPOCH ∧ peer.finalizedRoot = Base.ZERO_HASH) ∧
        store.getCheckpointBlock storeFork store.finalizedCheckpoint.root peer.finalizedEpoch =
          .ok root ∧
        root ≠ peer.finalizedRoot := by
  constructor
  · intro verdict
    by_cases same : peer.forkDigest = localDigest
    · by_cases later : store.finalizedCheckpoint.epoch < peer.finalizedEpoch
      · simp [statusVerdict_of_finalizedEpoch_lt same later] at verdict
      · have notLater : peer.finalizedEpoch ≤ store.finalizedCheckpoint.epoch := by
          simpa [UInt64.not_lt] using later
        by_cases genesis : peer.finalizedEpoch = GENESIS_EPOCH ∧
            peer.finalizedRoot = Base.ZERO_HASH
        · simp [statusVerdict_of_genesis same genesis.1 genesis.2] at verdict
        · cases walk : store.getCheckpointBlock storeFork store.finalizedCheckpoint.root
              peer.finalizedEpoch with
          | ok found =>
            rw [statusVerdict_of_getCheckpointBlock same notLater genesis walk] at verdict
            by_cases eq : found = peer.finalizedRoot
            · simp [eq] at verdict
            · simp only [eq, ↓reduceIte, Except.ok.injEq, StatusVerdict.otherFinalized.injEq]
                at verdict
              exact ⟨same, notLater, genesis, verdict ▸ rfl, verdict ▸ eq⟩
          | error e =>
            exfalso
            unfold statusVerdict at verdict
            cases e
            case unknownBlock missing =>
              by_cases finalized : missing = store.finalizedCheckpoint.root
              all_goals simp [same, later, genesis, walk, finalized, throw, throwThe,
                MonadExceptOf.throw, pure, Except.pure] at verdict
            all_goals simp [same, later, genesis, walk, throw, throwThe, MonadExceptOf.throw]
              at verdict
    · simp [statusVerdict_of_forkDigest_ne same] at verdict
  · rintro ⟨same, notLater, notGenesis, walk, other⟩
    rw [statusVerdict_of_getCheckpointBlock same notLater notGenesis walk]
    simp [other]

/-- A peer that sends the local fork digest and the local finalized checkpoint is kept. -/
theorem statusVerdict_of_own {block : ForkedBeaconBlock preset} {start : Slot}
    -- The peer sends the local fork digest.
    (same : peer.forkDigest = localDigest)
    -- The peer sends the epoch of the local finalized checkpoint.
    (epoch : peer.finalizedEpoch = store.finalizedCheckpoint.epoch)
    -- The peer sends the root of the local finalized checkpoint.
    (root : peer.finalizedRoot = store.finalizedCheckpoint.root)
    -- The store holds the block `block` at that root.
    (held : store.blocks[store.finalizedCheckpoint.root]? = some block)
    -- The finalized epoch starts at the slot `start`.
    (startSlot : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok start)
    -- The block is at or before that slot, as in a store from genesis or from an epoch start.
    (early : block.slot ≤ start) :
    -- The verdict on the peer is to keep it.
    statusVerdict storeFork localDigest store peer = .ok .keep := by
  by_cases genesis : peer.finalizedEpoch = GENESIS_EPOCH ∧ peer.finalizedRoot = Base.ZERO_HASH
  · exact statusVerdict_of_genesis same genesis.1 genesis.2
  · have ancestor : store.getAncestor storeFork ⟨store.finalizedCheckpoint.root, .pending⟩ start =
        .ok ⟨store.finalizedCheckpoint.root, .pending⟩ := by
      rw [Store.getAncestor]
      split
      · rename_i missing
        simp [held] at missing
      · rename_i found finalized
        rw [held] at finalized
        cases finalized
        simp [early, pure, Except.pure]
    have walk :
        store.getCheckpointBlock storeFork store.finalizedCheckpoint.root peer.finalizedEpoch =
          .ok store.finalizedCheckpoint.root := by
      simp [epoch, Store.getCheckpointBlock, startSlot, ancestor, Except.mapError, bind,
        Except.bind, pure, Except.pure]
    rw [statusVerdict_of_getCheckpointBlock same (by rw [epoch]; exact UInt64.le_refl _) genesis
      walk]
    simp [root]

/-- At most one side of a handshake syncs from the other. -/
theorem shouldSyncFrom_asymm {own : Status ownFork}
    (behind : shouldSyncFrom own peer = true) : shouldSyncFrom peer own = false := by
  simp only [shouldSyncFrom, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    at behind
  simp only [shouldSyncFrom, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq]
  rcases behind with lt | ⟨eq, lt⟩
  · exact ⟨UInt64.not_lt.mpr (UInt64.le_of_lt lt), .inl (UInt64.ne_of_lt lt).symm⟩
  · exact ⟨by simp [eq, UInt64.lt_irrefl], .inr (UInt64.not_lt.mpr (UInt64.le_of_lt lt))⟩

/-- One side of a handshake syncs from the other exactly when their statuses differ.

They differ in finalized epoch or in head slot. -/
theorem shouldSyncFrom_or_iff {own : Status ownFork} :
    (shouldSyncFrom own peer = true ∨ shouldSyncFrom peer own = true) ↔
      ¬ (own.finalizedEpoch = peer.finalizedEpoch ∧ own.headSlot = peer.headSlot) := by
  simp only [shouldSyncFrom, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt]
  constructor <;> intro h <;> omega

end EthLib.Consensus.Proofs.ReqResp.Handshake
