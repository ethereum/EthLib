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
  {store : Store preset storeFork} {peer : Status fork}

/-- A peer with another fork digest is on another fork. -/
theorem statusVerdict_of_forkDigest_ne (other : peer.forkDigest ≠ localDigest) :
    statusVerdict localDigest store peer = .ok .otherFork := by
  simp [statusVerdict, other, pure, Except.pure]

/-- A peer whose finalized epoch is after the local one is kept, on the same fork. -/
theorem statusVerdict_of_finalizedEpoch_lt (same : peer.forkDigest = localDigest)
    (later : store.finalizedCheckpoint.epoch < peer.finalizedEpoch) :
    statusVerdict localDigest store peer = .ok .keep := by
  simp [statusVerdict, same, later, pure, Except.pure]

/-- A peer on the same fork that sends the zero root at the genesis epoch is kept. -/
theorem statusVerdict_of_genesis (same : peer.forkDigest = localDigest)
    (epoch : peer.finalizedEpoch = GENESIS_EPOCH) (zero : peer.finalizedRoot = Base.ZERO_HASH) :
    statusVerdict localDigest store peer = .ok .keep := by
  by_cases later : store.finalizedCheckpoint.epoch < peer.finalizedEpoch
  · exact statusVerdict_of_finalizedEpoch_lt same later
  · simp [statusVerdict, same, epoch, zero, pure, Except.pure]

/-- Up to the local finalized epoch, the verdict compares the peer's root with the local block.

The zero root at the genesis epoch is left out: it stands for the genesis checkpoint. -/
theorem statusVerdict_of_getCheckpointBlock {root : Root} (same : peer.forkDigest = localDigest)
    (notLater : peer.finalizedEpoch ≤ store.finalizedCheckpoint.epoch)
    (notGenesis : ¬ (peer.finalizedEpoch = GENESIS_EPOCH ∧ peer.finalizedRoot = Base.ZERO_HASH))
    (walk : store.getCheckpointBlock store.finalizedCheckpoint.root peer.finalizedEpoch =
      .ok root) :
    statusVerdict localDigest store peer =
      .ok (if root = peer.finalizedRoot then .keep else .otherFinalized root) := by
  have notLt : ¬ store.finalizedCheckpoint.epoch < peer.finalizedEpoch := by
    simpa [UInt64.not_lt] using notLater
  simp only [statusVerdict, same, ne_eq, not_true_eq_false, ↓reduceIte, notLt, notGenesis, walk]
  split <;> rfl

/-- A peer is kept when the walk of the local chain stops at a block that the store lacks.

That block is not the local finalized block, as after a checkpoint sync. -/
theorem statusVerdict_of_unknownBlock {missing : Root} (same : peer.forkDigest = localDigest)
    (notLater : peer.finalizedEpoch ≤ store.finalizedCheckpoint.epoch)
    (notGenesis : ¬ (peer.finalizedEpoch = GENESIS_EPOCH ∧ peer.finalizedRoot = Base.ZERO_HASH))
    (walk : store.getCheckpointBlock store.finalizedCheckpoint.root peer.finalizedEpoch =
      .error (.unknownBlock missing))
    (older : missing ≠ store.finalizedCheckpoint.root) :
    statusVerdict localDigest store peer = .ok .keep := by
  have notLt : ¬ store.finalizedCheckpoint.epoch < peer.finalizedEpoch := by
    simpa [UInt64.not_lt] using notLater
  simp [statusVerdict, same, notLt, notGenesis, walk, older, pure, Except.pure]

/-- A disconnect for another finalized block holds exactly when the local chain has that block.

The peer is on the same fork, its epoch is not after the local finalized epoch, and it does not
send the genesis zero root.

The local chain holds another block than the peer's at that epoch. -/
theorem statusVerdict_eq_otherFinalized_iff {root : Root} :
    statusVerdict localDigest store peer = .ok (.otherFinalized root) ↔
      peer.forkDigest = localDigest ∧ peer.finalizedEpoch ≤ store.finalizedCheckpoint.epoch ∧
        ¬ (peer.finalizedEpoch = GENESIS_EPOCH ∧ peer.finalizedRoot = Base.ZERO_HASH) ∧
        store.getCheckpointBlock store.finalizedCheckpoint.root peer.finalizedEpoch = .ok root ∧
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
        · cases walk : store.getCheckpointBlock store.finalizedCheckpoint.root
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

/-- A peer that sends the local fork digest and the local finalized checkpoint is kept.

The local finalized block is at or before the start of its epoch, as in a store from genesis. -/
theorem statusVerdict_of_own {block : BeaconBlock preset storeFork} {start : Slot}
    (same : peer.forkDigest = localDigest)
    (epoch : peer.finalizedEpoch = store.finalizedCheckpoint.epoch)
    (root : peer.finalizedRoot = store.finalizedCheckpoint.root)
    (held : store.blocks[store.finalizedCheckpoint.root]? = some block)
    (startSlot : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok start)
    (early : block.slot ≤ start) :
    statusVerdict localDigest store peer = .ok .keep := by
  by_cases genesis : peer.finalizedEpoch = GENESIS_EPOCH ∧ peer.finalizedRoot = Base.ZERO_HASH
  · exact statusVerdict_of_genesis same genesis.1 genesis.2
  · have ancestor : store.getAncestor ⟨store.finalizedCheckpoint.root, .pending⟩ start =
        .ok ⟨store.finalizedCheckpoint.root, .pending⟩ := by
      rw [Store.getAncestor]
      split
      · rename_i missing
        simp [held] at missing
      · rename_i found finalized
        rw [held] at finalized
        cases finalized
        simp [early, pure, Except.pure]
    have walk : store.getCheckpointBlock store.finalizedCheckpoint.root peer.finalizedEpoch =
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

end EthLib.Consensus.Proofs.ReqResp.Handshake
