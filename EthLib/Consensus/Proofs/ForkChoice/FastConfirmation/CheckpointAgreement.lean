module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalReads

/-!
# Proofs: honest nodes agree on justified and finalized checkpoints after one delay

Take two up-to-date honest nodes in one epoch that added no block during one network delay.

After partial synchrony, they hold equal justified and finalized checkpoints, or evidence holds.
-/

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {config : Config} {fork : Fork}
  {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Two quiet up-to-date honest nodes in one epoch hold equal justified and finalized checkpoints.

Both read a delay after `GST` and after an event since which neither added a block.

Otherwise a collision, or evidence against the justified or the finalized checkpoints, holds. -/
public theorem Execution.checkpoints_agree_of_partiallySynchronous {GST Δ last : ℕ}
    -- The network is partially synchronous, with stabilisation time `GST` and delay `Δ`.
    (sync : e.PartiallySynchronous GST Δ)
    -- An assumption: through `last`, a block held `Δ` before that passes its checks is accepted.
    (admitted : BlocksAdmitted e GST Δ last)
    {anchor : Store preset fork}
    -- The anchor store is built from `anchorState` and `anchorBlock`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from `anchor`.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block lies at the start of an epoch.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    {horizon : Epoch}
    -- Through `last`, honest stores stay within the epoch horizon.
    (within : HonestStoreEpochsBounded (e := e) horizon last)
    -- Held blocks have nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- No honest store holds the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) last)
    -- The preset meets the direct-safety parameters.
    (parameters : DirectSafety.Parameters preset) {g : ForkedBeaconState preset}
    -- The chain starts from a genesis.
    (genesis : Genesis config checks g)
    -- A valid run takes that genesis to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Held states stay before the next scheduled fork.
    (early : HeldStatesBeforeUpgrade (e := e) last)
    -- Held runs keep the active stake floor through the horizon.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    -- Held terminal states keep the active stake floor through the horizon.
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    {v u : ValidatorIndex}
    -- Both validators `v` and `u` are honest.
    (honestV : v ∈ J) (honestU : u ∈ J) {m n k : ℕ}
    {wm wn wk : World ValidatorIndex (Message preset fork) (Store preset fork)}
    -- The world after event `m` is `wm`.
    (atM : e.world m = wm)
    -- The world after event `n` is `wn`.
    (atN : e.world n = wn)
    -- The world after event `k` is `wk`.
    (atK : e.world k = wk)
    -- The reads at events `n` and `k` are at least `Δ` past the later of `GST` and event `m`.
    (late : max wm.time GST + Δ ≤ min wn.time wk.time)
    -- Both reads are by `last`.
    (bound : max wn.time wk.time ≤ last)
    {a b : Store preset fork}
    -- The store of node `v` after event `n` is `a`.
    (atV : wn.state v = a)
    -- The store of node `u` after event `k` is `b`.
    (atU : wk.state u = b)
    -- Node `v` has handled everything it received by event `n`.
    (readyV : UpToDate config checks sources wn.time (wn.view v) a)
    -- Node `u` has handled everything it received by event `k`.
    (readyU : UpToDate config checks sources wk.time (wk.view u) b)
    -- Node `v` holds at event `n` the blocks it held at event `m`.
    (quietV : a.blocks = (wm.state v).blocks)
    -- Node `u` holds at event `k` the blocks it held at event `m`.
    (quietU : b.blocks = (wm.state u).blocks)
    {epoch : Epoch}
    -- Node `v` is in the epoch `epoch`.
    (epochV : a.getCurrentStoreEpoch config = .ok epoch)
    -- So is node `u`.
    (epochU : b.getCurrentStoreEpoch config = .ok epoch) :
    -- Then the two nodes hold the same justified and the same finalized checkpoint.
    (a.justifiedCheckpoint = b.justifiedCheckpoint ∧
      a.finalizedCheckpoint = b.finalizedCheckpoint) ∨
      -- Or two honest stores hold two blocks at one root.
      HonestCollision (e := e) last ∨
      -- Or two honest stores hold two different justified checkpoints of one epoch, with the runs.
      CrossStoreJustifiedEvidence (e := e) pre last ∨
      -- Or a finalized checkpoint is off the justified chain of an honest store, with the runs.
      CrossStoreDirectSafetyEvidence (e := e) pre last := by
  subst atM atN atK atV atU
  obtain ⟨lateV, lateU⟩ := le_min_iff.mp late
  obtain ⟨inTime, bounded⟩ := max_le_iff.mp bound
  -- A store with a current epoch has a current slot, so slots last a positive time.
  have slots : 0 < config.SLOT_DURATION_MS := by
    cases slotOk : ((e.world n).state v).getCurrentSlot config with
    | error => simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind] at epochV
    | ok slot => exact Store.slotDuration_pos slotOk
  by_cases none : HonestCollision (e := e) last
  · exact .inr (.inl none)
  rcases e.crossStoreFinality_or_evidence anchored start anchorSlot boundary slots within roots
    absent parameters genesis pre early enough terminal with reads | evidence
  swap
  · exact .inr (.inr (.inr evidence))
  rcases e.selectedCheckpointsAgree_or_evidence anchored start anchorSlot roots absent parameters
    genesis pre early enough terminal with one | evidence
  swap
  · exact .inr (.inr (.inl evidence))
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := parameters.slots
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots
    omega
  have sound : Invariant anchorState := (DirectSafety.run_justified_separated pre genesis).1
  have agree := (e.blocksAgree_or_collision last).resolve_right none
  have forward (w : ValidatorIndex) (honest : w ∈ J) (i : ℕ) :=
    e.forwardReachable (fun x hx => (start x hx).symm ▸ Store.ForwardReachable.anchor anchored)
      i w honest
  have order (w : ValidatorIndex) (honest : w ∈ J) (i : ℕ) :=
    (forward w honest i).reachable.finalized_le_justified sound
  -- The current slots of the two nodes are of the one epoch.
  have forwardV := forward v honestV n
  have forwardU := forward u honestU k
  obtain ⟨slotV, slotVOk⟩ := forwardV.exists_getCurrentSlot slots
  obtain ⟨slotU, slotUOk⟩ := forwardU.exists_getCurrentSlot slots
  have sameEpoch : computeEpochAtSlot preset slotV = computeEpochAtSlot preset slotU :=
    (Store.getCurrentStoreEpoch_eq slotVOk epochV).symm.trans
      (Store.getCurrentStoreEpoch_eq slotUOk epochU)
  -- The finalized block of one node reads the finalized checkpoint of the other.
  have cross (x : ValidatorIndex) (hx : x ∈ J) (y : ValidatorIndex) (hy : y ∈ J) (i j : ℕ)
      (hi : (e.world i).time ≤ last) (hj : (e.world j).time ≤ last)
      (le : ((e.world j).state y).finalizedCheckpoint.epoch <
        ((e.world i).state x).finalizedCheckpoint.epoch) :
      ((e.world i).state x).getCheckpointBlock ((e.world i).state x).finalizedCheckpoint.root
        ((e.world j).state y).finalizedCheckpoint.epoch =
          .ok ((e.world j).state y).finalizedCheckpoint.root := by
    rw [← Store.getCheckpointBlock_trans
      (reads x hx x hx i i hi hi _ (.inl rfl) (order x hx i)) (UInt64.le_of_lt le)]
    exact reads y hy x hx j i hj hi _ (.inl rfl)
      (UInt64.le_trans (UInt64.le_of_lt le) (order x hx i))
  -- Each node's finalized epoch is at most the other's.
  have epochs := UInt64.le_antisymm
    (e.held_epoch_le_finalized_of_late sync window admitted anchored sound anchorSlot
      start roots agree honestV honestU quietV inTime lateU bounded readyU slotUOk
      (by rw [← sameEpoch]; exact forwardV.finalized_origins_epoch slotVOk)
      (cross v honestV u honestU n k inTime bounded))
    (e.held_epoch_le_finalized_of_late sync window admitted anchored sound anchorSlot
      start roots agree honestU honestV quietU bounded lateV inTime readyV slotVOk
      (by rw [sameEpoch]; exact forwardU.finalized_origins_epoch slotUOk)
      (cross u honestU v honestV k n bounded inTime))
  -- The finalized roots agree, as the justified root of `v` reads both finalized checkpoints.
  have own := reads v honestV v honestV n n inTime inTime _ (.inl rfl) (order v honestV n)
  have other := reads u honestU v honestV k n bounded inTime _ (.inl rfl)
    (epochs ▸ order v honestV n)
  rw [← epochs, own] at other
  have rootsEq := Except.ok.inj other
  -- Each node's justified epoch is at most the other's, and the justified roots then agree.
  refine .inl ⟨one v honestV u honestU n k inTime bounded _ _ (.inl rfl) (.inl rfl)
    (UInt64.le_antisymm ?_ ?_)
    (e.justified_epoch_le_horizon anchored start sound anchorSlot slots within v honestV n
      inTime).1, ?_⟩
  · exact e.held_epoch_le_justified_of_late sync slots positive window admitted anchored sound
      anchorSlot start roots agree honestV honestU quietV inTime lateU bounded readyU slotUOk
      (by rw [← sameEpoch]; exact forwardV.justified_origins_epoch positive slots slotVOk)
      (fun older => reads u honestU v honestV k n bounded inTime _ (.inl rfl)
        (UInt64.le_of_lt older))
  · exact e.held_epoch_le_justified_of_late sync slots positive window admitted anchored sound
      anchorSlot start roots agree honestU honestV quietU bounded lateV inTime readyV slotVOk
      (by rw [sameEpoch]; exact forwardU.justified_origins_epoch positive slots slotUOk)
      (fun older => reads v honestV u honestU n k inTime bounded _ (.inl rfl)
        (UInt64.le_of_lt older))
  · generalize ((e.world n).state v).finalizedCheckpoint = x at epochs rootsEq
    generalize ((e.world k).state u).finalizedCheckpoint = y at epochs rootsEq
    obtain ⟨_, _⟩ := x
    obtain ⟨_, _⟩ := y
    dsimp only at epochs rootsEq
    rw [epochs, rootsEq]

end EthLib.Consensus.Models.Network
