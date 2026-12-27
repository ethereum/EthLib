module

public import EthLib.Consensus.Proofs.ForkChoice.AnchoredVote
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCalls
import EthLib.Consensus.Proofs.Preset

/-!
# An anchored epoch from a call of the fast confirmation rule

Take a call that confirms a block of its epoch, at or above the block of the epoch's first slot.

Up to the limit of its invariant, up-to-date honest heads then descend from that first block.

The cover starts at the call, or at an earlier event that the invariant does not name.

So the anchored condition needs the cover only until the call, besides its other conditions.

The rule is that of [arXiv 2405.00549v4](https://arxiv.org/abs/2405.00549v4).
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base ConfirmedCalls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}
  {anchor : Store preset fork}
  -- The anchor state and block give the anchor store.
  (initial : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
  -- All honest stores start from it.
  (start : ∀ w ∈ J, e.start w = anchor)
  -- The anchor block is at the slot of the anchor state.
  (anchorSlot : anchorBlock.slot = anchorState.slot)
  -- The caller is honest, and its call is at event `n`.
  {u : ValidatorIndex} (caller : u ∈ J) {n limit : ℕ}
  -- The root that the call stores has the call invariant.
  {margin : ℕ} {anchorRoot root : Root}
  (invariant : CallInvariant (e := e) margin limit anchorRoot u n root)
  -- No two honest stores hold different blocks at one root through the limit.
  (agree : ¬ HonestCollision (e := e) limit)
  -- The call confirms a block of its own epoch.
  {epoch : Epoch} (epochOk : ((e.world n).state u).getCurrentStoreEpoch config = .ok epoch)
  (rootEpoch : ((e.world n).state u).getBlockEpoch root = .ok epoch)
  -- The caller holds a block at the first slot of that epoch.
  {boundary : Root} {block : BeaconBlock preset fork}
  (found : ((e.world n).state u).blocks[boundary]? = some block)
  (first : computeStartSlotAtEpoch preset epoch = .ok block.slot)
  -- The confirmed block is that block or descends from it.
  (above : ((e.world n).state u).isAncestor { root } { root := boundary } = .ok true)

include initial start anchorSlot caller invariant agree epochOk rootEpoch found first above

/-- From the call or an earlier event to the limit, honest heads keep the epoch's first block. -/
theorem ConfirmedCalls.CallInvariant.covers_boundary
    -- The call is by the limit.
    (bound : (e.world n).time ≤ limit) :
    -- Some event at or before event `n` starts the cover.
    ∃ k ≤ n, HonestHeadsCover (e := e) boundary (e.world k).time (limit + 1) := by
  have reach := fun k w (hw : w ∈ J) =>
    e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor initial) k w hw
  -- The invariant supplies a covered origin of the epoch, at or below the confirmed block.
  obtain ⟨k, earlier, origin, -, originEpoch, below, -, cover⟩ :=
    invariant.2.2 epoch epochOk rootEpoch
  obtain ⟨originBlock, originFound, originIn⟩ := found_of_blockEpoch originEpoch
  -- The first slot of the epoch is no later than the origin.
  have firstLe : block.slot ≤ originBlock.slot := by
    rw [← originIn] at first
    exact UInt64.le_iff_toNat_le.mpr (computeStartSlotAtEpoch_le_lt
      (UInt64.lt_iff_toNat_lt.mpr preset.slotsPerEpoch_toNat_pos) first).1
  -- Both are ancestors of the confirmed block, so the origin descends from the first block.
  have descends : ((e.world n).state u).isAncestor { root := origin } { root := boundary } =
      .ok true := by
    rcases Store.comparable_of_ancestors originFound found below above with up | down
    · exact up
    -- If the first block descends from the origin, their slots are equal, so they are one block.
    obtain ⟨held, heldFound, le⟩ := Store.slot_le_of_isAncestor originFound down
    rw [found, Option.some.injEq] at heldFound
    subst held
    obtain ⟨reached, walk, rooted⟩ := Store.getAncestor_of_isAncestor originFound down
    rw [Store.getAncestor_of_le found firstLe, Except.ok.injEq] at walk
    have same : boundary = origin := by rw [← rooted, ← walk]
    rw [same]
    exact Store.isAncestor_self originFound
  refine ⟨k, earlier, ?_⟩
  intro time low high w hw i head atTime ready headOk
  -- The head descends from the origin in the receiver's store.
  have supports := cover time low high w hw i head atTime ready headOk
  obtain ⟨held, heldFound⟩ := Store.held_of_isAncestor supports
  -- Honest stores agree on shared blocks, so the origin descends from the first block there too.
  have same := (e.blocksAgree_or_collision limit).resolve_right agree u caller w hw n i
    (by omega) (by omega)
  have moved := Store.isAncestor_of_same_blocks (reach i w hw) same found
    ((reach n u caller).anchorSlot_le (UInt64.le_of_eq anchorSlot) found) ⟨held, heldFound⟩
    descends
  obtain ⟨_, boundaryFound⟩ := Store.held_of_isAncestor moved
  exact Store.isAncestor_trans heldFound boundaryFound supports moved

omit found first in
/-- A call that confirms a block at or above the epoch's first block anchors the epoch.

The heads are assumed until the call. -/
theorem AnchoredEpoch.of_callInvariant
    -- The call is by the limit.
    (bound : (e.world n).time ≤ limit)
    -- The state of the boundary block.
    {boundaryState : BeaconState preset fork}
    -- The caller holds it at the root of that block.
    (state : ((e.world n).state u).blockStates[boundary]? = some boundaryState)
    -- That state is at the first slot of the epoch.
    (first : computeStartSlotAtEpoch preset epoch = .ok boundaryState.slot)
    -- That slot is after the anchor block.
    (afterAnchor : anchorBlock.slot < boundaryState.slot)
    -- Through the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- Attestations are due `due` milliseconds into a slot.
    {due : UInt64} (dueOk : getAttestationDueMs config fork = .ok due)
    -- The deadline falls inside the slot.
    (inside : due < config.SLOT_DURATION_MS)
    -- The limit is at or after the end of the epoch.
    (whole : genesisTimeMs.toNat + (boundaryState.slot.toNat + preset.SLOTS_PER_EPOCH.toNat) *
      config.SLOT_DURATION_MS.toNat ≤ limit)
    -- Assumed: from the first attestation deadline, honest heads keep the block until the call.
    --
    -- Nothing is assumed after the end of the epoch.
    (untilCall : HonestHeadsCover (e := e) boundary
      (genesisTimeMs.toNat + boundaryState.slot.toNat * config.SLOT_DURATION_MS.toNat + due.toNat)
      (min (e.world n).time (genesisTimeMs.toNat +
        (boundaryState.slot.toNat + preset.SLOTS_PER_EPOCH.toNat) *
          config.SLOT_DURATION_MS.toNat))) :
    -- The epoch is anchored at its first block.
    AnchoredEpoch e epoch boundary boundaryState := by
  have reached := e.reachable (fun a ha => (start a ha) ▸ Store.Reachable.anchor initial) n u
    caller
  -- The caller holds the boundary block, at the slot of its state.
  obtain ⟨block, found⟩ := reached.known_of_blockState state
  have atSlot := reached.blockState_slot_eq anchorSlot found state
  obtain ⟨k, earlier, fromCall⟩ := invariant.covers_boundary initial start anchorSlot caller agree
    epochOk rootEpoch found (atSlot ▸ first) above bound
  refine { start := ⟨anchor, initial, start⟩, anchorSlot, boundary := first, afterAnchor,
            coverage := ⟨due, dueOk, inside, ?_⟩,
            boundaryObserved := ⟨limit, whole, roots, agree, u, caller, n, bound, state⟩ }
  -- Before the call the heads are given, and from an earlier event on the invariant covers them.
  intro time low high
  by_cases before : time < (e.world n).time
  · exact untilCall time low (Nat.lt_min.mpr ⟨before, high⟩)
  · exact fromCall time ((e.monotone_time earlier).trans (Nat.le_of_not_lt before)) (by omega)

end EthLib.Consensus.Models.Network
