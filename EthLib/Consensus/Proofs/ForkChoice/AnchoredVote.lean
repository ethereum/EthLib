module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.DutyWindows
import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Consensus.Proofs.ForkChoice.Handlers
import EthLib.Consensus.Proofs.Preset

/-!
# The common link of honest votes in an anchored epoch

The last block through the first slot fixes the target, as in [Gasper, §4.1][gasper].

The source comes from its state after processing any empty slots to that boundary.

[gasper]: https://arxiv.org/pdf/2003.03052v3
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}

/-- From the first deadline to the epoch end, all up-to-date honest heads descend from one block.

An honest store holds its state, and honest stores agree on the blocks they share. -/
structure AnchoredEpoch
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J) (epoch : Epoch) (root : Root) (boundaryState : BeaconState preset fork) :
    Prop where
  /-- All honest stores start from the same anchor. -/
  start : ∃ anchor, getForkchoiceStore config anchorState anchorBlock = .ok anchor ∧
    ∀ w ∈ J, e.start w = anchor
  /-- The anchor block is at the slot of the anchor state. -/
  anchorSlot : anchorBlock.slot = anchorState.slot
  /-- The boundary state is at the first slot of the epoch. -/
  boundary : computeStartSlotAtEpoch preset epoch = .ok boundaryState.slot
  /-- That slot is later than the anchor. -/
  afterAnchor : anchorBlock.slot < boundaryState.slot
  /-- Coverage begins at the first attestation deadline and lasts until the next epoch starts. -/
  coverage : ∃ due, getAttestationDueMs config fork = .ok due ∧ due < config.SLOT_DURATION_MS ∧
    HonestHeadsCover (e := e) root
      (genesisTimeMs.toNat + boundaryState.slot.toNat * config.SLOT_DURATION_MS.toNat + due.toNat)
      (genesisTimeMs.toNat + (boundaryState.slot.toNat + preset.SLOTS_PER_EPOCH.toNat) *
        config.SLOT_DURATION_MS.toNat)
  /-- The bounds on roots apply through the epoch and the observation of the boundary state. -/
  boundaryObserved : ∃ time,
    genesisTimeMs.toNat + (boundaryState.slot.toNat + preset.SLOTS_PER_EPOCH.toNat) *
      config.SLOT_DURATION_MS.toNat ≤ time ∧
    HeldBlockStateRootsNonzero (e := e) time ∧ ¬HonestCollision (e := e) time ∧
    ∃ u ∈ J, ∃ m, (e.world m).time ≤ time ∧
      ((e.world m).state u).blockStates[root]? = some boundaryState

variable {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
  genesisTimeMs) J}

/-- The state at the epoch boundary gives the source and sole signer of an honest vote. -/
theorem VoteAt.link_of_checkpoint {anchor : Store preset fork}
    -- The anchor block and state give the initial store.
    (initial : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest store starts there.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The blocks in honest stores have nonzero state roots through this time.
    {time : ℕ} (roots : HeldBlockStateRootsNonzero (e := e) time)
    -- Through that time the stores agree on blocks at shared roots.
    (noCollision : ¬HonestCollision (e := e) time)
    -- The covered root, its state and the event at which a store observes it.
    {root : Root} {base : BeaconState preset fork} {u : ValidatorIndex} {m : ℕ}
    -- The observer is honest and the observation falls within the time bound.
    (holder : u ∈ J) (observed : (e.world m).time ≤ time)
    -- The observed state belongs to the block at the covered root.
    (held : ((e.world m).state u).blockStates[root]? = some base)
    -- The voting epoch starts at this slot.
    {epoch : Epoch} {boundary : Slot} (boundaryOk : computeStartSlotAtEpoch preset epoch =
      .ok boundary)
    -- The block lies after the anchor and at or before that first slot.
    (afterAnchor : anchorBlock.slot < base.slot) (early : base.slot ≤ boundary)
    -- Each up-to-date honest head in the interval descends from the block.
    {first T : ℕ} (cover : HonestHeadsCover (e := e) root first T)
    -- No such chain has a later block through the first slot.
    (gap : HonestHeadsSkip (e := e) base.slot boundary first T)
    -- The deadline is this many milliseconds into the slot.
    {offset : UInt64} (offsetOk : getAttestationDueMs config fork = .ok offset)
    -- The deadline falls before the next slot.
    (inSlot : offset < config.SLOT_DURATION_MS)
    -- The voter is honest.
    {v : ValidatorIndex} (honest : v ∈ J)
    -- The voter sends its attestation at event `n`.
    {slot : Slot} {committee : CommitteeIndex} {deadline n : ℕ}
    {att : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt e v slot committee deadline n att indexed)
    -- The duty slot falls in the epoch.
    (inside : computeEpochAtSlot preset slot = epoch)
    -- The vote goes out at the attestation deadline.
    (due : IsAttestationDeadline fork config genesisTimeMs slot deadline)
    -- Coverage and the root assumptions apply at the deadline.
    (low : first ≤ deadline) (high : deadline < T) (bound : deadline ≤ time) :
    -- The vote names its duty slot.
    att.data.slot = slot ∧
      -- The vote targets the covered root in this epoch.
      att.data.target = { epoch, root } ∧
      -- The state at the boundary comes from the observed block state.
      ∃ checkpoint, lookaheadState config checks base boundary = .ok checkpoint ∧
        -- The source is the justified checkpoint at the boundary.
        att.data.source = checkpoint.currentJustifiedCheckpoint ∧
        -- That state reads the voter alone in the attestation it sends.
        getAttestingIndices checkpoint att = .ok [v] := by
  have slotEq := (vote.data_head initial (UInt64.le_of_eq anchorSlot) start honest
    due offsetOk inSlot).1
  -- The sending store and the observer agree on the covered block.
  have agree := (e.blocksAgree_or_collision time).resolve_right noCollision
    v honest u holder n m (vote.atTime ▸ bound) observed
  have reachable := e.reachable (fun w hw => (start w hw) ▸ Store.Reachable.anchor initial)
    m u holder
  obtain ⟨block, known⟩ := reachable.known_of_blockState held
  have atRoot := reachable.blockState_slot_eq anchorSlot known held
  -- Even on a resend, the sending store reads the vote from its own head.
  obtain ⟨target, state, checkpoint, found, look, source⟩ :=
    HonestVoteData.link_of_checkpoint initial start anchorSlot roots cover honest
      (vote.atTime ▸ vote.upToDate) (slotEq ▸ vote.honestData) (vote.atTime ▸ low)
      (vote.atTime ▸ high) (vote.atTime ▸ bound) (slotEq ▸ inside) boundaryOk afterAnchor early
      (fun b hb => by rw [agree root b block hb known, atRoot]) gap
  have same := e.blockStates_eq initial (start v honest) (start u holder) agree found held
  subst state
  refine ⟨slotEq, target, checkpoint, look, source, ?_⟩
  -- The send reads the same state, whether the checkpoint was cached or computed on demand.
  obtain ⟨cached, indexedState, saved, cachedOk, indexedOk, -⟩ := vote.reads
  obtain ⟨storedBase, firstSlot, stored, firstOk, cachedLook⟩ :=
    Execution.targetState_fixedChecks initial start honest saved cachedOk
  rw [target] at stored firstOk
  rw [found, Option.some.injEq] at stored
  rw [boundaryOk, Except.ok.injEq] at firstOk
  subst storedBase firstSlot
  rw [look, Except.ok.injEq] at cachedLook
  subst indexedState
  obtain ⟨signers, read, array⟩ := getAttestingIndices_of_getIndexedAttestation indexedOk
  have alone := vote.alone
  simp only [array] at alone
  rw [read, alone]

/-- An honest vote at its deadline in an anchored epoch has the link of the boundary block. -/
theorem AnchoredEpoch.link_of_vote {epoch : Epoch} {root : Root}
    {boundaryState : BeaconState preset fork}
    -- All up-to-date honest heads descend from the boundary block throughout the voting period.
    (anchored : AnchoredEpoch e epoch root boundaryState)
    -- The voter is honest.
    {v : ValidatorIndex} (honest : v ∈ J)
    -- The voter sends its attestation at event `n`.
    {slot : Slot} {committee : CommitteeIndex} {deadline n : ℕ}
    {att : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    (vote : VoteAt e v slot committee deadline n att indexed)
    -- The duty slot falls in the epoch.
    (inside : computeEpochAtSlot preset slot = epoch)
    -- The send time is the attestation deadline of that slot.
    (due : IsAttestationDeadline fork config genesisTimeMs slot deadline) :
    -- The vote names the duty slot.
    att.data.slot = slot ∧
      -- Its target is the boundary block.
      att.data.target = { epoch, root } ∧
      -- Its source is the justified checkpoint of that block's state.
      att.data.source = boundaryState.currentJustifiedCheckpoint ∧
      -- The boundary state reads the voter alone in the original message.
      getAttestingIndices boundaryState att = .ok [v] := by
  obtain ⟨anchor, initial, start⟩ := anchored.start
  obtain ⟨offset, offsetOk, inSlot, cover⟩ := anchored.coverage
  obtain ⟨time, horizon, roots, noCollision, u, holder, m, observed, held⟩ :=
    anchored.boundaryObserved
  -- Every deadline of this epoch falls in the covered interval.
  have due' := due
  obtain ⟨beginTime, offset', beginOk, offsetOk', atDeadline⟩ := due'
  rw [offsetOk, Except.ok.injEq] at offsetOk'
  subst offset'
  obtain ⟨beginTime', beginOk', beginNat, -⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_refl _) beginOk
  rw [beginOk, Except.ok.injEq] at beginOk'
  subst beginTime'
  have boundary := anchored.boundary
  rw [← inside] at boundary
  obtain ⟨low, high⟩ := computeStartSlotAtEpoch_le_lt
    (UInt64.lt_iff_toNat_lt.mpr preset.slotsPerEpoch_toNat_pos) boundary
  have lo := Nat.mul_le_mul_right config.SLOT_DURATION_MS.toNat low
  have hi := Nat.mul_le_mul_right config.SLOT_DURATION_MS.toNat high
  rw [Nat.succ_mul] at hi
  have := UInt64.lt_iff_toNat_lt.mp inSlot
  obtain ⟨slotEq, target, checkpoint, look, source, single⟩ := vote.link_of_checkpoint
    initial start anchored.anchorSlot roots noCollision holder observed held anchored.boundary
    anchored.afterAnchor (UInt64.le_refl _) cover HonestHeadsSkip.refl
    offsetOk inSlot honest inside due (by omega) (by omega) (by omega)
  -- A block at the first slot already has the state at the boundary.
  have eq := ((lookaheadState_eq_ok_iff.mp look).resolve_left
    (fun h => (UInt64.lt_irrefl _) h.1)).2
  subst checkpoint
  exact ⟨slotEq, target, source, single⟩

end EthLib.Consensus.Models.Network
