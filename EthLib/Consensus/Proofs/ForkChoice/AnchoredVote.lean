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

The boundary block fixes both ends of the vote, as in [Gasper, Definition 4.7][gasper].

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
      ((e.world m).state u).blockStates[root]? = some ⟨fork, boundaryState⟩

variable {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
  genesisTimeMs) J}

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
      getAttestingIndices config boundaryState att = .ok [v] := by
  obtain ⟨anchor, initial, start⟩ := anchored.start
  obtain ⟨offset, offsetOk, inSlot, cover⟩ := anchored.coverage
  obtain ⟨time, horizon, roots, noCollision, u, holder, m, observed, held⟩ :=
    anchored.boundaryObserved
  have slotEq := (vote.data_head initial (UInt64.le_of_eq anchored.anchorSlot) start honest
    due offsetOk inSlot).1
  -- The voter may have signed the data before sending this copy.
  obtain ⟨sent, signed⟩ := vote.signed_sent initial start honest
  obtain ⟨k, -, duty⟩ := e.exists_maySign_of_signed sent signed honest
  have epochEq : computeEpochAtSlot preset att.data.slot = epoch := slotEq ▸ inside
  -- The signing deadline falls inside the covered interval.
  have signedAt := duty
  obtain ⟨_, -, ⟨beginTime, offset', beginOk, offsetOk', atDeadline⟩, -⟩ := signedAt
  rw [offsetOk, Except.ok.injEq] at offsetOk'
  subst offset'
  obtain ⟨beginTime', beginOk', beginNat, -⟩ :=
    exists_timeAtSlotMs_of_le (UInt64.le_refl _) beginOk
  rw [beginOk, Except.ok.injEq] at beginOk'
  subst beginTime'
  have boundary := anchored.boundary
  rw [← epochEq] at boundary
  obtain ⟨low, high⟩ := computeStartSlotAtEpoch_le_lt
    (UInt64.lt_iff_toNat_lt.mpr preset.slotsPerEpoch_toNat_pos) boundary
  have lo := Nat.mul_le_mul_right config.SLOT_DURATION_MS.toNat low
  have hi := Nat.mul_le_mul_right config.SLOT_DURATION_MS.toNat high
  rw [Nat.succ_mul] at hi
  have := UInt64.lt_iff_toNat_lt.mp inSlot
  have bound : (e.world k).time ≤ time := by omega
  -- The witness and the signer agree on the boundary block and hence its state.
  have agree := (e.blocksAgree_or_collision time).resolve_right noCollision
    v honest u holder k m bound observed
  have reachable := e.reachable (fun w hw => (start w hw) ▸ Store.ReachableAt.anchor initial)
    m u holder
  obtain ⟨block, known⟩ := reachable.known_of_blockState held
  have atBoundary := reachable.blockState_slot_eq anchored.anchorSlot known held
  obtain ⟨target, state, found, source⟩ := link_of_anchored_duty initial start anchored.anchorSlot
    roots cover honest duty (by omega) (by omega) bound epochEq anchored.boundary
    anchored.afterAnchor fun b hb => by
      rw [atBoundary, ← agree root _ block hb known, ForkedBeaconBlock.slot_mk]
  have same := e.blockStates_eq initial (start v honest) (start u holder) agree found held
  refine ⟨slotEq, target, same ▸ source, ?_⟩
  -- The original signature and the send are at the same deadline, even on a resend.
  have sendTime : (e.world n).time = (e.world k).time := by
    obtain ⟨startTime, dueMs, startOk, dueOk, atSend⟩ := due
    rw [slotEq] at beginOk
    rw [beginOk, Except.ok.injEq] at startOk
    rw [offsetOk, Except.ok.injEq] at dueOk
    rw [vote.atTime, atSend, ← startOk, ← dueOk, atDeadline]
  -- The voter's cached target comes from the same boundary block.
  obtain ⟨cached, checkpoint, saved, cachedOk, signed, later⟩ := vote.reads
  have look := Execution.targetState_fixedChecks initial start honest saved cachedOk
  rw [target] at look
  obtain ⟨base, first, stored, firstOk, read⟩ := Store.forkedBlockStateAtEpoch_ok_iff.mp look
  have atSend := (e.blocksAgree_or_collision time).resolve_right noCollision
    v honest u holder n m (sendTime ▸ bound) observed
  -- The stores reach their blocks from the anchor, so they hold states of its fork.
  obtain ⟨baseState, rfl⟩ : ∃ baseState, base = ⟨fork, baseState⟩ := by
    have voterReach := e.reachable (fun w hw => (start w hw) ▸ Store.ReachableAt.anchor initial)
      n v honest
    obtain ⟨block', known'⟩ := voterReach.known_of_blockState stored
    obtain ⟨block', rfl⟩ := voterReach.block_of_fork known'
    obtain ⟨baseState, found', -⟩ := voterReach.blockStatesFromParents known'
    exact ⟨baseState, Option.some.inj (stored.symm.trans found')⟩
  have baseEq := e.blockStates_eq initial (start v honest) (start u holder) atSend stored held
  subst baseEq
  -- Looking ahead to the slot of the state leaves it unchanged.
  rw [anchored.boundary, Except.ok.injEq] at firstOk
  subst first
  have eq := (read.resolve_right fun h => (UInt64.lt_irrefl _) h.1).2
  subst checkpoint
  have alone := vote.alone
  by_cases before : fork < .pq
  · obtain ⟨indexedOk, -⟩ := signed before
    obtain ⟨signers, read, array⟩ := getAttestingIndices_of_getIndexedAttestation indexedOk
    simp only [array] at alone
    rw [read, alone]
  · rw [(later (Nat.le_of_not_lt before)).1, alone]

end EthLib.Consensus.Models.Network
