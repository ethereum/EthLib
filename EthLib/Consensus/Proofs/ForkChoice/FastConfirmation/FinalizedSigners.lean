module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalSigners

/-!
# Signers of later finalized checkpoints

A store's finalized checkpoint after the anchor was justified by one count of votes.

That count passed only if voters with two thirds of the active stake voted for it.

Each of them signed the vote in a sent message, and each honest one could sign it.

An honest signer had the finalized block on the chain of its own head.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- Voters with two thirds of the active stake voted for an honest store's finalized checkpoint. -/
theorem Execution.finalized_quorum_signers {g : ForkedBeaconState preset} {horizon : Epoch}
    {last : ℕ} {anchor : Store preset fork}
    -- Honest stores start at the anchor store, built from the anchor at the start of an epoch.
    (anchorCtx : AnchorCtx (e := e) anchor)
    -- The anchor state's latest header has the slot, proposer, parent and body of the anchor block.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The state root of that header is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The least inclusion delay of an attestation is at least one slot.
    (delay : preset.InclusionDelayPositive)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- A run leads from the state `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Through `last`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- Through `last`, honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) last)
    -- Through `last`, every held honest state is before the next fork.
    (heldEarly : HeldStatesBeforeUpgrade (e := e) last)
    -- Through `last`, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- Through `last`, every run to a held honest state meets the stake floor of direct safety.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    -- Through `last`, eligible held states have more than 3/2 of one increment in active stake.
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    {w : ValidatorIndex}
    -- The validator `w` is honest.
    (honest : w ∈ J) {k : ℕ}
    -- The time of event `k` is at most `last`.
    (inTime : (e.world k).time ≤ last) {store : Store preset fork}
    -- At event `k`, the validator `w` holds the store `store`.
    (atEvent : (e.world k).state w = store) {slot : Slot}
    -- The current slot of that store is `slot`.
    (slotOk : store.getCurrentSlot config = .ok slot) :
    -- Its finalized checkpoint is the anchor's.
    (store.finalizedCheckpoint.epoch = getCurrentEpoch anchorState ∧
      SszType.hashTreeRoot anchorBlock = .ok store.finalizedCheckpoint.root) ∨
    -- Or the store holds a state `base` for some block `root`.
    ∃ (root : Root) (base state : BeaconState preset fork) (total : Gwei)
      (signers : Finset ValidatorIndex),
      store.blockStates[root]? = some base ∧
      -- The state `state` is `base`, or `base` processed to a slot at most that of a held child.
      (state = base ∨
        ∃ (reachedSlot : Slot) (childRoot : Root) (child : BeaconBlock preset fork),
        store.blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
        reachedSlot ≤ child.slot ∧ processSlots config checks base reachedSlot = .ok state) ∧
      -- The store's walk from `root` reaches the finalized root at the finalized epoch.
      store.getCheckpointBlock root store.finalizedCheckpoint.epoch =
        .ok store.finalizedCheckpoint.root ∧
      -- The epoch of `state` is the finalized epoch or the epoch after it.
      store.finalizedCheckpoint.epoch.toNat ≤ (getCurrentEpoch state).toNat ∧
      (getCurrentEpoch state).toNat ≤ store.finalizedCheckpoint.epoch.toNat + 1 ∧
      -- The total active balance of `state` is `total`.
      getTotalActiveBalance state = .ok total ∧
      -- The signers are quorum voters of `state`: unslashed, active now or in the last epoch.
      signers ⊆ quorumVoters state ∧
      -- They hold at least two thirds of `total`.
      2 * total.toNat ≤ 3 * stake (fun v => balanceAt state v.toNat) signers ∧
      -- Each signer has a vote for the finalized checkpoint, of a slot before the store's slot.
      ∀ v ∈ signers, ∃ data, data.target = store.finalizedCheckpoint ∧ data.slot < slot ∧
        -- A message sent by event `k` signs that vote.
        (∃ m ∈ (e.world k).sent,
          (v, data) ∈ statements config checks anchorState anchorBlock m) ∧
        -- An honest signer could sign it at an earlier event, from its store of then.
        (v ∈ J → ∃ i < k,
          MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
            (e.world i).time ((e.world i).view v) ((e.world i).state v) data ∧
          -- That store's walk from its head reaches the finalized root at the finalized epoch.
          ∃ head, ((e.world i).state v).getHead config = .ok head ∧
            ((e.world i).state v).getCheckpointBlock head.root
              store.finalizedCheckpoint.epoch = .ok store.finalizedCheckpoint.root) := by
  classical
  subst atEvent
  obtain ⟨anchored, anchorSlot, boundary, start⟩ := anchorCtx
  have forward := e.forwardReachableWith
    (fun u hu => (start u hu) ▸ Store.ForwardReachableWith.anchor anchored)
  have reached := forward k w honest
  obtain ⟨sound, early, -⟩ := DirectSafety.run_justified_separated pre genesis
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := parameters.slots; omega
  have window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
    have := parameters.roots; omega
  have apart := parameters.lookahead
  by_cases low : ((e.world k).state w).finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState
  · exact .inl (reached.reachable.finalized_eq_anchor_of_epoch_le low)
  right
  have later := UInt64.not_le.mp low
  -- One count justified the finalized checkpoint, and reads it on the store's walk.
  obtain ⟨root, base, counted, pulled, held, shape, pulledOk, pulledC, changed⟩ :=
    reached.finalized_counted sound later
  have moved : pulled.currentJustifiedCheckpoint ≠ counted.currentJustifiedCheckpoint :=
    fun same => changed (same.symm.trans pulledC)
  obtain ⟨anchorPending, anchorFlags⟩ :=
    DirectSafety.inherited_participation pre Run.nil parameters genesis
  obtain ⟨countedLater, countedUpper, countedLower, walk, backed⟩ :=
    reached.counted_reads anchorSlot anchorHeader anchorZero (roots w honest k inTime) positive
      window apart anchorFlags anchorPending early later held shape pulledOk pulledC changed
  obtain ⟨total, totalOk⟩ : ∃ total, getTotalActiveBalance counted = .ok total := by
    rcases processJustificationAndFinalization_reads pulledOk with ⟨-, same⟩ |
      ⟨-, _, _, total, _, _, _, _, totalOk, _, _, -⟩
    · exact (moved (same ▸ rfl)).elim
    · exact ⟨total, totalOk⟩
  -- The finalized epoch is at most the justified one, so the count is within the horizon.
  have epochOk : ((e.world k).state w).getCurrentStoreEpoch config =
      .ok (computeEpochAtSlot preset slot) := by
    simp [Store.getCurrentStoreEpoch, slotOk, bind, Except.bind, pure, Except.pure]
  have finalizedLe := UInt64.le_iff_toNat_le.mp (UInt64.le_trans
    (reached.reachable.finalized_le_justified sound)
    (UInt64.le_trans (reached.forwardReachable.justified_epoch_le_current sound slots
      (UInt64.le_of_eq anchorSlot) epochOk).1 (bounded w honest k _ inTime epochOk)))
  have large := e.counted_stake_large anchored start anchorSlot genesis pre absent heldEarly enough
    terminal honest inTime held shape countedLater (by omega)
  -- The count reads the registry and balances of the state before its cached slot.
  obtain ⟨state, stateShape, sameEpoch, stateTotal, sameStake⟩ :
    ∃ state : BeaconState preset fork,
      (state = base ∨
        ∃ (reachedSlot : Slot) (childRoot : Root) (child : BeaconBlock preset fork),
        ((e.world k).state w).blocks[childRoot]? = some child ∧ child.parentRoot = root ∧
        reachedSlot ≤ child.slot ∧ processSlots config checks base reachedSlot = .ok state) ∧
      getCurrentEpoch state = getCurrentEpoch counted ∧
      getTotalActiveBalance state = .ok total ∧
      ∀ p : ValidatorIndex → Prop, stake (fun v => balanceAt counted v.toNat)
          {v ∈ quorumVoters counted | p v} =
        stake (fun v => balanceAt state v.toNat) {v ∈ quorumVoters state | p v} := by
    rcases shape with rfl | ⟨state, childRoot, child, childFound, parent, before, path, -,
      countedOk⟩
    · exact ⟨counted, .inl rfl, rfl, totalOk, fun _ => rfl⟩
    · obtain ⟨_, rfl⟩ := processSlot_ok countedOk
      refine ⟨state, ?_, rfl, totalOk, fun _ => rfl⟩
      rcases path with rfl | ⟨reachedSlot, slotsOk⟩
      · exact .inl rfl
      · have slotLe : reachedSlot ≤ child.slot := by
          rw [← (processSlots_slot slotsOk).2]
          exact UInt64.le_of_lt before
        exact .inr ⟨reachedSlot, childRoot, child, childFound, parent, slotLe, slotsOk⟩
  refine ⟨root, base, state, total, {v ∈ quorumVoters state | ∃ data,
      (v, data) ∈ ((e.world k).state w).votesBelow config checks root ∧
        data.target = ((e.world k).state w).finalizedCheckpoint},
    held, stateShape, walk, sameEpoch ▸ countedLower, sameEpoch ▸ countedUpper, stateTotal,
    Finset.filter_subset _ _, ?_, ?_⟩
  · -- The count passed, so the voters outside the set of signers hold less than two thirds.
    rw [← sameStake]
    by_contra short
    obtain ⟨_, vote, member, unsigned, -, target⟩ :=
      processJustificationAndFinalization_exists_voter
        (fun v => ¬ ∃ data, (v, data) ∈ ((e.world k).state w).votesBelow config checks root ∧
          data.target = ((e.world k).state w).finalizedCheckpoint) backed.1 backed.2 large
        (fun other otherOk => by
          cases Except.ok.inj (totalOk.symm.trans otherOk)
          simp only [not_not]
          exact Nat.lt_of_not_le short) pulledOk moved
    rw [pulledC] at target
    rcases member with earlier | below
    · have : vote.2.target.epoch ≤ getCurrentEpoch anchorState := earlier
      rw [target] at this
      exact absurd this (UInt64.not_le.mpr later)
    · exact unsigned ⟨vote.2, below, target⟩
  · -- Each vote below the counting root is a statement of a sent message.
    intro v member
    obtain ⟨-, data, below, target⟩ := Finset.mem_filter.mp member
    obtain ⟨m, sent, signed, before⟩ := e.exists_sent_of_votesBelow anchored start anchorSlot
      slots positive apart delay honest (absent w honest k inTime) below
      (by rw [target]; exact walk) slotOk
    refine ⟨data, target, before, ⟨m, sent, signed⟩, fun good => ?_⟩
    -- An honest signer signed it under its duty, from a store whose head reads the target.
    obtain ⟨i, earlierEvent, duty⟩ := e.exists_maySign_of_signed sent signed good
    obtain ⟨_, -, -, -, -, made, -⟩ := id duty
    have earlier := (e.monotone_time (Nat.le_of_lt earlierEvent)).trans inTime
    obtain ⟨_, known⟩ := reached.reachable.finalized_known sound
      (UInt64.le_of_eq anchorSlot) positive window
      (Execution.anchor_stateRoot_nonzero anchored start roots honest inTime)
    obtain ⟨head, headOk, read⟩ := made.target_read (forward i v good).reachable anchorSlot
      boundary (roots v good i earlier) reached.reachable (by rw [target]; exact known)
    rw [target] at read
    exact ⟨i, earlierEvent, duty, head, headOk, read⟩

end EthLib.Consensus.Models.Network
