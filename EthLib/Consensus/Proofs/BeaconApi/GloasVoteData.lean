module

public import EthLib.Consensus.Proofs.BeaconApi.ValidatorDataReachable
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
import EthLib.Consensus.Proofs.BeaconApi.DebugReachable
public import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.Time
import Batteries.Data.UInt

/-!
# Proofs: a Gloas mainnet node always serves validator vote data

On mainnet at Gloas, a reachable store has a head and advances empty slots up to the current slot.

Neither attestation data nor payload attestation data fails with code 500.
-/

@[expose] public section

namespace EthLib.Consensus


open EthLib EthLib.Consensus EthLib.Base EthLib.Base.Uint64 EthLib.Consensus.Models


section Part1

open EthLib.Serialization.Ssz

/-
# Active equivocators have a place in the justified state of a reachable store

From Gloas the weak-head test reads the justified balance of each equivocator in a held committee.

The read fails when the justified registry has no such index.

A held block reads, on its chain, the finalized checkpoint of the store that first held it.

Without accountable stake the justified checkpoint reads it too, so both registries grow from it.
-/

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- A held block reads the finalized checkpoint of its store when that comes from its state. -/
private theorem read_of_held {store : Store preset}
    -- Premise.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- Premise.
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Premise.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- Premise.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Premise.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Premise.
    (nonzero : SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    {root : Root} {state : BeaconState preset fork}
    -- Premise.
    (held : store.blockStates[root]? = some ⟨fork, state⟩)
    -- Premise.
    (own : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch →
      store.finalizedCheckpoint = state.finalizedCheckpoint ∨
        ∃ pulled, processJustificationAndFinalization config state = .ok pulled ∧
          store.finalizedCheckpoint = pulled.finalizedCheckpoint) :
    -- Conclusion.
    store.getCheckpointBlock fork root store.finalizedCheckpoint.epoch =
      .ok store.finalizedCheckpoint.root := by
  by_cases later : getCurrentEpoch anchorState < store.finalizedCheckpoint.epoch
  · have member : store.finalizedCheckpoint ∈ [state.currentJustifiedCheckpoint,
          state.previousJustifiedCheckpoint, state.finalizedCheckpoint] ∨
        ∃ pulled, processJustificationAndFinalization config state = .ok pulled ∧
          store.finalizedCheckpoint ∈ [pulled.currentJustifiedCheckpoint,
            pulled.previousJustifiedCheckpoint, pulled.finalizedCheckpoint] := by
      rcases own later with same | ⟨pulled, ok, same⟩
      · exact .inl (by simp [same])
      · exact .inr ⟨pulled, ok, by simp [same]⟩
    rcases reachable.getCheckpointBlock_of_blockState sound (UInt64.le_of_eq anchorSlot) positive
      window held member later with ⟨read, -⟩ | zero
    · exact read
    · exact absurd zero nonzero
  · obtain ⟨epochEq, hashed⟩ := reachable.finalized_eq_anchor_of_epoch_le (UInt64.not_lt.mp later)
    obtain ⟨block, found⟩ := reachable.known_of_blockState held
    rw [epochEq]
    exact reachable.getCheckpointBlock_anchor anchorSlot boundary unknown found hashed

/-- An earlier store of the same history, whose maps the later store extends. -/
private def Before (config : Config) (checks : SignatureChecks)
    (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) (earlier store : Store preset) : Prop :=
  earlier.ForwardReachableWith config checks anchorState anchorBlock ∧
    (∀ {r : Root} {b : ForkedBeaconBlock preset},
      earlier.blocks[r]? = some b → store.blocks[r]? = some b) ∧
    (∀ {r : Root} {s : ForkedBeaconState preset},
      earlier.blockStates[r]? = some s → store.blockStates[r]? = some s) ∧
    earlier.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch

/-- Each held block reads, on its own chain, a finalized checkpoint of an earlier store. -/
private theorem read_earlier {store : Store preset}
    -- Premise.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- Premise.
    (sound : Invariant anchorState) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Premise.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Premise.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Premise.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Premise.
    (nonzero : SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0)) :
    -- Conclusion.
    store.blocks[anchorBlock.parentRoot]? = none →
    ∀ {root : Root} {state : BeaconState preset fork},
      store.blockStates[root]? = some ⟨fork, state⟩ →
      ∃ earlier, Before config checks anchorState anchorBlock earlier store ∧
        -- First conjunct.
        earlier.getCheckpointBlock fork root earlier.finalizedCheckpoint.epoch =
          .ok earlier.finalizedCheckpoint.root ∧
        -- Second conjunct.
        state.finalizedCheckpoint.epoch ≤ earlier.finalizedCheckpoint.epoch := by
  -- A step that keeps the maps passes the claim on.
  have quiet : ∀ {a b : Store preset}, a.CheckpointsAdvance b → b.blocks = a.blocks →
      b.blockStates = a.blockStates →
      (a.blocks[anchorBlock.parentRoot]? = none →
        ∀ {root : Root} {state : BeaconState preset fork},
        a.blockStates[root]? = some ⟨fork, state⟩ →
        ∃ earlier, Before config checks anchorState anchorBlock earlier a ∧
          earlier.getCheckpointBlock fork root earlier.finalizedCheckpoint.epoch =
            .ok earlier.finalizedCheckpoint.root ∧
          state.finalizedCheckpoint.epoch ≤ earlier.finalizedCheckpoint.epoch) →
      b.blocks[anchorBlock.parentRoot]? = none →
        ∀ {root : Root} {state : BeaconState preset fork},
        b.blockStates[root]? = some ⟨fork, state⟩ →
        ∃ earlier, Before config checks anchorState anchorBlock earlier b ∧
          earlier.getCheckpointBlock fork root earlier.finalizedCheckpoint.epoch =
            .ok earlier.finalizedCheckpoint.root ∧
          state.finalizedCheckpoint.epoch ≤ earlier.finalizedCheckpoint.epoch := by
    intro a b advance blocks states ih unknown root state held
    obtain ⟨earlier, ⟨one, two, three, four⟩, rest⟩ := ih (blocks ▸ unknown) (states ▸ held)
    exact ⟨earlier, ⟨one, fun f => blocks ▸ two f, fun f => states ▸ three f,
      UInt64.le_trans four advance.2.epoch_le⟩, rest⟩
  induction reached with
  | @anchor store made =>
    intro unknown root state held
    have forward : store.ForwardReachableWith config checks anchorState anchorBlock := .anchor made
    refine ⟨store, ⟨forward, id, id, UInt64.le_refl _⟩, ?_,
      (forward.reachable.ordered_finalized sound).2 held⟩
    refine read_of_held forward.reachable sound anchorSlot boundary unknown positive window
      nonzero held fun later => absurd later ?_
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    rw [anchorRun.finalizedCheckpointOk]
    exact UInt64.lt_irrefl _
  | tick _ _ a ih =>
    exact quiet (Store.onTick_frame a).2.1 (Store.onTick_frame a).2.2.1
      (Store.onTick_frame a).2.2.2 ih
  | attestation _ a ih =>
    exact quiet (Store.onAttestation_frame a).1 (Store.onAttestation_frame a).2.1
      (Store.onAttestation_frame a).2.2.1 ih
  | attesterSlashing _ a ih =>
    exact quiet (Store.onAttesterSlashing_frame a).1 (Store.onAttesterSlashing_frame a).2.1
      (Store.onAttesterSlashing_frame a).2.2.1 ih
  | payloadAttestation _ a ih =>
    have f := (Store.onPayloadAttestationMessage_onlyPtcVotes a).frame
    exact quiet f.1 f.2.1 f.2.2 ih
  | envelope _ a ih =>
    have f := Store.onExecutionPayloadEnvelope_frame a
    exact quiet f.1 f.2.1 f.2.2 ih
  | @block old new sources signed previous added ih =>
    intro unknown root state held
    have reached : new.ForwardReachableWith config checks anchorState anchorBlock :=
      previous.block added
    have grows := fun {r : Root} {b : ForkedBeaconBlock preset}
      (f : old.blocks[r]? = some b) => Store.onBlock_blocks_of_found added f
    have unknownOld : old.blocks[anchorBlock.parentRoot]? = none := by
      cases f : old.blocks[anchorBlock.parentRoot]? with
      | none => rfl
      | some b => rw [grows f] at unknown; cases unknown
    rcases Store.onBlock_pulledUp added with same | ⟨blockRoot, inserted, pulled, base, clock,
        hashed, fresh, blocks, states, run, -, -, baseFinalized, -, moved⟩
    · subst same
      exact ih unknown held
    have keeps : ∀ {r : Root} {s : ForkedBeaconState preset},
        old.blockStates[r]? = some s → new.blockStates[r]? = some s := by
      intro r s f
      have other : r ≠ blockRoot := by
        rintro rfl
        obtain ⟨b, known⟩ := previous.reachable.known_of_blockState f
        exact fresh (by rw [Std.TreeMap.contains_eq_isSome_getElem?, known]; rfl)
      rw [states, getElem?_insert_root, ite_eq_right (Ne.symm other)]
      exact f
    have advance := Store.onBlock_checkpointsAdvance added
    have heldAt := held
    rw [states, getElem?_insert_root] at heldAt
    split at heldAt
    swap
    · obtain ⟨earlier, ⟨one, two, three, four⟩, rest⟩ := ih unknownOld heldAt
      exact ⟨earlier, ⟨one, fun f => grows (two f), fun f => keeps (three f),
        UInt64.le_trans four advance.2.epoch_le⟩, rest⟩
    rename_i same
    cases heldAt
    subst same
    refine ⟨new, ⟨reached, id, id, UInt64.le_refl _⟩, ?_,
      (reached.reachable.ordered_finalized sound).2 held⟩
    have adopted : new.finalizedCheckpoint = base.finalizedCheckpoint ∨
        new.finalizedCheckpoint = pulled.finalizedCheckpoint := by
      rcases moved with ⟨-, eq⟩ | ⟨-, eq⟩ <;> rw [eq]
      · exact (Store.updateCheckpoints_finalizedCheckpoint _ _ _).imp_left
          (·.trans (by simp))
      · exact .inl (by simp)
    have own := read_of_held reached.reachable sound anchorSlot boundary unknown positive window
      nonzero held
    rcases adopted with eq | eq
    swap
    · exact own fun _ => .inr ⟨pulled, run, eq⟩
    rcases baseFinalized with kept | eq'
    swap
    · exact own fun _ => .inl (eq.trans eq')
    -- The finalized checkpoint is that of the store before, which the parent reads.
    rw [eq, kept]
    obtain ⟨-, ⟨finalizedSlot, startOk, lt⟩, parentRead⟩ := Store.onBlock_checks hashed fresh added
    rcases Store.onBlock_same_or_insert added with same | ⟨-, -, -, -, pre, -, preFound, -, -⟩
    · exact absurd (by rw [← same, blocks]; simp) fresh
    obtain ⟨parent, parentKnown⟩ := previous.reachable.known_of_blockState preFound
    have found : new.blocks[blockRoot]? = some ⟨fork, signed.message⟩ := by
      rw [blocks]
      simp
    have parentFound := grows parentKnown
    have parentLower := reached.reachable.parentsBelow (UInt64.le_of_eq anchorSlot) unknown _ _ _
      found parentFound
    have step := Store.getAncestor_step (fork := fork) (node := ⟨blockRoot, .pending⟩) found
      (UInt64.not_le.mpr lt) parentFound parentLower
    have unfoldRead : ∀ r, new.getCheckpointBlock fork r old.finalizedCheckpoint.epoch =
        (·.root) <$> new.getAncestor fork ⟨r, .pending⟩ finalizedSlot := by
      intro r
      simp only [Store.getCheckpointBlock, startOk, Except.mapError, bind, Except.bind]
      rfl
    rw [unfoldRead, step, Store.getAncestor_root _ .pending, ← unfoldRead]
    exact Store.getCheckpointBlock_of_blocks grows parentRead

/-- When the justified chain reads the finality of each earlier store, equivocators have a place. -/
private theorem registered_of_family {store : Store preset}
    -- Premise.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- Premise.
    (sound : Invariant anchorState) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Premise.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- Premise.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Premise.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The anchor block has a nonzero state root.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- Premise.
    (family : ∀ earlier, Before config checks anchorState anchorBlock earlier store →
      store.getCheckpointBlock fork store.justifiedCheckpoint.root
        earlier.finalizedCheckpoint.epoch = .ok earlier.finalizedCheckpoint.root)
    {state : BeaconState preset fork}
    -- Premise.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, state⟩) :
    -- Conclusion.
    ActiveEquivocatorsRegistered store state := by
  have notZero : SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0) := by
    rw [reached.reachable.anchorState_root]
    exact fun eq => nonzero (Except.ok.inj eq)
  have finalLe := reached.reachable.finalized_le_justified sound
  intro root block held blockFound heldFound index _ validator present active
  obtain ⟨earlier, before, read, stateLe⟩ := read_earlier reached sound anchorSlot boundary
    positive window notZero unknown heldFound
  have sourceWalk := Store.getCheckpointBlock_of_blocks before.2.1 read
  have walk := family earlier before
  obtain ⟨base, target, baseFound, targetOk, advanced⟩ :=
    reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp stateOk)
  obtain ⟨justifiedBlock, justifiedFound⟩ := reached.reachable.known_of_blockState baseFound
  obtain ⟨startSlot, -, startOk, -, -, -⟩ := Store.isAncestor_of_getCheckpointBlock read
  have epochLe := UInt64.le_trans before.2.2.2 finalLe
  have bound : startSlot ≤ max justifiedBlock.slot target := by
    have one := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have two := (computeStartSlotAtEpoch_ok_iff.mp targetOk).2
    have le := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat
      (UInt64.le_iff_toNat_le.mp epochLe)
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_max]
    omega
  have ahead : lookaheadState config checks base target = .ok state :=
    lookaheadState_eq_ok_iff.mpr (by
      rcases advanced with ⟨le, same⟩ | ⟨lt, _, rfl, ok⟩
      · exact .inr ⟨le, same⟩
      · exact .inl ⟨lt, ok⟩)
  exact reached.registered_of_shared_checkpoint (UInt64.le_of_eq anchorSlot) sound
    (UInt64.lt_iff_toNat_lt.mpr positive) walk justifiedFound startOk bound baseFound ahead
    sourceWalk blockFound heldFound stateLe present active

end Part1

section Part2

/-
# The empty slots succeed on the states of a store

The states that a store holds are the ends of chains of blocks from its anchor state.

So the bounds of a chain hold at each of them, and the slots up to the current slot succeed.
-/

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/- ## The viable nodes -/

/-- A monadic flat map succeeds when it succeeds on each element. -/
private theorem flatMapM_exists_ok {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ ys, f x = .ok ys) → ∃ ys, xs.flatMapM f = .ok ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, each => by
    obtain ⟨first, firstOk⟩ := each x List.mem_cons_self
    obtain ⟨rest, restOk⟩ :=
      flatMapM_exists_ok (xs := xs) fun y member => each y (List.mem_cons_of_mem x member)
    rw [List.flatMapM_cons]
    simp only [firstOk, restOk, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩

/-- Before Gloas, the voting source of a held block reads, at most the store's current epoch. -/
private theorem getVotingSource_le
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (sound : Invariant anchorState) (slots : 0 < config.SLOT_DURATION_MS)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {epoch : Epoch}
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch) {root : Root}
    {block : ForkedBeaconBlock preset} (found : store.blocks[root]? = some block) :
    ∃ source, store.getVotingSource config root = .ok source ∧ source.epoch ≤ epoch := by
  have reachable := forward.reachable
  have holds : store.StatesHold fork := (reachable.ordered sound).2
  have pulledLe : ∀ {r : Root} {state pulled : BeaconState preset fork},
      store.blockStates[r]? = some ⟨fork, state⟩ →
        processJustificationAndFinalization config state = .ok pulled →
      pulled.currentJustifiedCheckpoint.epoch ≤ epoch := fun stateFound pulledOk =>
    UInt64.le_trans (processJustificationAndFinalization_invariant (holds stateFound).ordered
      (holds stateFound).settled pulledOk).2.2.1
      (forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ stateFound)
  have blockOk : store.block root = .ok block := Store.block_ok_iff.mpr found
  unfold Store.getVotingSource
  simp only [blockOk, epochOk, bind, Except.bind]
  split
  · have known : store.blocks.contains root := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
      rfl
    obtain ⟨checkpoint, entry⟩ :=
      Option.isSome_iff_exists.mp (reachable.unrealizedJustification_isSome known)
    simp only [entry]
    refine ⟨checkpoint, rfl, ?_⟩
    rcases reachable.unrealizedJustification_origin entry with ⟨same, anchorHeld⟩ |
      ⟨state, pulled, stateFound, pulledOk, rfl⟩
    · rw [same]
      exact forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ anchorHeld
    · exact pulledLe stateFound pulledOk
  · obtain ⟨_, atFork⟩ := reachable.block_of_fork found
    obtain ⟨state, stateFound, -⟩ := reachable.blockStatesFromParents (atFork ▸ found)
    simp only [Store.forkedBlockState_ok_iff.mpr stateFound, pure, Except.pure]
    refine ⟨_, rfl, ?_⟩
    exact UInt64.le_trans (UInt64.le_trans (holds stateFound).settled (getPreviousEpoch_le state))
      (forward.blockState_epoch_le_current slots anchorSlot epochOk _ _ stateFound)

/-- Before Gloas, the viability of a held leaf can be computed. -/
private theorem isViableLeaf_exists
    -- Premise.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- Premise.
    (sound : Invariant anchorState)
    -- Premise.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Premise.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {epoch : Epoch}
    -- Premise.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch)
    -- Premise.
    (room : epoch.toNat + 2 < 2 ^ 64) {node : ForkChoiceNode}
    -- Premise.
    {block : ForkedBeaconBlock preset} (found : store.blocks[node.root]? = some block)
    -- Premise.
    (finalOk : ∃ checkpoint,
      store.getCheckpointBlock fork node.root store.finalizedCheckpoint.epoch = .ok checkpoint) :
    -- Conclusion.
    ∃ viable, store.isViableLeaf config fork node = .ok viable := by
  obtain ⟨source, sourceOk, sourceLe⟩ :=
    getVotingSource_le forward sound slots anchorSlot epochOk found
  obtain ⟨checkpoint, checkpointOk⟩ := finalOk
  have boundOk : addChecked source.epoch 2 = .ok (source.epoch + 2) := addChecked_of_lt (by
    have := UInt64.le_iff_toNat_le.mp sourceLe
    simp only [UInt64.reduceToNat]
    omega)
  unfold Store.isViableLeaf
  simp only [epochOk, sourceOk, checkpointOk, boundOk, bind, Except.bind, Except.mapError]
  split <;> exact ⟨_, rfl⟩

/-- The viable nodes of a forward-reachable store can be computed. -/
private theorem getFilteredNodeTree_exists
    -- Premise.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- Premise.
    (sound : Invariant anchorState)
    -- Premise.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Premise.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- Premise.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- Premise.
    (history : 2 ≤ preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Premise.
    (justifiedHeld : ∃ block, store.blocks[store.justifiedCheckpoint.root]? = some block) :
    -- Conclusion.
    ∃ nodes, store.getFilteredNodeTree config fork = .ok nodes := by
  have reachable := forward.reachable
  have lower := reachable.parentsBelow anchorSlot unknown
  obtain ⟨current, currentOk, -, -⟩ := forward.slots_le_current slots anchorSlot
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  have epochNat : (computeEpochAtSlot preset current).toNat =
      current.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div]
  have currentLe := computeSlotAtTimeMs_le (mapError_ok_iff.mp currentOk)
  have epochLe : (computeEpochAtSlot preset current).toNat ≤
      (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
    rw [epochNat, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right currentLe
  have room : (computeEpochAtSlot preset current).toNat + 2 < 2 ^ 64 := by
    have := seeds
    omega
  have finalLe : store.finalizedCheckpoint.epoch ≤ computeEpochAtSlot preset current :=
    UInt64.le_trans (reachable.finalized_le_justified sound)
      (forward.justified_epoch_le_current sound slots anchorSlot epochOk).1
  have anchorLe : getCurrentEpoch anchorState ≤ store.finalizedCheckpoint.epoch := by
    rcases UInt64.le_total store.finalizedCheckpoint.epoch (getCurrentEpoch anchorState) with
      le | le
    · exact UInt64.le_of_eq (reachable.finalized_eq_anchor_of_epoch_le le).1.symm
    · exact le
  obtain ⟨boundary, boundaryOk⟩ : ∃ boundary,
      computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok boundary := by
    have fits : store.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      have le := UInt64.le_iff_toNat_le.mp finalLe
      have := Nat.div_mul_le_self current.toNat preset.SLOTS_PER_EPOCH.toNat
      have := current.toNat_lt
      calc _ ≤ (computeEpochAtSlot preset current).toNat * preset.SLOTS_PER_EPOCH.toNat :=
            Nat.mul_le_mul_right _ le
        _ < 2 ^ 64 := by rw [epochNat]; omega
    unfold computeStartSlotAtEpoch
    exact ⟨_, mulChecked_of_lt fits⟩
  have aboveAnchor : anchorBlock.slot ≤ boundary := by
    have floor := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) anchorState.slot
    refine UInt64.le_trans (le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch anchorBoundary
      anchorSlot floor) ?_
    rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp floor).2,
      (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2]
    exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp anchorLe)
  obtain ⟨anchorRoot, -, anchorFound⟩ := reachable.anchor_known
  have orphansLe : ∀ (root : Root) (orphan : ForkedBeaconBlock preset),
      store.blocks[root]? = some orphan → store.blocks[orphan.parentRoot]? = none →
      orphan.slot ≤ boundary := fun _ _ found orphan =>
    UInt64.le_trans (reachable.orphans_le anchorSlot found orphan anchorFound)
      aboveAnchor
  suffices held : ∀ (node : ForkChoiceNode) (block : ForkedBeaconBlock preset),
      store.blocks[node.root]? = some block →
      ∃ nodes, store.filterNodeTree config fork node = .ok nodes by
    obtain ⟨block, found⟩ := justifiedHeld
    exact held _ block found
  intro node
  induction hrank : store.nodeRank node using Nat.strong_induction_on generalizing node with
  | _ rank ih =>
  intro block found
  obtain ⟨children, childrenOk, heldChildren⟩ := Store.getNodeChildren_held lower found
  rw [Store.filterNodeTree, childrenOk]
  simp only [bind, Except.bind]
  split
  · obtain ⟨ancestor, walk⟩ := Store.getAncestor_ok_of_orphans_le (fork := fork) lower orphansLe
      (node := ⟨node.root, .pending⟩) found
    obtain ⟨viable, viableOk⟩ := isViableLeaf_exists forward sound slots
      anchorSlot epochOk room found ⟨ancestor.root, by
        simp [Store.getCheckpointBlock, boundaryOk, walk, Except.mapError, bind, Except.bind,
          pure, Except.pure]⟩
    simp only [viableOk]
    exact ⟨_, rfl⟩
  · -- Each child is held, above its parent, so it ranks lower and recurses.
    have each : ∀ child ∈ children, ∃ below,
        (if _lower : store.nodeRank child < store.nodeRank node then
          store.filterNodeTree config fork child
        else throw (.parentSlotNotLower child.root)) = .ok below := by
      intro child member
      obtain ⟨childBlock, childFound, lowerRank⟩ := heldChildren child member
      simp only [lowerRank, ↓reduceDIte]
      exact ih _ (hrank ▸ lowerRank) child rfl childBlock childFound
    obtain ⟨viable, viableOk⟩ := flatMapM_exists_ok each
    simp only [viableOk]
    exact ⟨_, rfl⟩

/- ## The chain of a held state -/

/-- The chain of blocks from the anchor state to a held state. -/
private theorem chain_of_held {limits : BlockLimits}
    -- Premise.
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- Premise.
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Premise.
    (consensus : fork.consensus = fork) {current : Slot}
    -- Premise.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- Premise.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Premise.
    (pq : current.toNat / preset.SLOTS_PER_EPOCH.toNat < config.PQ_FORK_EPOCH.toNat)
    -- Premise.
    (bounded : ∀ (root : Root) (block : BeaconBlock preset fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock →
        BlockBounded limits block.body)
    -- Premise.
    (signers : ∀ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        SignersAtEnds config .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    -- Premise.
    {root : Root} {state : BeaconState preset fork}
    -- Premise.
    (held : store.blockStates[root]? = some ⟨fork, state⟩) :
    -- Conclusion.
    ∃ count spent, ChainReaches config .bls limits ⟨fork, anchorState⟩ count spent
      ⟨fork, state⟩ := by
  obtain ⟨current', currentOk', -, statesLe⟩ :=
    reached.forwardReachable.slots_le_current slots anchorSlot
  obtain rfl : current = current' := Except.ok.inj (currentOk.symm.trans currentOk')
  refine reached.reachable.blockState_induction reached.blockStatesFromParents
    (fun _ state => ∃ count spent, ChainReaches config .bls limits ⟨fork, anchorState⟩ count
      spent ⟨fork, state⟩) (fun _ _ => ⟨0, 0, .start⟩) ?_ held
  intro root block parentState state checks engine signed found stateHeld other allowed message
    parentHeld transitioned ⟨count, spent, prior⟩
  subst allowed
  subst message
  obtain ⟨later, atSlot⟩ := stateTransition_slot transitioned
  have stateLe := UInt64.le_iff_toNat_le.mp (statesLe _ _ stateHeld)
  rw [atSlot] at stateLe
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  refine ⟨_, _, .block (engine := engine) (validateResult := true) prior
    (bounded _ _ found other) ?_ (.of_lt_pq ?_) ?_⟩
  · intro steps below
    exact signers _ _ parentHeld steps (by dsimp only at below ⊢; omega)
  · dsimp only
    rw [Nat.add_sub_cancel' ahead.le]
    exact (Nat.div_le_div_right stateLe).trans_lt pq
  · rw [stateTransitionAcross_of_before consensus fun next scheduled =>
      stateLe.trans_lt (early next scheduled)]
    exact transitioned

/-- Empty slots before the next fork epoch keep the fork of the state. -/
private theorem fork_of_advanceSlotsAcross {checks : SignatureChecks}
    {state : BeaconState preset fork} {last : Slot}
    -- The bound lies before any scheduled next fork.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      last.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Advancing `steps` slots stays within `last`.
    {steps : Nat} (le : state.slot.toNat + steps ≤ last.toNat)
    {reached : ForkedBeaconState preset}
    -- The slot-advance run reaches `reached`.
    (computed : advanceSlotsAcross config checks steps ⟨fork, state⟩ = .ok reached) :
    -- The fork is unchanged.
    reached.fork = fork := by
  rcases Nat.eq_zero_or_pos steps with rfl | positive
  · cases computed
    rfl
  have room : last.toNat < 2 ^ 64 := last.toNat_lt
  have slotNat : (UInt64.ofNat (state.slot.toNat + steps)).toNat = state.slot.toNat + steps :=
    UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)
  have across : processSlotsAcross config checks ⟨fork, state⟩
      (UInt64.ofNat (state.slot.toNat + steps)) = .ok reached :=
    processSlotsAcross_ok_iff.mpr ⟨UInt64.lt_iff_toNat_lt.mpr (by dsimp only; omega), by
      dsimp only
      rw [slotNat, Nat.add_sub_cancel_left]
      exact computed⟩
  rw [processSlotsAcross_of_before fun next scheduled => by
    have := early next scheduled
    omega] at across
  cases slotsOk : processSlots config checks state
      (UInt64.ofNat (state.slot.toNat + steps)) with
  | error fault => rw [slotsOk] at across; cases across
  | ok value => rw [slotsOk] at across; cases across; rfl

/-- A state that keeps the facts of a chain has its effective balances within the budget. -/
private theorem budgeted {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {state : BeaconState preset fork}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (within : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs) :
    effectiveBalanceSum state ≤ budget := by
  rw [← getCurrentEpoch_toNat] at within
  exact holds.bounded.effective_le (holds.run conditions within) (by omega)

/-- A state that keeps the facts of a chain has its registry within the limit. -/
private theorem registered_within {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {state : BeaconState preset fork}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (within : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs) :
    state.RegistryWithinLimit := by
  rw [← getCurrentEpoch_toNat] at within
  have run := holds.run conditions within
  have positive := one_le_registryLoadFactor fork
  have load := (Nat.le_mul_of_pos_left (registryLoad state) positive).trans holds.bounded.load
  have size : state.validators.data.size ≤ registryLoad state := Nat.le_add_right _ _
  exact size.trans (load.trans run.load.1)

/-- The one consensus fork before Altair is Phase 0. -/
private theorem phase0_of_lt_altair : ∀ fork : Fork, fork.consensus = fork → fork < .altair →
    fork = .phase0 := by
  intro fork
  cases fork <;> decide

/- ## The answer on mainnet -/

variable {fork : Fork} {anchorState : BeaconState Preset.mainnet fork}
  {anchorBlock : BeaconBlock Preset.mainnet fork} {store : Store Preset.mainnet}

/-- Before Gloas, the empty slots and the attestation data succeed on a mainnet store.

Every held state goes through the empty slots up to the current slot of the store.

The store has a head, and no request for attestation data meets an internal error. -/
private theorem answers_of_registered
    -- The fork is a consensus fork from Gloas on.
    (gloas : .glamsterdam ≤ fork) (consensus : fork.consensus = fork)
    -- The handlers build the store from the anchor with real signature checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor block starts an epoch, is not after its state, and its parent is not held.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block starts an epoch.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The anchor state keeps the facts of a chain, with the mainnet start, step and budget.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- The current slot is before the next fork, and within 6500 epochs of the first epoch.
    {current : Slot} (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- Premise.
    (early : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- The current slot is within 6500 epochs of the first epoch.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    -- Each held block after the anchor is within the mainnet limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock →
        BlockBounded BlockLimits.mainnet block.body)
    -- The blocks of the chain to a held state spend at most the mainnet allowance.
    (allowance : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ → ∀ count spent,
        ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩ count spent
          ⟨fork, state⟩ → spent ≤ BlockStep.mainnet.allowance)
    -- On the empty slots after a held state, the signers hold at most the active balance.
    (signers : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        SignersAtEnds Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    -- On the same slots, the random draws of the epoch transitions end.
    (draws : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        DrawsEnd Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    -- On the same slots, the lists of each state are within their limits.
    (sized : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        StatesSized Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    -- The store holds the state of its justified checkpoint.
    {justified : BeaconState Preset.mainnet fork}
    -- Premise.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, justified⟩)
    -- Each active equivocator has a place in that state.
    (registered : ActiveEquivocatorsRegistered store justified) :
    -- Each held state goes through the empty slots to each later slot up to the current one.
    (∀ (root : Root) (state : BeaconState Preset.mainnet fork) (slot : Slot),
      store.blockStates[root]? = some ⟨fork, state⟩ → state.slot < slot → slot ≤ current →
        ∃ after, processSlots Config.mainnet .bls state slot = .ok after) ∧
      -- The store has a head.
      (∃ head, store.getHead Config.mainnet fork = .ok head) ∧
      -- No request for payload attestation data is refused with code 500.
      (∀ (slot : Slot) (payloadPresent blobDataAvailable : Bool),
        ¬ ∃ error, BeaconApi.producePayloadAttestationData Config.mainnet fork store slot
          payloadPresent blobDataAvailable = .error error ∧ error.code = 500) ∧
      -- No request for attestation data is refused with code 500.
      ∀ (optimistic : OptimisticStore Preset.mainnet fork) (slot : Slot)
        (committeeIndex : CommitteeIndex),
        ¬ ∃ error, BeaconApi.produceAttestationData Config.mainnet store optimistic slot
          committeeIndex = .error error ∧ error.code = 500 := by
  have forward := reached.forwardReachable
  have slots : 0 < Config.mainnet.SLOT_DURATION_MS := by decide
  have far : Config.mainnet.PQ_FORK_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  -- Each held state ends a chain of blocks from the anchor state.
  have chains : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ → ∃ count spent,
        ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩ count spent
          ⟨fork, state⟩ ∧ spent ≤ BlockStep.mainnet.allowance := by
    intro root state held
    obtain ⟨count, spent, chain⟩ := chain_of_held reached slots anchorSlot consensus currentOk
      early (by have := current.toNat_lt; omega) bounded signers held
    exact ⟨count, spent, chain, allowance _ _ held _ _ chain⟩
  -- So each slot advance from it succeeds, and keeps the effective balances within the budget.
  have advance : ∀ (root : Root) (state : BeaconState Preset.mainnet fork) (slot : Slot),
      store.blockStates[root]? = some ⟨fork, state⟩ → state.slot < slot → slot ≤ current →
        ∃ after, processSlots Config.mainnet .bls state slot = .ok after ∧
          effectiveBalanceSum after ≤ 2 ^ 57 ∧ after.RegistryWithinLimit := by
    intro root state slot held later le
    have leNat := UInt64.le_iff_toNat_le.mp le
    have ahead := UInt64.lt_iff_toNat_lt.mp later
    obtain ⟨count, spent, chain, spentLe⟩ := chains root state held
    have notDue : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
        slot.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat :=
      fun next scheduled => leNat.trans_lt (early next scheduled)
    have slotWithin := (Nat.div_le_div_right (c := Preset.mainnet.SLOTS_PER_EPOCH.toNat)
      leNat).trans within
    obtain ⟨after, computed, kept⟩ := processSlotsAcross_exists_ok_of_chain_mainnet started holds
      chain spentLe later slotWithin
      (fun steps below => signers _ _ held steps (by dsimp only at below ⊢; omega))
      (fun steps below => draws _ _ held steps (by dsimp only at below ⊢; omega))
      (fun steps below => sized _ _ held steps (by dsimp only at below ⊢; omega))
      (fun altair => by
        -- The first fork ends long before the limit on its epochs.
        have limit := Preset.epochLimitBeforeAltair_mainnet
        obtain rfl := phase0_of_lt_altair fork consensus altair
        have due := notDue _ rfl
        have epoch : Config.mainnet.ALTAIR_FORK_EPOCH.toNat = 74240 := by decide
        have length : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
        dsimp only at due ⊢
        rw [epoch, length] at due
        rw [length]
        omega)
    rw [processSlotsAcross_of_before notDue] at computed
    cases slotsOk : processSlots Config.mainnet .bls state slot with
    | error fault => rw [slotsOk] at computed; cases computed
    | ok value =>
      rw [slotsOk] at computed
      cases computed
      refine ⟨value, rfl, budgeted ((chainConditions_mainnet started).spend spentLe) kept ?_,
        registered_within ((chainConditions_mainnet started).spend spentLe) kept ?_⟩
      all_goals
        rw [(processSlots_slot slotsOk).2]
        exact slotWithin
  obtain ⟨current', currentOk', -, statesLe⟩ := forward.slots_le_current slots anchorSlot
  obtain rfl : current = current' := Except.ok.inj (currentOk.symm.trans currentOk')
  have epochOk : store.getCurrentStoreEpoch Config.mainnet =
      .ok (computeEpochAtSlot Preset.mainnet current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  -- Each held state keeps the facts of the chain, with its registry within the limit.
  have keeps : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ → state.RegistryWithinLimit ∧
        effectiveBalanceSum state ≤ 2 ^ 57 := by
    intro root state held
    obtain ⟨count, spent, chain, spentLe⟩ := chains _ _ held
    have heldWithin := (Nat.div_le_div_right (c := Preset.mainnet.SLOTS_PER_EPOCH.toNat)
      (UInt64.le_iff_toNat_le.mp (statesLe _ _ held))).trans within
    have kept := ChainHolds.of_chainReaches (chainConditions_mainnet started) (Nat.le_refl _)
      (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide) holds chain
      spentLe heldWithin
    exact ⟨registered_within ((chainConditions_mainnet started).spend spentLe) kept
      heldWithin, budgeted ((chainConditions_mainnet started).spend spentLe) kept
      heldWithin⟩
  -- The justified state is a held state, or such a state after empty slots.
  obtain ⟨base, start, baseHeld, startOk, fromBase⟩ :=
    reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp justifiedHeld)
  have ⟨light, registry⟩ :
      effectiveBalanceSum justified ≤ 2 ^ 57 ∧ justified.RegistryWithinLimit := by
    rcases fromBase with ⟨-, rfl⟩ | ⟨later, _, rfl, slotsOk⟩
    · exact (keeps _ _ baseHeld).symm
    · have startLe : start ≤ current := by
        have epochLe := UInt64.le_iff_toNat_le.mp
          (forward.justified_epoch_le_current holds.invariant slots anchorSlot epochOk).1
        rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp startOk).2]
        refine (Nat.mul_le_mul_right _ epochLe).trans ?_
        simp only [computeEpochAtSlot, UInt64.toNat_div]
        exact Nat.div_mul_le_self _ _
      obtain ⟨after, computed, small⟩ := advance _ _ _ baseHeld later startLe
      rw [slotsOk] at computed
      cases computed
      exact small
  -- The viable nodes are computed and the justified stake is small, so the head exists.
  obtain ⟨nodes, tree⟩ := getFilteredNodeTree_exists forward holds.invariant slots anchorSlot
    boundary unknown (by decide) (by decide) (forward.reachable.known_of_blockState baseHeld)
  obtain ⟨head, found⟩ := Store.getHead_exists_of_gloas gloas forward anchorSlot unknown
    Config.committeeWindowsFit_mainnet Config.proposerScoreFits_mainnet
    Config.headWeightsFit_mainnet tree justifiedHeld registry
    (fun root state held => (keeps root state held).1)
    (Store.headWeightAtMost_of_effectiveBalanceSum_le store
      (light.trans (by decide : 2 ^ 57 ≤ 2 * 10 ^ 17))) registered
  refine ⟨fun root state slot held later le => ?_, ⟨head, found⟩, fun _ _ _ =>
    BeaconApi.producePayloadAttestationData_ne_internal_of_getHead found,
    fun optimistic slot committeeIndex refused => ?_⟩
  · obtain ⟨after, computed, -⟩ := advance root state slot held later le
    exact ⟨after, computed⟩
  · -- A request after the current slot is refused earlier, with another code.
    by_cases le : slot ≤ current
    · exact BeaconApi.produceAttestationData_ne_internal_of_forwardReachable forward slots
        (by decide) (by decide) latest_slot_add_roots_lt_mainnet found
        (fun state held later => (advance _ _ _ held later le).imp fun _ both => both.1) refused
    · obtain ⟨state, stateHeld⟩ := forward.reachable.blockState_of_getHead found
      obtain ⟨block, blockHeld⟩ := Store.getHead_known found
      rcases BeaconApi.produceAttestationData_internal_iff.mp refused with
        ⟨fault, noHead⟩ | ⟨found', got, rest⟩
      · rw [found] at noHead
        cases noHead
      rw [found, Except.ok.injEq] at got
      subst got
      rcases rest with noBlock | noState | ⟨-, forked, -, -, -, noSlot | ⟨other, otherOk, le', -⟩⟩
      · simp [blockHeld] at noBlock
      · simp [stateHeld] at noState
      · obtain ⟨fault, noSlot⟩ := noSlot
        rw [currentOk] at noSlot
        cases noSlot
      · rw [currentOk, Except.ok.injEq] at otherOk
        exact le (otherOk ▸ le')

end Part2

section Part3

open EthLib.Serialization.Ssz

variable {anchorState : BeaconState Preset.mainnet .glamsterdam}
  {anchorBlock : BeaconBlock Preset.mainnet .glamsterdam} {store : Store Preset.mainnet}

/-- On a mainnet store from Gloas, attesters and payload committees always get their data. -/
theorem Store.ForwardReachableWith.gloas_vote_data_mainnet
    -- The handlers build the store from the anchor with real signature checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor block starts an epoch, at the slot of its state, and its parent is not held.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block has a nonzero state root.
    (nonzero : anchorBlock.stateRoot ≠ Vector.replicate 32 0)
    -- The anchor block starts an epoch.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The anchor state keeps the facts of a chain, with the mainnet start, step and budget.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- The current slot is within 6500 epochs of the first epoch.
    {current : Slot} (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- The current slot is within 6500 epochs of the first epoch.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    -- Each held block after the anchor is within the mainnet limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock Preset.mainnet .glamsterdam),
      store.blocks[root]? = some ⟨.glamsterdam, block⟩ → block ≠ anchorBlock →
        BlockBounded BlockLimits.mainnet block.body)
    -- After each held state, up to the current slot:
    (states : ∀ (root : Root) (state : BeaconState Preset.mainnet .glamsterdam),
      store.blockStates[root]? = some ⟨.glamsterdam, state⟩ →
        -- The blocks of the chain to the state spend at most the mainnet allowance.
        (∀ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet
          ⟨.glamsterdam, anchorState⟩ count spent ⟨.glamsterdam, state⟩ →
            spent ≤ BlockStep.mainnet.allowance) ∧
        ∀ steps, steps = current.toNat - state.slot.toNat →
          -- The signers hold at most the active balance.
          SignersAtEnds Config.mainnet .bls ⟨.glamsterdam, state⟩ steps ∧
          -- The random draws of the epoch transitions end.
          DrawsEnd Config.mainnet .bls ⟨.glamsterdam, state⟩ steps ∧
          -- The lists of each state are within their limits.
          StatesSized Config.mainnet .bls ⟨.glamsterdam, state⟩ steps)
    -- The store holds the state of its justified checkpoint.
    {justified : BeaconState Preset.mainnet .glamsterdam}
    -- The store holds the justified checkpoint state.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨.glamsterdam, justified⟩)
    -- The justified chain of the store holds what an earlier store of the node finalized.
    (kept : ∀ earlier : Store Preset.mainnet,
      earlier.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock →
      (∀ (root : Root) (block : ForkedBeaconBlock Preset.mainnet),
        earlier.blocks[root]? = some block → store.blocks[root]? = some block) →
      (∀ (root : Root) (state : ForkedBeaconState Preset.mainnet),
        earlier.blockStates[root]? = some state →
        store.blockStates[root]? = some state) →
      earlier.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch →
        store.getCheckpointBlock .glamsterdam store.justifiedCheckpoint.root
          earlier.finalizedCheckpoint.epoch = .ok earlier.finalizedCheckpoint.root) :
    -- Each held state goes through the empty slots to each later slot up to the current one.
    (∀ (root : Root) (state : BeaconState Preset.mainnet .glamsterdam) (slot : Slot),
      store.blockStates[root]? = some ⟨.glamsterdam, state⟩ → state.slot < slot → slot ≤ current →
        ∃ after, processSlots Config.mainnet .bls state slot = .ok after) ∧
      -- The store has a head.
      (∃ head, store.getHead Config.mainnet .glamsterdam = .ok head) ∧
      -- No request for payload attestation data is refused with code 500.
      (∀ (slot : Slot) (payloadPresent blobDataAvailable : Bool),
        ¬ ∃ error, BeaconApi.producePayloadAttestationData Config.mainnet .glamsterdam store slot
          payloadPresent blobDataAvailable = .error error ∧ error.code = 500) ∧
      -- No request for attestation data is refused with code 500.
      ∀ (optimistic : OptimisticStore Preset.mainnet .glamsterdam) (slot : Slot)
        (committeeIndex : CommitteeIndex),
        ¬ ∃ error, BeaconApi.produceAttestationData Config.mainnet store optimistic slot
          committeeIndex = .error error ∧ error.code = 500 := by
  -- Mainnet schedules no fork after Gloas that a slot reaches.
  have early : ∀ next ∈ Config.mainnet.nextConsensusFork .glamsterdam, ∀ slot : Slot,
      slot.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat := by
    intro next scheduled slot
    have far : next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat = (2 ^ 64 - 1) * 32 := by
      cases scheduled
      decide
    have := slot.toNat_lt
    omega
  exact answers_of_registered (Nat.le_refl _) rfl reached (UInt64.le_of_eq anchorSlot)
    boundary unknown started holds currentOk (fun next scheduled => early next scheduled _)
    within bounded (fun root state held => (states root state held).1)
    (fun root state held => ((states root state held).2 _ rfl).1)
    (fun root state held => ((states root state held).2 _ rfl).2.1)
    (fun root state held => ((states root state held).2 _ rfl).2.2) justifiedHeld
    (registered_of_family reached holds.invariant (by decide)
      (by decide) anchorSlot boundary nonzero unknown
      (fun earlier ⟨from', blocks, held, le⟩ =>
        kept earlier from' (fun _ _ => blocks) (fun _ _ => held) le)
      justifiedHeld)

end Part3


end EthLib.Consensus
