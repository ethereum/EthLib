module

public import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
public import EthLib.Consensus.Proofs.ForkChoice.InvalidPayloadRuns
import EthLib.Consensus.Proofs.ForkChoice.Checkpoints
import EthLib.Consensus.Proofs.ForkChoice.Optimistic
import EthLib.Consensus.Proofs.ForkChoice.Supporters
import EthLib.Consensus.Proofs.ForkChoice.VoteOrigins

/-!
# Proofs: the fork-choice head with interleaved invalid payload removals

`Store.ReachableWithInvalidPayloads` allows invalid payload removals between any handler steps.

Before Gloas, a reached store has a head iff it holds its justified block, without a forward clock.
-/

@[expose] public section

namespace EthLib.Consensus.Store

open EthLib EthLib.Consensus EthLib.Base EthLib.Base.Uint64 EthLib.Consensus.Models
open EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {store after : Store preset fork}

/-- The largest epoch whose first slot fits 64 bits. -/
private def cap (preset : Preset) : Nat := (2 ^ 64 - 1) / preset.SLOTS_PER_EPOCH.toNat

/-- Inserting into a root tree map returns the inserted value at that key and keeps others. -/
private theorem getElem?_insert_eq {α : Type} {m : Std.TreeMap Root α} {k a : Root} {v : α} :
    (m.insert k v)[a]? = if k = a then some v else m[a]? := by
  rw [Std.TreeMap.getElem?_insert]
  simp only [Std.LawfulEqCmp.compare_eq_iff_eq]

/-- The epoch of any state is at most the cap. -/
private theorem epoch_le_cap (state : BeaconState preset fork) :
    (getCurrentEpoch state).toNat ≤ cap preset := by
  have := state.slot.toNat_lt
  simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div, cap]
  exact Nat.div_le_div_right (by omega)

/-- A state of the invariant has its justified and finalized epochs within the cap. -/
private theorem small_of_invariant {state : BeaconState preset fork} (holds : Invariant state) :
    state.currentJustifiedCheckpoint.epoch.toNat ≤ cap preset ∧
      state.finalizedCheckpoint.epoch.toNat ≤ cap preset := by
  have j := UInt64.le_iff_toNat_le.mp
    (UInt64.le_trans holds.settled (getPreviousEpoch_le state))
  have f := UInt64.le_iff_toNat_le.mp (finalized_le_currentJustified holds.ordered)
  have := epoch_le_cap state
  omega

/-- So does the result of justification and finalization on such a state. -/
private theorem small_of_pulled {state pulled : BeaconState preset fork} (holds : Invariant state)
    (pulledOk : processJustificationAndFinalization state = .ok pulled) :
    pulled.currentJustifiedCheckpoint.epoch.toNat ≤ cap preset ∧
      pulled.finalizedCheckpoint.epoch.toNat ≤ cap preset := by
  obtain ⟨ordered, -, le, -⟩ :=
    processJustificationAndFinalization_invariant holds.ordered holds.settled pulledOk
  have j := UInt64.le_iff_toNat_le.mp le
  have f := UInt64.le_iff_toNat_le.mp (finalized_le_currentJustified ordered)
  have := epoch_le_cap state
  omega

/-- What a store along a run keeps, so that its head can be computed. -/
private structure Good (config : Config) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) (store : Store preset fork) : Prop where
  linked : store.Linked anchorBlock.parentRoot
  above : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
    anchorBlock.slot ≤ block.slot
  orphan : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
    store.blocks[block.parentRoot]? = none → block.slot ≤ anchorBlock.slot
  votes : ∀ (v : ValidatorIndex) (message : LatestMessage fork),
    store.latestMessages[v]? = some message → ∃ b, store.blocks[message.root]? = some b
  boost : store.proposerBoostRoot = Vector.replicate 32 0 ∨
    ∃ b, store.blocks[store.proposerBoostRoot]? = some b
  holds : store.StatesHold
  unrealized : ∀ (root : Root) (block : BeaconBlock preset fork),
    store.blocks[root]? = some block →
    ∃ c, store.unrealizedJustifications[root]? = some c ∧ c.epoch.toNat ≤ cap preset
  finalSmall : store.finalizedCheckpoint.epoch.toNat ≤ cap preset
  unrealizedSmall : store.unrealizedFinalizedCheckpoint.epoch.toNat ≤ cap preset
  anchorFinal : getCurrentEpoch anchorState ≤ store.finalizedCheckpoint.epoch
  clock : ∃ slot, store.getCurrentSlot config = .ok slot

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- A store along the run never holds a block at the parent root of the anchor. -/
private theorem parent_unknown
    (reach : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    (above : ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
      anchorBlock.slot ≤ block.slot)
    (parentEarlier : ∀ block : BeaconBlock preset fork,
      SszType.hashTreeRoot block = .ok anchorBlock.parentRoot → block.slot < anchorBlock.slot) :
    store.blocks[anchorBlock.parentRoot]? = none := by
  cases found : store.blocks[anchorBlock.parentRoot]? with
  | none => rfl
  | some block =>
    obtain ⟨-, -, hashed, -⟩ := reach.exists_blockState found
    have le := above _ _ found
    exact absurd le (UInt64.not_le.mpr (parentEarlier block hashed))

/-- The store built from the anchor keeps the facts. -/
private theorem good_anchor (sound : Invariant anchorState)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (positive : 0 < config.SLOT_DURATION_MS)
    (parentEarlier : ∀ block : BeaconBlock preset fork,
      SszType.hashTreeRoot block = .ok anchorBlock.parentRoot → block.slot < anchorBlock.slot)
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store) :
    Good config anchorState anchorBlock store := by
  have linkedOr := linked_getForkchoiceStore made anchorSlot
  have clock := getCurrentSlot_getForkchoiceStore positive made
  obtain ⟨anchorRoot, timeMs, stateRoot, blockRoot, time⟩ := reads_of_getForkchoiceStore made
  simp [getForkchoiceStore, stateRoot, blockRoot, time, Except.mapError, bind, Except.bind,
    pure, Except.pure] at made
  subst made
  have only : ∀ (r : Root) (b : BeaconBlock preset fork),
      ((∅ : Std.TreeMap Root (BeaconBlock preset fork)).insert anchorRoot anchorBlock)[r]? =
        some b → r = anchorRoot ∧ b = anchorBlock := by
    intro r b found
    rw [getElem?_insert_eq] at found
    by_cases same : anchorRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      exact ⟨same.symm, found.symm⟩
    · simp [same] at found
  have small := epoch_le_cap anchorState
  refine ⟨?_, fun r b found => ?_, fun r b found _ => ?_, fun v m found => ?_, .inl rfl,
    fun {r s} found => ?_, fun r b found => ?_, small, small, UInt64.le_refl _, ⟨_, clock⟩⟩
  · rcases linkedOr with linked | known
    · exact linked
    · exfalso
      have : anchorRoot = anchorBlock.parentRoot := by
        by_contra differ
        simp [differ] at known
      exact absurd (parentEarlier anchorBlock (this ▸ blockRoot)) (UInt64.lt_irrefl _)
  · rw [(only r b found).2]
    exact UInt64.le_refl _
  · rw [(only r b found).2]
    exact UInt64.le_refl _
  · simp at found
  · rw [getElem?_insert_eq] at found
    by_cases same : anchorRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      exact found ▸ sound
    · simp [same] at found
  · obtain ⟨rfl, -⟩ := only r b found
    exact ⟨{ epoch := getCurrentEpoch anchorState, root := r }, by simp, small⟩

/-- A removal keeps the facts. -/
private theorem Good.removal
    -- The fork precedes Gloas.
    (before : fork < .glamsterdam)
    -- The store is reached along a run with invalid payload removals.
    (reach : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The store satisfies the run invariant.
    (good : Good config anchorState anchorBlock store)
    -- Any block hashing to the anchor's parent root sits before the anchor.
    (parentEarlier : ∀ block : BeaconBlock preset fork,
      SszType.hashTreeRoot block = .ok anchorBlock.parentRoot → block.slot < anchorBlock.slot)
    {block : BeaconBlock preset fork} {latest : Option Hash32}
    -- The store removes an invalid payload and its descendants.
    (invalidated : store.onInvalidPayload block latest = .ok after) :
    -- The post-removal store keeps the invariant.
    Good config anchorState anchorBlock after := by
  have linked := good.linked.onInvalidPayload invalidated
  have unknown := parent_unknown reach good.above parentEarlier
  rcases onInvalidPayload_eq invalidated with rfl | ⟨-, first, removed⟩ | ⟨gloas, -⟩
  · exact good
  · rcases removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, rfl⟩
    · exact good
    have back : ∀ {r : Root} {b : BeaconBlock preset fork},
        (store.removeBlocks roots).blocks[r]? = some b → store.blocks[r]? = some b :=
      fun found => blocks_of_removeBlocks found
    have out : ∀ {r : Root} {b : BeaconBlock preset fork},
        (store.removeBlocks roots).blocks[r]? = some b → roots.contains r = false := by
      intro r b found
      cases hit : roots.contains r
      · rfl
      · rw [removeBlocks_blocks, hit] at found
        cases found
    have keep : ∀ {r : Root} {b : BeaconBlock preset fork}, store.blocks[r]? = some b →
        roots.contains r = false → (store.removeBlocks roots).blocks[r]? = some b := by
      intro r b found stays
      rw [removeBlocks_blocks, stays]
      simpa using found
    refine ⟨linked, fun r b f => good.above r b (back f), fun r b f none => ?_,
      fun v message f => ?_, ?_, fun {r s} f => ?_, fun r b f => ?_, good.finalSmall,
      good.unrealizedSmall, good.anchorFinal, good.clock⟩
    · refine good.orphan r b (back f) ?_
      rw [linked.orphan r b f none]
      exact unknown
    · rw [removeBlocks_latestMessages] at f
      obtain ⟨found, kept⟩ := Option.filter_eq_some_iff.mp f
      obtain ⟨b, held⟩ := good.votes v message found
      exact ⟨b, keep held (by simpa using kept)⟩
    · rw [removeBlocks_proposerBoostRoot]
      cases hit : roots.contains store.proposerBoostRoot
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rcases good.boost with zero | ⟨b, held⟩
        · exact .inl zero
        · exact .inr ⟨b, keep held hit⟩
      · simp
    · rw [removeBlocks_blockStates] at f
      split at f
      · cases f
      · exact good.holds f
    · obtain ⟨c, found, small⟩ := good.unrealized r b (back f)
      refine ⟨c, ?_, small⟩
      rw [removeBlocks_unrealizedJustifications, out f]
      simpa using found
  · exact absurd gloas (Nat.not_le_of_lt before)

/-- A per-slot tick either preserves the proposer boost root or clears it to zero. -/
private theorem onTickPerSlot_boost {timeMs : UInt64}
    (ticked : store.onTickPerSlot config timeMs = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot ∨
      after.proposerBoostRoot = Vector.replicate 32 0 := by
  unfold onTickPerSlot at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨previous, -, current, -, ticked⟩ := ticked
  split at ticked <;>
    · obtain ⟨_, _, ticked⟩ := ticked
      split at ticked <;>
      · simp only [pure, Except.pure, Except.ok.injEq] at ticked
        subst ticked
        simp [updateCheckpoints_boost]

/-- What a tick within a slot keeps, for a given map of blocks and unrealized justifications. -/
private theorem tickPart {blocks : Std.TreeMap Root (BeaconBlock preset fork)}
    {justifications : Std.TreeMap Root Checkpoint} {s s' : Store preset fork} {timeMs : UInt64}
    -- The store holds the given maps, bounded finalized epochs, and a valid boost root.
    (holds : s.blocks = blocks ∧ s.unrealizedJustifications = justifications ∧
      s.finalizedCheckpoint.epoch.toNat ≤ cap preset ∧
      s.unrealizedFinalizedCheckpoint.epoch.toNat ≤ cap preset ∧
      (s.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ b, s.blocks[s.proposerBoostRoot]? = some b))
    -- One per-slot tick succeeds on the store.
    (ticked : s.onTickPerSlot config timeMs = .ok s') :
    -- The maps, epoch bounds, and boost root invariant all hold after the tick.
    s'.blocks = blocks ∧ s'.unrealizedJustifications = justifications ∧
      s'.finalizedCheckpoint.epoch.toNat ≤ cap preset ∧
      s'.unrealizedFinalizedCheckpoint.epoch.toNat ≤ cap preset ∧
      (s'.proposerBoostRoot = Vector.replicate 32 0 ∨
        ∃ b, s'.blocks[s'.proposerBoostRoot]? = some b) := by
  obtain ⟨b0, u0, f0, uf0, boost0⟩ := holds
  obtain ⟨-, -, -, bEq, -, moved, movedEq, same, uEq⟩ := onTickPerSlot_frame ticked
  have fin : s'.finalizedCheckpoint.epoch.toNat ≤ cap preset ∧
      s'.unrealizedFinalizedCheckpoint.epoch.toNat ≤ cap preset := by
    rw [same.finalized, same.unrealizedFinalized]
    rcases movedEq with rfl | rfl
    · exact ⟨f0, uf0⟩
    · simp only [updateCheckpoints_eq, Checkpoint.toNat_epoch_ite]
      omega
  refine ⟨bEq.trans b0, uEq.trans u0, fin.1, fin.2, ?_⟩
  rcases onTickPerSlot_boost ticked with keep | zero
  · rw [keep, bEq]
    exact boost0
  · exact .inl zero

/-- A tick keeps the facts. -/
private theorem Good.tick (good : Good config anchorState anchorBlock store) {timeMs : UInt64}
    (ticked : store.onTick config timeMs = .ok after) :
    Good config anchorState anchorBlock after := by
  obtain ⟨tickSlot, caught, slotOk, caughtUp, last⟩ := onTick_ok ticked
  obtain ⟨-, advance, blocks, states⟩ := onTick_frame ticked
  have part := tickPart (tickToSlot_preserves (fun holds step => tickPart holds step)
    ⟨rfl, rfl, good.finalSmall, good.unrealizedSmall, good.boost⟩ caughtUp) last
  obtain ⟨-, uEq, fin, ufin, boost⟩ := part
  have messages := (onTick_checkpointStates_latestMessages ticked).2
  refine ⟨good.linked.of_maps blocks states, fun r b f => good.above r b (blocks ▸ f),
    fun r b f none => good.orphan r b (blocks ▸ f) (blocks ▸ none), fun v m f => ?_, boost,
    StatesHold.of_eq good.holds states, fun r b f => ?_, fin, ufin,
    UInt64.le_trans good.anchorFinal advance.2.epoch_le, ⟨tickSlot, ?_⟩⟩
  · rw [messages] at f
    rw [blocks]
    exact good.votes v m f
  · rw [uEq]
    exact good.unrealized r b (blocks ▸ f)
  · rw [getCurrentSlot_onTick ticked]
    exact slotOk

/-- An attestation keeps the facts. -/
private theorem Good.attestation (good : Good config anchorState anchorBlock store)
    {checks : SignatureChecks} {attestation : Attestation preset fork} {isFromBlock : Bool}
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    Good config anchorState anchorBlock after := by
  obtain ⟨advance, blocks, states, same, uEq⟩ := onAttestation_frame attested
  obtain ⟨slot, slotOk⟩ := good.clock
  refine ⟨good.linked.of_maps blocks states, fun r b f => good.above r b (blocks ▸ f),
    fun r b f none => good.orphan r b (blocks ▸ f) (blocks ▸ none), fun v m f => ?_, ?_,
    StatesHold.of_eq good.holds states, fun r b f => ?_, ?_, ?_,
    UInt64.le_trans good.anchorFinal advance.2.epoch_le,
    ⟨slot, (onAttestation_sameClock attested).getCurrentSlot ▸ slotOk⟩⟩
  · rcases onAttestation_latestMessages_cases attested f with old | ⟨rfl, origin⟩
    · rw [blocks]
      exact good.votes v m old
    · obtain ⟨b, found, -⟩ := origin.voted
      exact ⟨b, found⟩
  · rw [onAttestation_boost attested, blocks]
    exact good.boost
  · rw [uEq]
    exact good.unrealized r b (blocks ▸ f)
  · rw [same.finalized]
    exact good.finalSmall
  · rw [same.unrealizedFinalized]
    exact good.unrealizedSmall

/-- An attester slashing keeps the facts. -/
private theorem Good.attesterSlashing (good : Good config anchorState anchorBlock store)
    {checks : SignatureChecks} {slashing : AttesterSlashing preset fork}
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    Good config anchorState anchorBlock after := by
  obtain ⟨advance, blocks, states, same, uEq⟩ := onAttesterSlashing_frame slashed
  have messages := (onAttesterSlashing_checkpointStates_latestMessages slashed).2
  obtain ⟨slot, slotOk⟩ := good.clock
  refine ⟨good.linked.of_maps blocks states, fun r b f => good.above r b (blocks ▸ f),
    fun r b f none => good.orphan r b (blocks ▸ f) (blocks ▸ none), fun v m f => ?_, ?_,
    StatesHold.of_eq good.holds states, fun r b f => ?_, ?_, ?_,
    UInt64.le_trans good.anchorFinal advance.2.epoch_le,
    ⟨slot, (onAttesterSlashing_sameClock slashed).getCurrentSlot ▸ slotOk⟩⟩
  · rw [messages] at f
    rw [blocks]
    exact good.votes v m f
  · rw [onAttesterSlashing_boost slashed, blocks]
    exact good.boost
  · rw [uEq]
    exact good.unrealized r b (blocks ▸ f)
  · rw [same.finalized]
    exact good.finalSmall
  · rw [same.unrealizedFinalized]
    exact good.unrealizedSmall

/-- Updating the proposer boost root either preserves it or sets it to the new root. -/
private theorem updateProposerBoostRoot_boost {head root : Root}
    (updated : store.updateProposerBoostRoot config head root = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot ∨ after.proposerBoostRoot = root := by
  unfold updateProposerBoostRoot at updated
  cases timely : store.blockTimeliness[root]? with
  | none =>
    rw [timely] at updated
    simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at updated
  | some value =>
    rw [timely] at updated
    simp only [bind_ok_iff, pure_bind] at updated
    obtain ⟨_, _, _, _, _, _, updated⟩ := updated
    split at updated <;> simp only [pure, Except.pure, Except.ok.injEq] at updated <;>
      subst updated <;> simp

/-- A block keeps the facts. -/
private theorem Good.block (good : Good config anchorState anchorBlock store)
    (parentEarlier : ∀ block : BeaconBlock preset fork,
      SszType.hashTreeRoot block = .ok anchorBlock.parentRoot → block.slot < anchorBlock.slot)
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (added : store.onBlock config checks sources signed = .ok after) :
    Good config anchorState anchorBlock after := by
  rcases onBlock_cases added with rfl | ⟨blockRoot, hashed, known, -, ⟨run⟩⟩
  · exact good
  obtain ⟨pre, preFound, transition⟩ := run.parentState
  obtain ⟨parent, parentFound, parentLe⟩ := good.linked.stateAfter _ _ preFound
  obtain ⟨earlier, atSlot⟩ := stateTransition_slot transition
  have new : store.blocks[blockRoot]? = none :=
    Std.TreeMap.getElem?_eq_none_of_contains_eq_false (Bool.eq_false_iff.mpr known)
  have slotAbove : anchorBlock.slot < signed.message.slot :=
    UInt64.lt_of_le_of_lt (UInt64.le_trans (good.above _ _ parentFound) parentLe) earlier
  have notParent : blockRoot ≠ anchorBlock.parentRoot := fun same =>
    absurd (parentEarlier _ (same ▸ hashed)) (UInt64.not_lt.mpr (UInt64.le_of_lt slotAbove))
  have blocks := run.blocks
  have states := run.blockStates
  have holds : after.StatesHold := onBlock_statesHold good.holds added
  have stateHolds : Invariant run.state :=
    holds (root := blockRoot) (by rw [states, getElem?_insert_eq]; simp)
  have stateSmall := small_of_invariant stateHolds
  -- The tip pulled up to the end of its epoch.
  obtain ⟨-, -, pStates, -, st, counted, stFound, countedOk, moved, movedEq, same, uEq⟩ :=
    computePulledUpTip_frame run.pulledOk
  have stHolds : Invariant st := holds (by rw [pStates]; exact stFound)
  have countedSmall := small_of_pulled stHolds countedOk
  have boostedSame := run.boosted_sameCheckpoints
  have boostedU := run.boosted_unrealizedJustifications
  have fin : after.finalizedCheckpoint.epoch.toNat ≤ cap preset ∧
      after.unrealizedFinalizedCheckpoint.epoch.toNat ≤ cap preset := by
    rw [same.finalized, same.unrealizedFinalized]
    have f0 := good.finalSmall
    have u0 := good.unrealizedSmall
    rw [← boostedSame.finalized] at f0
    rw [← boostedSame.unrealizedFinalized] at u0
    rcases movedEq with rfl | rfl <;>
      simp only [updateCheckpoints_eq, updateUnrealizedCheckpoints_eq,
        Checkpoint.toNat_epoch_ite] <;> omega
  refine ⟨good.linked.insert (block := signed.message) new notParent preFound earlier
      atSlot blocks states, fun r b f => ?_, fun r b f none => ?_, fun v m f => ?_, ?_, holds,
    fun r b f => ?_, fin.1, fin.2,
    UInt64.le_trans good.anchorFinal (onBlock_checkpointsAdvance added).2.epoch_le, ?_⟩
  · rw [blocks, getElem?_insert_eq] at f
    split at f
    · cases f
      exact UInt64.le_of_lt slotAbove
    · exact good.above r b f
  · rw [blocks, getElem?_insert_eq] at f none
    split at f
    · cases f
      by_cases hit : blockRoot = signed.message.parentRoot
      · simp [hit] at none
      · simp [hit, parentFound] at none
    · split at none
      · cases none
      · exact good.orphan r b f none
  · rw [(onBlock_checkpointStates_latestMessages added).2] at f
    obtain ⟨b, found⟩ := good.votes v m f
    exact ⟨b, onBlock_blocks_of_found added found⟩
  · rw [computePulledUpTip_boost run.pulledOk, updateCheckpoints_boost, blocks]
    rcases updateProposerBoostRoot_boost run.boostedOk with keep | inserted
    · rw [keep, recordBlockTimeliness_boost run.recordedOk, run.votedEq]
      rcases good.boost with zero | ⟨b, held⟩
      · exact .inl zero
      · right
        have fresh : blockRoot ≠ store.proposerBoostRoot := fun eq => by
          rw [eq, held] at new
          cases new
        exact ⟨b, by rw [getElem?_insert_eq]; simp only [fresh, ↓reduceIte]; exact held⟩
    · right
      exact ⟨signed.message, by rw [inserted, getElem?_insert_eq]; simp⟩
  · rw [blocks, getElem?_insert_eq] at f
    rw [uEq, getElem?_insert_eq, updateCheckpoints_unrealizedJustifications, boostedU]
    split at f
    · rename_i hit
      exact ⟨counted.currentJustifiedCheckpoint, by simp only [hit, ↓reduceIte], countedSmall.1⟩
    · rename_i miss
      simp only [miss, ↓reduceIte]
      exact good.unrealized r b f
  · obtain ⟨slot, slotOk⟩ := good.clock
    exact ⟨slot, (onBlock_sameClock added).getCurrentSlot ▸ slotOk⟩

/-- Every store of a run with invalid payload removals, before Gloas, keeps the facts. -/
private theorem good_of_reach (before : fork < .glamsterdam) (sound : Invariant anchorState)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) (positive : 0 < config.SLOT_DURATION_MS)
    (parentEarlier : ∀ block : BeaconBlock preset fork,
      SszType.hashTreeRoot block = .ok anchorBlock.parentRoot → block.slot < anchorBlock.slot)
    (reach : ReachableWithInvalidPayloads config anchorState anchorBlock store) :
    Good config anchorState anchorBlock store := by
  induction reach with
  | anchor made => exact good_anchor sound anchorSlot positive parentEarlier made
  | tick _ ticked ih => exact ih.tick ticked
  | block _ added ih => exact ih.block parentEarlier added
  | attestation _ attested ih => exact ih.attestation attested
  | attesterSlashing _ slashed ih => exact ih.attesterSlashing slashed
  | @payloadAttestation _ _ _ gloas _ _ _ _ _ =>
    exact absurd gloas (Nat.not_le_of_lt before)
  | @envelope _ _ _ _ gloas _ _ _ _ =>
    exact absurd gloas (Nat.not_le_of_lt before)
  | invalidPayload prior invalidated ih => exact ih.removal before prior parentEarlier invalidated

/-- The computed proposer score is bounded by one hundredth of the maximum 64-bit word. -/
private theorem computeProposerScore_le {state : BeaconState preset fork} {score : Gwei}
    (computed : computeProposerScore config state = .ok score) :
    score.toNat ≤ (2 ^ 64 - 1) / 100 := by
  unfold computeProposerScore calculateCommitteeFraction at computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, product, -, rfl⟩ := computed
  rw [UInt64.toNat_div]
  have := product.toNat_lt
  exact Nat.div_le_div_right (by omega)

/-- A monadic flat-map succeeds when every element succeeds. -/
private theorem flatMapM_ok {α β ε : Type} {f : α → Except ε (List β)} :
    ∀ {xs : List α}, (∀ x ∈ xs, ∃ ys, f x = .ok ys) → ∃ ys, xs.flatMapM f = .ok ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, each => by
    obtain ⟨first, firstOk⟩ := each x List.mem_cons_self
    obtain ⟨rest, restOk⟩ := flatMapM_ok (xs := xs) fun y member =>
      each y (List.mem_cons_of_mem x member)
    rw [List.flatMapM_cons]
    simp only [firstOk, restOk, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩

/-- The head of a store with the facts, given the state of its justified checkpoint. -/
private theorem Good.head
    -- The fork precedes Gloas.
    (before : fork < .glamsterdam)
    -- The store keeps the run invariant.
    (good : Good config anchorState anchorBlock store)
    -- The store is reached with invalid payload removals.
    (reach : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Each epoch has at least two slots.
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The proposer boost score fits in 64 bits under the active stake cap.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17)) {state : BeaconState preset fork}
    -- The store holds the state of its justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- Active stake in that state is at most 2 * 10^17 Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17) :
    -- The store has a head exactly when it holds its justified block.
    store.blocks.contains store.justifiedCheckpoint.root = true ↔
      ∃ head, store.getHead config = .ok head := by
  have lower := good.linked.parentsBelow
  have orphansLe : ∀ (r o : Root) (b ob : BeaconBlock preset fork), store.blocks[r]? = some b →
      store.blocks[b.parentRoot]? = none → store.blocks[o]? = some ob → b.slot ≤ ob.slot :=
    fun r o b ob f none g => UInt64.le_trans (good.orphan r b f none) (good.above o ob g)
  -- The current epoch and the first slot of the finalized epoch.
  obtain ⟨slot, slotOk⟩ := good.clock
  have epochOk : store.getCurrentStoreEpoch config = .ok (computeEpochAtSlot preset slot) := by
    unfold Store.getCurrentStoreEpoch
    rw [slotOk]
    rfl
  have capMul : cap preset * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 - 1 :=
    Nat.div_mul_le_self _ _
  have capTwo : cap preset * 2 ≤ cap preset * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_le_mul_left _ two
  obtain ⟨boundary, boundaryOk⟩ : ∃ boundary,
      computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok boundary := by
    have small : store.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right _ good.finalSmall) capMul)
        (by omega)
    unfold computeStartSlotAtEpoch
    exact ⟨_, mulChecked_of_lt small⟩
  have aboveAnchor : anchorBlock.slot ≤ boundary := by
    have floor := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) anchorState.slot
    refine UInt64.le_trans (le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch anchorBoundary
      anchorSlot floor) ?_
    rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp floor).2,
      (computeStartSlotAtEpoch_ok_iff.mp boundaryOk).2]
    exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp good.anchorFinal)
  have orphansLow : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      store.blocks[b.parentRoot]? = none → b.slot ≤ boundary :=
    fun r b f none => UInt64.le_trans (good.orphan r b f none) aboveAnchor
  -- Each held block has a voting source, two epochs below the top of 64 bits.
  have source : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      ∃ src, store.getVotingSource config r = .ok src ∧ src.epoch.toNat + 2 < 2 ^ 64 := by
    intro r b found
    have blockOk : store.block r = .ok b := Store.block_ok_iff.mpr found
    unfold Store.getVotingSource
    rw [blockOk, epochOk]
    dsimp only [bind, Except.bind]
    by_cases early : computeEpochAtSlot preset b.slot < computeEpochAtSlot preset slot
    · obtain ⟨c, entry, small⟩ := good.unrealized r b found
      rw [ite_eq_left_of_eq_true _ _ (eq_true early), entry]
      exact ⟨c, rfl, by omega⟩
    · obtain ⟨st, stFound, -⟩ := reach.exists_blockState found
      rw [ite_eq_right_of_eq_false _ _ (eq_false early), stFound]
      have := (small_of_invariant (good.holds stFound)).1
      refine ⟨st.currentJustifiedCheckpoint, rfl, ?_⟩
      omega
  -- The viable nodes below every held node can be computed.
  have tree : ∀ (node : ForkChoiceNode) (block : BeaconBlock preset fork),
      store.blocks[node.root]? = some block →
      ∃ nodes, store.filterNodeTree config node = .ok nodes := by
    intro node
    induction hrank : store.nodeRank node using Nat.strong_induction_on generalizing node with
    | _ rank ih =>
    intro block found
    obtain ⟨children, childrenOk, heldChildren⟩ := Store.getNodeChildren_held lower found
    rw [Store.filterNodeTree, childrenOk]
    dsimp only [bind, Except.bind]
    by_cases leaf : children.isEmpty = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true leaf)]
      obtain ⟨ancestor, walk⟩ := Store.getAncestor_ok_of_orphans_le lower
        orphansLow (node := { root := node.root, payloadStatus := .pending }) found
      obtain ⟨src, srcOk, room⟩ := source _ _ found
      have checkpointOk : store.getCheckpointBlock node.root
          store.finalizedCheckpoint.epoch = .ok ancestor.root := by
        unfold Store.getCheckpointBlock
        rw [boundaryOk]
        dsimp only [Except.mapError, bind, Except.bind]
        rw [walk]
        rfl
      have viable : ∃ v, store.isViableLeaf config node = .ok v := by
        unfold Store.isViableLeaf
        rw [epochOk, srcOk, checkpointOk]
        dsimp only [bind, Except.bind]
        by_cases c : store.justifiedCheckpoint.epoch = GENESIS_EPOCH ∨
            src.epoch = store.justifiedCheckpoint.epoch
        · rw [ite_eq_left_of_eq_true _ _ (eq_true c)]
          exact ⟨_, rfl⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false c),
            addChecked_of_lt (a := src.epoch) (b := 2) (by simpa using room)]
          exact ⟨_, rfl⟩
      obtain ⟨v, viableOk⟩ := viable
      rw [viableOk]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false leaf)]
      have each : ∀ child ∈ children, ∃ below,
          (if _lower : store.nodeRank child < store.nodeRank node then
            store.filterNodeTree config child
          else throw (.parentSlotNotLower child.root)) = .ok below := by
        intro child member
        obtain ⟨childBlock, childFound, lowerRank⟩ := heldChildren child member
        simp only [lowerRank, ↓reduceDIte]
        exact ih _ (hrank ▸ lowerRank) child rfl childBlock childFound
      obtain ⟨viable, viableOk⟩ := flatMapM_ok each
      rw [viableOk]
      exact ⟨_, rfl⟩
  -- Every held node has a weight from the tally of the justified state.
  have weight : ∀ (node : ForkChoiceNode) (block : BeaconBlock preset fork),
      store.blocks[node.root]? = some block →
      ∃ w, store.getWeight config store.justifiedTally node = .ok w := by
    intro node block found
    have within : state.RegistryWithinLimit := state.validators.size_le before
    have reaches : ∀ {start : ForkChoiceNode} {b : BeaconBlock preset fork},
        store.blocks[start.root]? = some b → ∃ d, store.isAncestor start node = .ok d :=
      fun held => isAncestor_ok_of_orphans_le lower found
        (fun r o f none => orphansLe r _ o _ f none found) held
    have checked : ∀ entry ∈ unslashedActiveBalances state, ∀ message,
        store.latestMessages[entry.1]? = some message →
        store.equivocatingIndices.contains entry.1 = false →
        ∃ d, (store.getSupportedNode message >>= (store.isAncestor · node)) = .ok d := by
      intro entry _ message latest _
      obtain ⟨voted, votedFound⟩ := good.votes _ _ latest
      obtain ⟨supported, supportedOk⟩ := getSupportedNode_exists votedFound
      obtain ⟨d, dOk⟩ := reaches (start := supported)
        (by rw [getSupportedNode_root supportedOk]; exact votedFound)
      exact ⟨d, by rw [supportedOk]; exact dOk⟩
    have total : ((unslashedActiveBalances state).map fun entry =>
        if store.voteCountsFor node entry.1 then entry.2.toNat else 0).sum ≤
        stake (fun v => balanceAt state v.toNat)
          (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset := by
      rw [← stake_supportersOf_eq_sum within.indexable]
      exact stake_mono fun v member => List.mem_toFinset.mpr
        (mem_getActiveValidatorIndices_of_isActiveAt
          (isActiveAt_of_mem_supportersOf within.indexable member))
    obtain ⟨votes, votesOk, votesLe⟩ : ∃ votes, store.getAttestationScore node state =
        .ok votes ∧ votes.toNat ≤ 2 * 10 ^ 17 := by
      rw [store.getAttestationScore_eq_of_checked checked]
      dsimp only
      have small : ¬ 2 ^ 64 ≤ ((unslashedActiveBalances state).map fun entry =>
          if store.voteCountsFor node entry.1 then entry.2.toNat else 0).sum := by omega
      simp only [small, ↓reduceIte]
      exact ⟨_, rfl, by
        rw [UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]
        omega⟩
    refine (getWeight_ok_iff_of_lt_gloas before).mpr ⟨store.tallyVotes state, votes,
      justifiedTally_of_state stateOk, votesOk, fun boosted => ?_⟩
    obtain ⟨boostBlock, boostFound⟩ := good.boost.resolve_left boosted
    obtain ⟨d, dOk⟩ :=
      reaches (start := { root := store.proposerBoostRoot, payloadStatus := .pending }) boostFound
    obtain ⟨proposer, proposerOk⟩ := computeProposerScore_exists fits
      (by omega) within bounded
    have proposerLe := computeProposerScore_le proposerOk
    refine ⟨d, dOk, fun _ => ⟨proposer, ?_, by omega⟩⟩
    unfold getProposerScore
    rw [stateOk]
    exact proposerOk
  constructor
  · intro held
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at held
    obtain ⟨block, found⟩ := Option.isSome_iff_exists.mp held
    obtain ⟨nodes, treeOk⟩ := tree { root := store.justifiedCheckpoint.root } block found
    exact (getHead_ok_iff_of_lt_gloas before).mpr ⟨nodes, treeOk,
      fun child _ b f _ => weight child b f⟩
  · intro computed
    obtain ⟨nodes, treeOk, -⟩ := (getHead_ok_iff_of_lt_gloas before).mp computed
    obtain ⟨block, found⟩ := filterNodeTree_known treeOk
    rw [Std.TreeMap.contains_eq_isSome_getElem?, found]
    rfl

/-- Before Gloas, a store with interleaved removals has a head iff its justified block is held. -/
theorem ReachableWithInvalidPayloads.getHead_ok_iff_of_lt_glamsterdam
    -- The fork precedes Gloas.
    (before : fork < .glamsterdam)
    -- The handlers build the store from the anchor, with invalid payloads removed at any point.
    (reach : ReachableWithInvalidPayloads config anchorState anchorBlock store)
    -- The anchor state keeps the invariant of the state transition.
    (sound : Invariant anchorState)
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Each epoch has at least two slots.
    (two : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Each slot has positive duration.
    (positive : 0 < config.SLOT_DURATION_MS)
    -- The proposer boost score fits in 64 bits under the active stake cap.
    (fits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- Any block whose root is the parent root of the anchor block sits before the anchor block.
    (parentEarlier : ∀ block : BeaconBlock preset fork,
      SszType.hashTreeRoot block = .ok anchorBlock.parentRoot → block.slot < anchorBlock.slot)
    {state : BeaconState preset fork}
    -- The store holds the state of its justified checkpoint.
    (stateOk : store.checkpointState store.justifiedCheckpoint = .ok state)
    -- Active stake in that state is at most 2 * 10^17 Gwei.
    (bounded : stake (fun v => balanceAt state v.toNat)
      (getActiveValidatorIndices state (getCurrentEpoch state)).toFinset ≤ 2 * 10 ^ 17) :
    -- The store has a head exactly when it holds its justified block.
    store.blocks.contains store.justifiedCheckpoint.root = true ↔
      ∃ head, store.getHead config = .ok head :=
  (good_of_reach before sound anchorSlot positive parentEarlier reach).head before reach
    anchorSlot anchorBoundary two fits stateOk bounded

end EthLib.Consensus.Store
