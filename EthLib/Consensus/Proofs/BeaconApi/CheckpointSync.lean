module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
import EthLib.Consensus.Proofs.ForkChoice.SharedAncestry
public import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
public import EthLib.Consensus.Proofs.ForkChoice.Head
public import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import EthLib.Consensus.Proofs.ForkChoice.VoteOrigins
public import EthLib.Consensus.Proofs.BeaconApi.ValidatorData

/-!
# Proofs: checkpoint sync reaches the same finality, head, and vote data

Before Gloas, a node started from a finalized epoch-boundary checkpoint matches an older node.

Once it holds the blocks and votes on that chain, both share checkpoints, head, and vote data.
-/

@[expose] public section

namespace EthLib.Consensus.BeaconApi

/-!
# A node that starts from a recent checkpoint ends where an old node is
-/


section

open EthLib EthLib.Base EthLib.Consensus

variable {preset : Preset} {config : Config} {fork : Fork} {a b : Store preset fork}

/-- Two maps with the same entries under a test list them alike. -/
private theorem filter_toList {x y : Std.TreeMap Root (BeaconBlock preset fork)}
    {test : BeaconBlock preset fork → Bool}
    (same : ∀ (root : Root) (block : BeaconBlock preset fork),
      test block = true → (x[root]? = some block ↔ y[root]? = some block)) :
    x.toList.filter (fun p => test p.2) = y.toList.filter (fun p => test p.2) := by
  have ordered : ∀ z : Std.TreeMap Root (BeaconBlock preset fork),
      (z.toList.filter (fun p => test p.2)).Pairwise (fun p q => compare p.1 q.1 = .lt) :=
    fun z => Std.TreeMap.ordered_keys_toList.filter _
  refine List.Perm.eq_of_pairwise (le := fun p q => compare p.1 q.1 = .lt) ?_
    (ordered x) (ordered y) ?_
  · intro p q _ _ pq qp
    exact absurd (Std.TransCmp.lt_trans pq qp) (by simp)
  · have nodup : ∀ z : Std.TreeMap Root (BeaconBlock preset fork),
        (z.toList.filter (fun p => test p.2)).Nodup := fun z =>
      (ordered z).imp fun {p q} lt eq => by subst eq; simp at lt
    refine (List.perm_ext_iff_of_nodup (nodup x) (nodup y)).mpr fun ⟨root, block⟩ => ?_
    simp only [List.mem_filter, Std.TreeMap.mem_toList_iff_getElem?_eq_some]
    constructor
    · rintro ⟨held, ok⟩; exact ⟨(same root block ok).mp held, ok⟩
    · rintro ⟨held, ok⟩; exact ⟨(same root block ok).mpr held, ok⟩

/-- A list step depends only on its values on the list. -/
private theorem flatMapM_congr {α β ε : Type} {f g : α → Except ε (List β)} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMapM f = l.flatMapM g
  | [], _ => rfl
  | x :: rest, same => by
    rw [List.flatMapM_cons, List.flatMapM_cons, same x List.mem_cons_self,
      flatMapM_congr fun y mem => same y (List.mem_cons_of_mem _ mem)]

private theorem mapM_congr {α β ε : Type} {f g : α → Except ε β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: rest, same => by
    rw [List.mapM_cons, List.mapM_cons, same x List.mem_cons_self,
      mapM_congr fun y mem => same y (List.mem_cons_of_mem _ mem)]

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {store after : Store preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- Each unrealized justification matches the anchor epoch or the block's pulled-up state. -/
private def Entries (_config : Config) (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) (store : Store preset fork) : Prop :=
  ∀ (root : Root) (checkpoint : Checkpoint) (state : BeaconState preset fork),
    store.unrealizedJustifications[root]? = some checkpoint →
    store.blockStates[root]? = some state →
    (SszType.hashTreeRoot anchorBlock = .ok root ∧
      checkpoint.epoch = getCurrentEpoch anchorState) ∨
    (SszType.hashTreeRoot anchorBlock ≠ .ok root ∧ ∃ pulled,
      processJustificationAndFinalization state = .ok pulled ∧
      checkpoint = pulled.currentJustifiedCheckpoint)

private theorem Entries.of_eq (holds : Entries config anchorState anchorBlock store)
    (entries : after.unrealizedJustifications = store.unrealizedJustifications)
    (states : after.blockStates = store.blockStates) :
    Entries config anchorState anchorBlock after := by
  intro root checkpoint state found stored
  exact holds root checkpoint state (entries ▸ found) (states ▸ stored)

private theorem Entries.tick {timeMs : UInt64}
    (holds : Entries config anchorState anchorBlock store)
    (ticked : store.onTick config timeMs = .ok after) :
    Entries config anchorState anchorBlock after := by
  have step : ∀ {s t : Store preset fork} {time : UInt64},
      Entries config anchorState anchorBlock s →
      s.onTickPerSlot config time = .ok t → Entries config anchorState anchorBlock t := by
    intro s t time old moved
    obtain ⟨-, -, -, -, states, kept, which, -, justifications⟩ := Store.onTickPerSlot_frame moved
    refine old.of_eq ?_ states
    rcases which with rfl | rfl
    · exact justifications
    · simpa [Store.updateCheckpoints_unrealizedJustifications] using justifications
  obtain ⟨_, caught, -, caughtUp, last⟩ := Store.onTick_ok ticked
  exact step (Store.tickToSlot_preserves (P := fun s => Entries config anchorState anchorBlock s)
    (fun old moved => step old moved) holds caughtUp) last

private theorem Entries.pull {root : Root} (holds : Entries config anchorState anchorBlock store)
    (other : SszType.hashTreeRoot anchorBlock ≠ .ok root)
    (pulled : store.computePulledUpTip config root = .ok after) :
    Entries config anchorState anchorBlock after := by
  obtain ⟨-, -, states, -, state, counted, found, counting, moved, which, -, justifications⟩ :=
    Store.computePulledUpTip_frame pulled
  intro key checkpoint read entry stored
  rw [justifications, getElem?_insert_root] at entry
  rw [states] at stored
  by_cases here : root = key
  · subst here
    simp only [↓reduceIte, Option.some.injEq] at entry
    rw [found, Option.some.injEq] at stored
    cases stored
    exact .inr ⟨other, counted, counting, entry.symm⟩
  · simp only [here, ↓reduceIte] at entry
    exact holds key checkpoint read entry stored

private theorem Entries.block {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (holds : Entries config anchorState anchorBlock store)
    (added : store.onBlock config checks sources signed = .ok after) :
    Entries config anchorState anchorBlock after := by
  cases root : SszType.hashTreeRoot signed.message with
  | error e => simp [Store.onBlock, root, bind, Except.bind, Except.mapError] at added
  | ok blockRoot =>
    by_cases known : store.blocks.contains blockRoot
    · rw [Store.onBlock_known root known] at added
      cases added
      exact holds
    have unknown : store.blocks[blockRoot]? = none := by
      rw [Std.TreeMap.contains_eq_isSome_getElem?] at known
      simpa using known
    have other : SszType.hashTreeRoot anchorBlock ≠ .ok blockRoot := by
      intro hashed
      obtain ⟨anchorRoot, anchorOk, anchorFound⟩ := reachable.anchor_known
      rw [hashed, Except.ok.injEq] at anchorOk
      rw [← anchorOk, unknown] at anchorFound
      cases anchorFound
    simp only [Store.onBlock, root, known, bind, Except.bind, Except.mapError, ↓reduceIte,
      Bool.false_eq_true] at added
    unfold Store.addBlock at added
    simp only [bind_ok_iff] at added
    obtain ⟨state, valid, head, -, voted, vote, recorded, record, boosted,
        boost, added⟩ := added
    obtain ⟨_, _, rfl⟩ := Store.recordBlockPtcVotes_onlyPtcVotes vote
    have noEntry : store.unrealizedJustifications[blockRoot]? = none := by
      cases entry : store.unrealizedJustifications[blockRoot]? with
      | none => rfl
      | some checkpoint =>
        have origin := reachable.unrealizedJustification_origin entry
        have fresh := reachable.blockState_eq_none unknown
        rw [fresh] at origin
        simp at origin
    obtain ⟨-, -, recordedStates, -, -, recordedEntries⟩ :=
      Store.recordBlockTimeliness_frame record
    obtain ⟨-, -, boostedStates, -, -, boostedEntries⟩ :=
      Store.updateProposerBoostRoot_frame boost
    refine Entries.pull ?_ other added
    intro key checkpoint read entry stored
    rw [Store.updateCheckpoints_unrealizedJustifications, boostedEntries, recordedEntries] at entry
    rw [Store.updateCheckpoints_blockStates, boostedStates, recordedStates] at stored
    dsimp only at entry stored
    rw [getElem?_insert_root] at stored
    by_cases here : blockRoot = key
    · subst here
      rw [noEntry] at entry
      cases entry
    · simp only [here, ↓reduceIte] at stored
      exact holds key checkpoint read entry stored

private theorem entries_of_reachable
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    Entries config anchorState anchorBlock store := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRoot, hashed, justifications⟩ :=
      getForkchoiceStore_unrealizedJustifications made
    intro root checkpoint state entry stored
    rw [justifications, getElem?_insert_root] at entry
    by_cases same : anchorRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at entry
      exact .inl ⟨same ▸ hashed, by rw [← entry]⟩
    · simp [same] at entry
  | tick _ ticked ih => exact ih.tick ticked
  | block previous added ih => exact ih.block previous added
  | attestation _ attested ih =>
    obtain ⟨-, -, states, -, justifications⟩ := Store.onAttestation_frame attested
    exact ih.of_eq justifications states
  | attesterSlashing _ slashed ih =>
    obtain ⟨-, -, states, -, justifications⟩ := Store.onAttesterSlashing_frame slashed
    exact ih.of_eq justifications states
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih.of_eq rfl rfl
  | envelope _ accepted ih =>
    obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih.of_eq rfl rfl

end

section

open EthLib EthLib.Base EthLib.Consensus

variable {preset : Preset} {config : Config} {fork : Fork} {a b store : Store preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- A held block other than the anchor has a held parent. -/
private theorem parent_held (reachable : Store.Reachable config anchorState anchorBlock store)
    {root : Root} {block : BeaconBlock preset fork} (held : store.blocks[root]? = some block)
    (different : block ≠ anchorBlock) :
    ∃ parent, store.blocks[block.parentRoot]? = some parent := by
  obtain ⟨_, -, -, provenance⟩ := reachable.blockStatesFromParents held
  obtain ⟨_, _, _, _, -, -, parentHeld, -⟩ := provenance fun same => different (same ▸ rfl)
  exact reachable.known_of_blockState parentHeld

/-- No held block is before the anchor block. -/
private theorem anchor_le (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (absent : store.blocks[anchorBlock.parentRoot]? = none) {root : Root}
    {block : BeaconBlock preset fork} (held : store.blocks[root]? = some block) :
    anchorBlock.slot ≤ block.slot := by
  generalize bound : block.slot.toNat = n
  induction n using Nat.strong_induction_on generalizing root block with
  | _ n ih =>
    by_cases same : block = anchorBlock
    · rw [same]; exact UInt64.le_refl _
    · obtain ⟨parent, parentHeld⟩ := parent_held reachable held same
      have lower := reachable.parentsBelow anchorSlot absent _ _ _ held parentHeld
      exact UInt64.le_trans
        (ih _ (bound ▸ UInt64.lt_iff_toNat_lt.mp lower) parentHeld rfl) (UInt64.le_of_lt lower)

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Store EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {store : Store preset fork}

private theorem onTickPerSlot_boost {timeMs : UInt64} {after : Store preset fork}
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

private theorem updateProposerBoostRoot_boost {head root : Root} {after : Store preset fork}
    (updated : store.updateProposerBoostRoot config head root = .ok after) :
    after.proposerBoostRoot = store.proposerBoostRoot ∨ after.proposerBoostRoot = root := by
  unfold updateProposerBoostRoot at updated
  cases timed : store.blockTimeliness[root]? with
  | none => simp [timed, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at updated
  | some timely =>
    simp only [timed, bind_ok_iff, pure_bind] at updated
    obtain ⟨_, _, _, _, _, _, updated⟩ := updated
    split at updated <;> simp only [pure, Except.pure, Except.ok.injEq] at updated <;>
      subst updated <;> simp

/-- The boosted root of a reachable store is zero, or a held block whose parent is held.

The anchor store has none, a new slot drops it, and a block can only boost itself.

A new block's parent is held, since the store holds its state.

The other handlers keep the boost and the blocks. -/
private theorem boost_held {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    store.proposerBoostRoot = Vector.replicate 32 0 ∨
      ∃ block parent, store.blocks[store.proposerBoostRoot]? = some block ∧
        store.blocks[block.parentRoot]? = some parent := by
  -- Same boost and same blocks keep the property.
  have keep : ∀ {s s' : Store preset fork}, s'.proposerBoostRoot = s.proposerBoostRoot →
      s'.blocks = s.blocks →
      (s.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
        s.blocks[s.proposerBoostRoot]? = some block ∧ s.blocks[block.parentRoot]? = some parent) →
      (s'.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
        s'.blocks[s'.proposerBoostRoot]? = some block ∧
          s'.blocks[block.parentRoot]? = some parent) := by
    intro s s' boost blocks holds
    rw [boost, blocks]; exact holds
  induction reachable with
  | anchor made =>
    left
    obtain ⟨anchorRoot, timeMs, stateRoot, blockRoot, time⟩ := reads_of_getForkchoiceStore made
    simp [getForkchoiceStore, stateRoot, blockRoot, time, Except.mapError, bind, Except.bind,
      pure, Except.pure] at made
    subst made
    rfl
  | tick _ ticked ih =>
    obtain ⟨tickSlot, caught, -, caughtUp, last⟩ := onTick_ok ticked
    have caughtHolds := tickToSlot_preserves (P := fun s : Store preset fork =>
        s.proposerBoostRoot = Vector.replicate 32 0 ∨ ∃ block parent,
          s.blocks[s.proposerBoostRoot]? = some block ∧ s.blocks[block.parentRoot]? = some parent)
      (fun holds tick => by
        rcases onTickPerSlot_boost tick with same | zero
        · exact keep same (onTickPerSlot_frame tick).2.2.2.1 holds
        · exact .inl zero) ih caughtUp
    rcases onTickPerSlot_boost last with same | zero
    · exact keep same (onTickPerSlot_frame last).2.2.2.1 caughtHolds
    · exact .inl zero
  | @block s a c src sg prior added ih =>
    rcases onBlock_cases added with rfl | ⟨blockRoot, -, known, -, ⟨run⟩⟩
    · exact ih
    obtain ⟨pre, preFound, -⟩ := run.parentState
    obtain ⟨parent, parentFound⟩ := prior.known_of_blockState preFound
    have timedOk := run.recordedOk
    have boostedOk := run.boostedOk
    have pulledOk := run.pulledOk
    have hptc := run.votedEq
    have tBoost := recordBlockTimeliness_boost timedOk
    have tBlocks := (recordBlockTimeliness_frame timedOk).2.1
    have bBoost := updateProposerBoostRoot_boost boostedOk
    have bBlocks := (updateProposerBoostRoot_frame boostedOk).2.1
    have pBoost := computePulledUpTip_boost pulledOk
    have pBlocks := (computePulledUpTip_frame pulledOk).2.1
    rw [pBoost, pBlocks, updateCheckpoints_boost, updateCheckpoints_blocks, bBlocks, tBlocks, hptc]
    -- Every block held before stays held, and the new block's parent is held.
    have kept : ∀ {r : Root} {b : BeaconBlock preset fork}, s.blocks[r]? = some b →
        ∃ b', (s.blocks.insert blockRoot sg.message)[r]? = some b' := by
      intro r b found
      by_cases eq : blockRoot = r
      · exact ⟨sg.message, by simp [eq]⟩
      · exact ⟨b, by simp [Std.TreeMap.getElem?_insert, eq, found]⟩
    rcases bBoost with same | inserted
    · rw [same, tBoost, hptc]
      rcases ih with zero | ⟨b, p, held, parentHeld⟩
      · exact .inl zero
      · right
        have fresh : blockRoot ≠ s.proposerBoostRoot := fun eq =>
          known (Std.TreeMap.contains_iff_mem.mpr
            (Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [eq, held]; rfl)))
        obtain ⟨p', parentHeld'⟩ := kept parentHeld
        exact ⟨b, p', by simp [Std.TreeMap.getElem?_insert, fresh, held], parentHeld'⟩
    · right
      obtain ⟨p', parentHeld'⟩ := kept parentFound
      exact ⟨sg.message, p', by simp [inserted], parentHeld'⟩
  | attestation _ attested ih =>
    exact keep (onAttestation_boost attested) (onAttestation_frame attested).2.1 ih
  | attesterSlashing _ slashed ih =>
    exact keep (onAttesterSlashing_boost slashed) (onAttesterSlashing_frame slashed).2.1 ih
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Models.Network

variable {preset : Preset} {config : Config} {fork : Fork} {a b : Store preset fork}
  {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A checkpoint read is a walk from any node of the block to the start of the epoch. -/
private theorem checkpoint_walk {store : Store preset fork} {node : ForkChoiceNode} {epoch : Epoch}
    {root : Root} (read : store.getCheckpointBlock node.root epoch = .ok root) :
    ∃ start ancestor, computeStartSlotAtEpoch preset epoch = .ok start ∧
      store.getAncestor node start = .ok ancestor ∧ ancestor.root = root := by
  unfold Store.getCheckpointBlock at read
  simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at read
  obtain ⟨start, startOk, ancestor, walk, same⟩ := read
  have roots := Store.getAncestor_root (store := store) node .pending start
  rw [walk] at roots
  cases walked : store.getAncestor node start with
  | error fault => simp [walked, Functor.map, Except.map] at roots
  | ok other =>
    refine ⟨start, other, startOk, walked, ?_⟩
    simp only [walked, Functor.map, Except.map, Except.ok.injEq] at roots
    exact roots.trans same

/-- A walk to the start of an epoch gives the checkpoint read of its first block. -/
private theorem walk_checkpoint {store : Store preset fork} {node ancestor : ForkChoiceNode}
    {epoch : Epoch}
    {start : Slot} (startOk : computeStartSlotAtEpoch preset epoch = .ok start)
    (walk : store.getAncestor node start = .ok ancestor) :
    store.getCheckpointBlock node.root epoch = .ok ancestor.root := by
  have roots := Store.getAncestor_root (store := store) node .pending start
  rw [walk] at roots
  cases walked : store.getAncestor ⟨node.root, .pending⟩ start with
  | error fault => simp [walked, Functor.map, Except.map] at roots
  | ok other =>
    simp only [walked, Functor.map, Except.map, Except.ok.injEq] at roots
    unfold Store.getCheckpointBlock
    simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq]
    exact ⟨start, startOk, other, walked, roots.symm⟩

/-- Every held block sits after its held parent, but for the anchor block. -/
private theorem read_child {store : Store preset fork}
    -- The hypothesis holds.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The hypothesis holds.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The hypothesis holds.
    (absent : store.blocks[anchorBlock.parentRoot]? = none) {epoch : Epoch} {start : Slot}
    -- The hypothesis holds.
    (startOk : computeStartSlotAtEpoch preset epoch = .ok start) {next final : Root}
    {block parent : BeaconBlock preset fork}
    -- The hypothesis holds.
    (held : store.blocks[next]? = some block)
    -- The hypothesis holds.
    (parentHeld : store.blocks[block.parentRoot]? = some parent) (above : start ≤ parent.slot)
    -- The hypothesis holds.
    (read : store.getCheckpointBlock block.parentRoot epoch = .ok final) :
    -- The conclusion holds.
    start < block.slot ∧ store.getCheckpointBlock next epoch = .ok final := by
  have lower := reachable.parentsBelow anchorSlot absent _ _ _ held parentHeld
  have past : start < block.slot := UInt64.lt_of_le_of_lt above lower
  refine ⟨past, ?_⟩
  have step := Store.getAncestor_step (node := ⟨next, .pending⟩) held
    (UInt64.not_le.mpr past) parentHeld lower
  have roots := Store.getAncestor_root (store := store)
    ⟨block.parentRoot, Store.parentPayloadStatus block parent⟩ .pending start
  unfold Store.getCheckpointBlock at read ⊢
  simp only [startOk, Except.mapError, bind, Except.bind] at read ⊢
  rw [step]
  cases one : store.getAncestor
      ⟨block.parentRoot, Store.parentPayloadStatus block parent⟩ start with
  | error fault =>
    cases two : store.getAncestor ⟨block.parentRoot, .pending⟩ start with
    | error other => simp [two] at read
    | ok other => simp [one, two, Functor.map, Except.map] at roots
  | ok visited =>
    cases two : store.getAncestor ⟨block.parentRoot, .pending⟩ start with
    | error other => simp [two] at read
    | ok other =>
      simp only [one, two, Functor.map, Except.map, Except.ok.injEq] at roots
      simp only [two, pure, Except.pure, Except.ok.injEq] at read ⊢
      rw [roots, read]

end

section

open EthLib EthLib.Base EthLib.Consensus

variable {preset : Preset} {config : Config} {fork : Fork} {a b : Store preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}

/-- The tree of a reader: the shared blocks on the finalized chain, from its epoch start on. -/
private def Tree (fork : Fork) (a b : Store preset fork) (first : Slot) (root : Root) : Prop :=
  ∃ block, a.blocks[root]? = some block ∧ b.blocks[root]? = some block ∧ first ≤ block.slot ∧
    a.getCheckpointBlock root a.finalizedCheckpoint.epoch = .ok a.finalizedCheckpoint.root ∧
    b.getCheckpointBlock root a.finalizedCheckpoint.epoch = .ok a.finalizedCheckpoint.root

/-- A walk starts at a held block. -/
private theorem walk_held {node ancestor : ForkChoiceNode} {slot : Slot}
    (walk : a.getAncestor node slot = .ok ancestor) :
    ∃ block, a.blocks[node.root]? = some block := by
  induction walk using Store.getAncestor_ok_induction with
  | stop node block found _ => exact ⟨block, found⟩
  | step node ancestor block parent found _ _ _ _ _ => exact ⟨block, found⟩

private theorem viable_same {root : Root}
    -- The hypothesis holds.
    (source : (a.getVotingSource config root).map (·.epoch) =
      (b.getVotingSource config root).map (·.epoch))
    -- The hypothesis holds.
    (clock : a.getCurrentStoreEpoch config = b.getCurrentStoreEpoch config)
    -- The hypothesis holds.
    (justified : a.justifiedCheckpoint = b.justifiedCheckpoint)
    -- The hypothesis holds.
    (finalized : a.finalizedCheckpoint = b.finalizedCheckpoint)
    -- The hypothesis holds.
    (read : a.getCheckpointBlock root a.finalizedCheckpoint.epoch =
      b.getCheckpointBlock root a.finalizedCheckpoint.epoch) :
    -- The conclusion holds.
    a.isViableLeaf config ⟨root, .pending⟩ =
      b.isViableLeaf config ⟨root, .pending⟩ := by
  simp only [Store.isViableLeaf, ← clock, ← justified, ← finalized, read]
  cases a.getCurrentStoreEpoch config with
  | error fault => rfl
  | ok now =>
    simp only [bind, Except.bind]
    cases one : a.getVotingSource config root with
    | error fault =>
      cases two : b.getVotingSource config root with
      | error other =>
        simp only [one, two, Except.map, Except.error.injEq] at source
        simp only [source]
      | ok other => simp [one, two, Except.map] at source
    | ok first =>
      cases two : b.getVotingSource config root with
      | error other => simp [one, two, Except.map] at source
      | ok other =>
        simp only [one, two, Except.map, Except.ok.injEq] at source
        simp only [source]

end

section

open EthLib EthLib.Base EthLib.Base.Uint64 EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork}

namespace Store

open EthLib.Consensus.Store

variable {config : Config} {store : Store preset fork}

private theorem updateCheckpoints_unrealizedFinalizedCheckpoint (justified finalized : Checkpoint) :
    (store.updateCheckpoints justified finalized).unrealizedFinalizedCheckpoint =
      store.unrealizedFinalizedCheckpoint := by
  rw [updateCheckpoints_eq]

private theorem finalized_le_updateCheckpoints (justified finalized : Checkpoint) :
    finalized.epoch ≤ (store.updateCheckpoints justified finalized).finalizedCheckpoint.epoch := by
  simp only [updateCheckpoints_eq, UInt64.le_iff_toNat_le, Checkpoint.toNat_epoch_ite]
  omega

/-- A tick within a slot keeps the unrealized justified checkpoint and may adopt it. -/
private theorem onTickPerSlot_realizes {s t : Store preset fork} {time : UInt64} {old new : Slot}
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The store `s` is at slot `old`.
    (oldOk : s.getCurrentSlot config = .ok old)
    -- The store `t` is at slot `new`.
    (newOk : t.getCurrentSlot config = .ok new)
    -- The tick within a slot takes `s` to `t`.
    (tick : s.onTickPerSlot config time = .ok t) :
    -- The unrealized justified checkpoint stays.
    t.unrealizedFinalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
      -- Either the justified checkpoint stays.
      (t.finalizedCheckpoint = s.finalizedCheckpoint ∨
        -- Or it becomes the unrealized one.
        t.finalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
          -- Then `new` is in a later epoch than `old`.
          computeEpochAtSlot preset old < computeEpochAtSlot preset new) ∧
      -- Suppose `new` is at most one slot after `old`.
      (new.toNat ≤ old.toNat + 1 →
        -- Suppose too that `new` is in a later epoch than `old`.
        computeEpochAtSlot preset old < computeEpochAtSlot preset new →
        -- Then the justified epoch after is at least the unrealized justified epoch before.
        s.unrealizedFinalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch) := by
  have clock : ({s with timeMs := time} : Store preset fork).getCurrentSlot config = .ok new := by
    simpa only [Store.getCurrentSlot, (Store.onTickPerSlot_frame tick).1,
      (Store.onTickPerSlot_frame tick).2.1] using newOk
  have boundary (step : new.toNat ≤ old.toNat + 1)
      (cross : computeEpochAtSlot preset old < computeEpochAtSlot preset new) :
      old < new ∧ computeSlotsSinceEpochStart preset new = .ok 0 := by
    have lt := UInt64.lt_iff_toNat_lt.mp cross
    simp only [computeEpochAtSlot, UInt64.toNat_div] at lt
    have low := (Nat.div_lt_iff_lt_mul positive).mp lt
    have high := Nat.div_mul_le_self new.toNat preset.SLOTS_PER_EPOCH.toNat
    have rounded := (computeStartSlotAtEpoch_ok_iff.mp
      (computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) new)).2
    have same : new / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH = new := by
      apply UInt64.toNat_inj.mp
      rw [rounded, computeEpochAtSlot, UInt64.toNat_div]
      omega
    refine ⟨UInt64.lt_iff_toNat_lt.mpr (by omega), ?_⟩
    simp [computeSlotsSinceEpochStart, computeStartSlotAtEpoch_computeEpochAtSlot, same,
      bind, Except.bind, pure, Except.pure]
  unfold Store.onTickPerSlot at tick
  simp only [bind_ok_iff, oldOk, clock, Except.ok.injEq] at tick
  obtain ⟨_, rfl, _, rfl, offset, offsetOk, tick⟩ := tick
  split at tick
  · rename_i realize
    obtain ⟨lt, rfl⟩ := realize
    have cross := epoch_lt_of_offset_zero lt (mapError_ok_iff.mp offsetOk)
    split at tick <;>
    · cases Except.ok.inj tick
      exact ⟨updateCheckpoints_unrealizedFinalizedCheckpoint _ _,
        (updateCheckpoints_finalizedCheckpoint _ _ _).imp id fun eq => ⟨eq, cross⟩,
        fun _ _ => finalized_le_updateCheckpoints _ _⟩
  · rename_i kept
    split at tick <;>
    · cases Except.ok.inj tick
      refine ⟨rfl, .inl rfl, fun step cross => ?_⟩
      obtain ⟨lt, zero⟩ := boundary step cross
      rw [zero] at offsetOk
      have eq : offset = 0 := by simpa [Except.mapError] using offsetOk.symm
      exact (kept ⟨lt, eq⟩).elim

/-- A forward tick keeps the unrealized justified checkpoint, and adopts it across an epoch. -/
private theorem onTick_finalizedCheckpoint_of_unrealized {s t : Store preset fork} {time : UInt64}
    {old : Slot}
    -- An epoch has at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The store `s` is at slot `old`.
    (oldOk : s.getCurrentSlot config = .ok old)
    -- The time of the tick is at or after the time of `s`.
    (forward : s.timeMs ≤ time)
    -- The tick takes `s` to `t`.
    (tick : s.onTick config time = .ok t) :
    -- The store `t` is at a slot `current`, at or after `old`.
    ∃ current, t.getCurrentSlot config = .ok current ∧ old ≤ current ∧
      -- The unrealized justified checkpoint stays.
      t.unrealizedFinalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
      -- Either the justified checkpoint stays.
      (t.finalizedCheckpoint = s.finalizedCheckpoint ∨
        -- Or it becomes the unrealized one.
        t.finalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
          -- Then `current` is in a later epoch than `old`.
          computeEpochAtSlot preset old < computeEpochAtSlot preset current) ∧
      -- Suppose `current` is in a later epoch than `old`.
      (computeEpochAtSlot preset old < computeEpochAtSlot preset current →
        -- Then the justified epoch after is at least the unrealized justified epoch before.
        s.unrealizedFinalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch) := by
  obtain ⟨current, currentOk, le, pending, justified, realized, -⟩ := onTick_slot_induction
    (fun u slot => u.unrealizedFinalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
      (u.finalizedCheckpoint = s.finalizedCheckpoint ∨
        u.finalizedCheckpoint = s.unrealizedFinalizedCheckpoint ∧
          computeEpochAtSlot preset old < computeEpochAtSlot preset slot) ∧
      (computeEpochAtSlot preset old < computeEpochAtSlot preset slot →
        s.unrealizedFinalizedCheckpoint.epoch ≤ u.finalizedCheckpoint.epoch) ∧
      computeEpochAtSlot preset old ≤ computeEpochAtSlot preset slot)
    (fun {u v _ before after} beforeOk afterOk le next ⟨pending, justified, realized, oldLe⟩
        tick => by
      obtain ⟨same, step, stepRealized⟩ := onTickPerSlot_realizes positive beforeOk afterOk tick
      have afterLe : computeEpochAtSlot preset before ≤ computeEpochAtSlot preset after :=
        UInt64.le_iff_toNat_le.mpr (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp le))
      refine ⟨same.trans pending, ?_, fun cross => ?_, UInt64.le_trans oldLe afterLe⟩
      · rcases step with eq | ⟨eq, cross⟩
        · rcases justified with eq' | ⟨eq', cross'⟩
          · exact .inl (eq.trans eq')
          · exact .inr ⟨eq.trans eq', UInt64.lt_of_lt_of_le cross' afterLe⟩
        · exact .inr ⟨eq.trans pending, UInt64.lt_of_le_of_lt oldLe cross⟩
      · by_cases first : computeEpochAtSlot preset old < computeEpochAtSlot preset before
        · exact UInt64.le_trans (realized first) (Store.onTickPerSlot_frame tick).2.2.1.2.epoch_le
        · rw [← pending]
          exact stepRealized next (UInt64.lt_of_le_of_lt (UInt64.not_lt.mp first) cross))
    oldOk forward
    ⟨rfl, .inl rfl, fun cross => (UInt64.lt_irrefl _ cross).elim, UInt64.le_refl _⟩ tick
  exact ⟨current, currentOk, le, pending, justified, realized⟩

/-- The pull-up of each held block is at most the unrealized justified checkpoint.

It is at most the justified checkpoint once the epoch is past that of the block. -/
private def Adoption (_config : Config) (store : Store preset fork) (epoch : Epoch) :
    Prop :=
  ∀ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
    store.blocks[root]? = some block → store.blockStates[root]? = some state →
    processJustificationAndFinalization state = .ok pulled →
    pulled.finalizedCheckpoint.epoch ≤ store.unrealizedFinalizedCheckpoint.epoch ∧
      (computeEpochAtSlot preset block.slot < epoch →
        pulled.finalizedCheckpoint.epoch ≤ store.finalizedCheckpoint.epoch)

/-- Replacing the unrealized checkpoints lowers no unrealized justified epoch. -/
private theorem unrealized_bounds (s : Store preset fork) (j f : Checkpoint) :
    s.unrealizedFinalizedCheckpoint.epoch ≤
        (s.updateUnrealizedCheckpoints j f).unrealizedFinalizedCheckpoint.epoch ∧
      f.epoch ≤ (s.updateUnrealizedCheckpoints j f).unrealizedFinalizedCheckpoint.epoch := by
  simp only [Store.updateUnrealizedCheckpoints_eq, UInt64.le_iff_toNat_le,
    Checkpoint.toNat_epoch_ite]
  omega

/-- A block that the store adds runs the pull-up of its state, on a store with its checkpoints. -/
private theorem onBlock_pulledUp {before after : Store preset fork} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    -- The store handles the signed block and becomes `after`.
    (added : before.onBlock config checks sources signed = .ok after) :
    -- A known block leaves the store as it was.
    after = before ∨ ∃ (blockRoot : Root) (state pulled : BeaconState preset fork)
        (base : Store preset fork) (epoch : Epoch),
      -- Otherwise the block has the root `blockRoot`.
      SszType.hashTreeRoot signed.message = .ok blockRoot ∧
      -- The store before held no block at that root.
      ¬ before.blocks.contains blockRoot ∧
      -- A new block enters the store at its root, with the state after it.
      after.blocks = before.blocks.insert blockRoot signed.message ∧
      after.blockStates = before.blockStates.insert blockRoot state ∧
      -- The store pulls up the state of the block, by justification and finalization.
      processJustificationAndFinalization state = .ok pulled ∧
      -- The store before the block is in the epoch `epoch`.
      before.getCurrentStoreEpoch config = .ok epoch ∧
      -- The store before the pull-up has the old justified checkpoint or the state's current one.
      (base.finalizedCheckpoint = before.finalizedCheckpoint ∨
        base.finalizedCheckpoint = state.finalizedCheckpoint) ∧
      -- Its finalized checkpoint is that of the store before the block or that of the state.
      (base.finalizedCheckpoint = before.finalizedCheckpoint ∨
        base.finalizedCheckpoint = state.finalizedCheckpoint) ∧
      -- Its unrealized justified checkpoint is that of the store before the block.
      base.unrealizedFinalizedCheckpoint = before.unrealizedFinalizedCheckpoint ∧
      -- Either the epoch of the block is before the store's epoch.
      ((computeEpochAtSlot preset signed.message.slot < epoch ∧
          -- Then the pull-up records the pulled-up checkpoints as unrealized, then as realized.
          after = (base.updateUnrealizedCheckpoints pulled.currentJustifiedCheckpoint
            pulled.finalizedCheckpoint).updateCheckpoints pulled.currentJustifiedCheckpoint
              pulled.finalizedCheckpoint) ∨
        -- Or the epoch of the block is not before the store's epoch.
        (¬ computeEpochAtSlot preset signed.message.slot < epoch ∧
          -- Then the pull-up records the pulled-up checkpoints as unrealized only.
          after = base.updateUnrealizedCheckpoints pulled.currentJustifiedCheckpoint
            pulled.finalizedCheckpoint)) := by
  have original := added
  unfold Store.onBlock at added
  simp only [bind_ok_iff] at added
  obtain ⟨blockRoot, hashed, added⟩ := added
  split at added
  · cases added
    exact .inl rfl
  rename_i fresh
  have hashed := mapError_ok_iff.mp hashed
  obtain ⟨blockFields, -, state', -, -, stateFields⟩ := Store.onBlock_insert hashed fresh original
  unfold Store.addBlock at added
  simp only [bind_ok_iff] at added
  obtain ⟨state, transitioned, head, _, voted, vote, recorded, record, boosted,
      boost, added⟩ :=
    added
  obtain ⟨_, _, rfl⟩ := Store.recordBlockPtcVotes_onlyPtcVotes vote
  obtain ⟨-, recordBlocks, recordStates, recordClock, recordSame, -⟩ :=
    Store.recordBlockTimeliness_frame record
  obtain ⟨-, boostBlocks, boostStates, boostClock, boostSame, -⟩ :=
    Store.updateProposerBoostRoot_frame boost
  have stateAt := stateFields
  rw [(Store.computePulledUpTip_frame added).2.2.1, Store.updateCheckpoints_blockStates,
    boostStates, recordStates] at stateAt
  have same : state' = state := by
    have := congrArg (·[blockRoot]?) stateAt
    simpa using this.symm
  subst state'
  unfold Store.computePulledUpTip at added
  simp only [bind_ok_iff] at added
  obtain ⟨s, found, pulled, processed, block, blockOk, now, nowOk, added⟩ := added
  have found := Store.blockState_ok_iff.mp found
  rw [Store.updateCheckpoints_blockStates, boostStates, recordStates] at found
  simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at found
  subst s
  have blockFound := Store.block_ok_iff.mp blockOk
  rw [Store.updateUnrealizedCheckpoints_blocks, Store.updateCheckpoints_blocks, boostBlocks,
    recordBlocks] at blockFound
  simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at blockFound
  subst block
  have boostedClock := recordClock.trans boostClock
  have clock : before.getCurrentStoreEpoch config = .ok now := by
    simp only [Store.getCurrentStoreEpoch, Store.getCurrentSlot,
      Store.updateUnrealizedCheckpoints_timeMs, Store.updateUnrealizedCheckpoints_genesisTimeMs,
      Store.updateCheckpoints_timeMs, Store.updateCheckpoints_genesisTimeMs, boostedClock.1,
      boostedClock.2] at nowOk
    simpa [Store.getCurrentStoreEpoch, Store.getCurrentSlot] using nowOk
  have justified := boosted.updateCheckpoints_finalizedCheckpoint state.currentJustifiedCheckpoint
    state.finalizedCheckpoint
  rw [boostSame.finalized, recordSame.finalized] at justified
  have finalized : (boosted.updateCheckpoints state.currentJustifiedCheckpoint
      state.finalizedCheckpoint).finalizedCheckpoint = before.finalizedCheckpoint ∨
      (boosted.updateCheckpoints state.currentJustifiedCheckpoint
        state.finalizedCheckpoint).finalizedCheckpoint = state.finalizedCheckpoint := by
    have same : boosted.finalizedCheckpoint = before.finalizedCheckpoint := by
      rw [boostSame.finalized, recordSame.finalized]
    exact (boosted.updateCheckpoints_finalizedCheckpoint _ _).imp_left (·.trans same)
  refine .inr ⟨blockRoot, state, pulled,
    { boosted.updateCheckpoints state.currentJustifiedCheckpoint state.finalizedCheckpoint with
      unrealizedJustifications := (boosted.updateCheckpoints state.currentJustifiedCheckpoint
        state.finalizedCheckpoint).unrealizedJustifications.insert blockRoot
          pulled.currentJustifiedCheckpoint }, now, hashed, fresh, blockFields, stateFields,
    mapError_ok_iff.mp processed, clock, justified, finalized, ?_, ?_⟩
  · show (boosted.updateCheckpoints _ _).unrealizedFinalizedCheckpoint = _
    rw [updateCheckpoints_unrealizedFinalizedCheckpoint, boostSame.unrealizedFinalized,
      recordSame.unrealizedFinalized]
  · split at added
    · exact .inl ⟨‹_›, (Except.ok.inj added).symm⟩
    · exact .inr ⟨‹_›, (Except.ok.inj added).symm⟩

/-- Importing a block lowers no pending finalized epoch. -/
private theorem onBlock_raised {before after : Store preset fork}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (added : before.onBlock config checks sources signed = .ok after) :
    before.unrealizedFinalizedCheckpoint.epoch ≤ after.unrealizedFinalizedCheckpoint.epoch := by
  rcases onBlock_pulledUp added with rfl | ⟨blockRoot, state, pulled, base, epoch, -, -, -,
      states, run, -, mid, -, baseU, moved⟩
  · exact UInt64.le_refl _
  have bounds := unrealized_bounds base pulled.currentJustifiedCheckpoint
    pulled.finalizedCheckpoint
  rw [baseU] at bounds
  rcases moved with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [updateCheckpoints_unrealizedFinalizedCheckpoint]
    exact bounds.1
  · exact bounds.1

/-- Importing a block adopts its pull-up without losing those of the other blocks. -/
private theorem adoption_block {before after : Store preset fork} {epoch : Epoch}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (clock : before.getCurrentStoreEpoch config = .ok epoch)
    (old : Adoption config before epoch)
    (added : before.onBlock config checks sources signed = .ok after) :
    Adoption config after epoch := by
  have monotone := Store.onBlock_checkpointsAdvance added
  have raised := onBlock_raised added
  rcases onBlock_pulledUp added with rfl | ⟨blockRoot, state, pulled, base, now, -, -,
      blockFields, fields, run, nowOk, -, -, -, moved⟩
  · exact old
  cases Except.ok.inj (nowOk.symm.trans clock)
  have pending := unrealized_bounds base pulled.currentJustifiedCheckpoint
    pulled.finalizedCheckpoint
  have finish (pendingNew : pulled.finalizedCheckpoint.epoch ≤
        after.unrealizedFinalizedCheckpoint.epoch)
      (realized : computeEpochAtSlot preset signed.message.slot < epoch →
        pulled.finalizedCheckpoint.epoch ≤ after.finalizedCheckpoint.epoch) :
      Adoption config after epoch := by
    intro r b s p known held runAt
    rw [fields, Std.TreeMap.getElem?_insert] at held
    rw [blockFields, Std.TreeMap.getElem?_insert] at known
    split at held
    · rename_i eq
      simp only [eq, ↓reduceIte] at known
      cases held
      cases known
      cases Except.ok.inj (run.symm.trans runAt)
      exact ⟨pendingNew, realized⟩
    · rename_i ne
      simp only [ne, ↓reduceIte] at known
      obtain ⟨a, b⟩ := old r b s p known held runAt
      exact ⟨UInt64.le_trans a raised,
        fun earlier => UInt64.le_trans (b earlier) monotone.2.epoch_le⟩
  rcases moved with ⟨-, rfl⟩ | ⟨notEarlier, rfl⟩
  · apply finish
    · rw [updateCheckpoints_unrealizedFinalizedCheckpoint]
      exact pending.2
    · intro _
      exact finalized_le_updateCheckpoints _ _
  · apply finish pending.2
    intro earlier
    exact (notEarlier earlier).elim

end Store

variable {config : Config} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork}

/-- Forward clocks adopt the pull-up of each held block by the epoch after that block. -/
private theorem adoption {store : Store preset fork} (anchor : Invariant anchorState)
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS) :
    ∃ current, store.getCurrentSlot config = .ok current ∧
      Store.Adoption config store (computeEpochAtSlot preset current) := by
  induction forward with
  | anchor made =>
    refine ⟨anchorState.slot, getCurrentSlot_getForkchoiceStore slots made, ?_⟩
    obtain ⟨_, _, _, states⟩ := getForkchoiceStore_maps made
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    intro root block state pulled _ held run
    rw [states, getElem?_insert_root] at held
    split at held
    · cases Option.some.inj held
      have kept := processJustificationAndFinalization_invariant anchor.ordered anchor.settled run
      have bound := UInt64.le_trans (Store.finalized_le_currentJustified kept.1) kept.2.2.1
      exact ⟨anchorRun.unrealizedFinalizedCheckpointOk ▸ bound,
        fun _ => anchorRun.finalizedCheckpointOk ▸ bound⟩
    · simp at held
  | tick _ le tick ih =>
    obtain ⟨old, clock, oldAdoption⟩ := ih
    obtain ⟨current, currentOk, _, same, _, realized⟩ :=
      Store.onTick_finalizedCheckpoint_of_unrealized positive clock le tick
    refine ⟨current, currentOk, ?_⟩
    intro root block state pulled known held run
    obtain ⟨a, b⟩ := oldAdoption root block state pulled
      ((Store.onTick_frame tick).2.2.1 ▸ known) ((Store.onTick_frame tick).2.2.2 ▸ held) run
    refine ⟨same ▸ a, fun earlier => ?_⟩
    by_cases cross : computeEpochAtSlot preset old < computeEpochAtSlot preset current
    · exact UInt64.le_trans a (realized cross)
    · exact UInt64.le_trans (b (UInt64.lt_of_lt_of_le earlier (UInt64.not_lt.mp cross)))
        (Store.onTick_frame tick).2.1.2.epoch_le
  | block _ added ih =>
    obtain ⟨current, clock, h⟩ := ih
    exact ⟨current, (Store.onBlock_sameClock added).getCurrentSlot.trans clock,
      Store.adoption_block (by simp [Store.getCurrentStoreEpoch, clock, bind, Except.bind,
        pure, Except.pure]) h added⟩
  | attestation _ attested ih =>
    obtain ⟨current, clock, h⟩ := ih
    refine ⟨current, (Store.onAttestation_sameClock attested).getCurrentSlot.trans clock, ?_⟩
    have frame := Store.onAttestation_frame attested
    intro root block state pulled known held run
    obtain ⟨a, b⟩ := h root block state pulled (frame.2.1 ▸ known) (frame.2.2.1 ▸ held) run
    exact ⟨by rw [frame.2.2.2.1.unrealizedFinalized]; exact a,
      fun earlier => by rw [frame.2.2.2.1.finalized]; exact b earlier⟩
  | attesterSlashing _ slashed ih =>
    obtain ⟨current, clock, h⟩ := ih
    refine ⟨current, (Store.onAttesterSlashing_sameClock slashed).getCurrentSlot.trans clock, ?_⟩
    have frame := Store.onAttesterSlashing_frame slashed
    intro root block state pulled known held run
    obtain ⟨a, b⟩ := h root block state pulled (frame.2.1 ▸ known) (frame.2.2.1 ▸ held) run
    exact ⟨by rw [frame.2.2.2.1.unrealizedFinalized]; exact a,
      fun earlier => by rw [frame.2.2.2.1.finalized]; exact b earlier⟩
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- A checkpoint from the anchor, from a held state, or from the pull-up of a held block.

The epoch of that block satisfies `bound`. -/
private def FromHeld (store : Store preset fork) (checkpoint : Checkpoint)
    (bound : Epoch → Prop) : Prop :=
  (∃ root, Serialization.Ssz.SszType.hashTreeRoot anchorBlock = .ok root ∧
    checkpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
  (∃ (root : Root) (state : BeaconState preset fork),
    store.blockStates[root]? = some state ∧
      checkpoint = state.finalizedCheckpoint) ∨
  ∃ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
    store.blocks[root]? = some block ∧ store.blockStates[root]? = some state ∧
    processJustificationAndFinalization state = .ok pulled ∧
    checkpoint = pulled.finalizedCheckpoint ∧
    bound (computeEpochAtSlot preset block.slot)

/-- A checkpoint from the anchor or a held block keeps that origin as the store grows. -/
private theorem FromHeld.mono
    -- The stores before and after, a checkpoint, and two bounds on an epoch.
    {store after : Store preset fork} {checkpoint : Checkpoint}
    {bound weaker : Epoch → Prop}
    -- In the store before, the checkpoint comes from the anchor or a held block, under `bound`.
    (held : FromHeld (anchorState := anchorState) (anchorBlock :=
      anchorBlock) store checkpoint
      bound)
    -- The store after keeps every block of the store before.
    (blocks : ∀ (r : Root) (b : BeaconBlock preset fork), store.blocks[r]? = some b →
      after.blocks[r]? = some b)
    -- The store after keeps every block state of the store before.
    (states : ∀ (r : Root) (s : BeaconState preset fork), store.blockStates[r]? = some s →
      after.blockStates[r]? = some s)
    -- Each epoch that satisfies `bound` satisfies `weaker`.
    (weaken : ∀ epoch, bound epoch → weaker epoch) :
    -- In the store after, it comes from the anchor or a held block, under `weaker`.
    FromHeld (anchorState := anchorState) (anchorBlock :=
      anchorBlock) after checkpoint
      weaker := by
  rcases held with anchored | ⟨r, s, found, eq⟩ | ⟨r, b, s, p, known, found, run, eq, le⟩
  · exact .inl anchored
  · exact .inr (.inl ⟨r, s, states r s found, eq⟩)
  · exact .inr (.inr ⟨r, b, s, p, blocks r b known, states r s found, run, eq, weaken _ le⟩)

/-- The justified checkpoint comes from before the current epoch; the pending one from no later. -/
private def Origins (store : Store preset fork) (epoch : Epoch) : Prop :=
  FromHeld (anchorState := anchorState) (anchorBlock := anchorBlock) store
      store.finalizedCheckpoint (· < epoch) ∧
    FromHeld (anchorState := anchorState) (anchorBlock := anchorBlock) store
      store.unrealizedFinalizedCheckpoint (· ≤ epoch)

/-- Replacing the unrealized checkpoints keeps the pending one, or adopts the given one. -/
private theorem updateUnrealized_cases (s : Store preset fork) (j f : Checkpoint) :
    (s.updateUnrealizedCheckpoints j f).unrealizedFinalizedCheckpoint =
        s.unrealizedFinalizedCheckpoint ∨
      (s.updateUnrealizedCheckpoints j f).unrealizedFinalizedCheckpoint = f := by
  rw [Store.updateUnrealizedCheckpoints_eq]
  dsimp only
  split
  · exact .inr rfl
  · exact .inl rfl

/-- Importing a block keeps the origins. -/
private theorem origins_block
    -- The stores before and after, and an epoch.
    {before after : Store preset fork} {epoch : Epoch}
    -- The checks of signatures, the sources of the block and the signed block.
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The store before is reachable from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock before)
    -- The current epoch of the store before is `epoch`.
    (clock : before.getCurrentStoreEpoch config = .ok epoch)
    -- The store before has the origins at that epoch.
    (old : Origins (anchorState := anchorState) (anchorBlock :=
      anchorBlock) before epoch)
    -- The store imports the block and gives the store after.
    (added : before.onBlock config checks sources signed = .ok after) :
    -- The updated store keeps the origins invariant.
    Origins (anchorState := anchorState) (anchorBlock :=
      anchorBlock) after epoch := by
  -- The new justified checkpoint is the state's, or its pull-up for a block of an earlier epoch.
  have original := added
  -- The new pending checkpoint is the pull-up.
  rcases Store.onBlock_pulledUp added with rfl | ⟨blockRoot, state, pulled, base, now, hashed,
      fresh, blockFields, fields, run, nowOk, baseJ, -, baseU, moved⟩
  · exact old
  cases Except.ok.inj (nowOk.symm.trans clock)
  obtain ⟨⟨current, currentOk, slotLe⟩, _⟩ := Store.onBlock_checks hashed fresh original
  have epochEq : computeEpochAtSlot preset current = epoch :=
    (Store.getCurrentStoreEpoch_eq currentOk clock).symm
  have blockLe : computeEpochAtSlot preset signed.message.slot ≤ epoch := by
    rw [← epochEq, UInt64.le_iff_toNat_le]
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp slotLe)
  have keepBlocks : ∀ (r : Root) (b : BeaconBlock preset fork),
      before.blocks[r]? = some b → after.blocks[r]? = some b :=
    fun _ _ => Store.onBlock_blocks_of_found original
  have keepStates : ∀ (r : Root) (s : BeaconState preset fork),
      before.blockStates[r]? = some s → after.blockStates[r]? = some s := by
    intro r s found
    obtain ⟨b, known⟩ := reached.known_of_blockState found
    rw [fields, getElem?_insert_root]
    split
    · rename_i same
      subst same
      exact absurd (by rw [Std.TreeMap.contains_eq_isSome_getElem?, known]; rfl) fresh
    · exact found
  have newBlock : after.blocks[blockRoot]? = some signed.message := by
    rw [blockFields, getElem?_insert_root]
    simp
  have newState : after.blockStates[blockRoot]? = some state := by
    rw [fields, getElem?_insert_root]
    simp
  have pulledHeld (bound : Epoch → Prop) (holds : bound (computeEpochAtSlot preset
      signed.message.slot)) :
      -- The store after has the origins at the same epoch.
      FromHeld (anchorState := anchorState) (anchorBlock := anchorBlock) after
        pulled.finalizedCheckpoint bound :=
    .inr (.inr ⟨blockRoot, signed.message, state, pulled, newBlock, newState, run, rfl, holds⟩)
  have oldJ := old.1.mono keepBlocks keepStates (fun _ h => h)
  have oldU := old.2.mono keepBlocks keepStates (fun _ h => h)
  -- The store before the pull-up, with the realized update from the new state.
  have baseJ : FromHeld (anchorState := anchorState) (anchorBlock :=
    anchorBlock) after
      base.finalizedCheckpoint (· < epoch) := by
    rcases baseJ with eq | eq
    · rw [eq]
      exact oldJ
    · rw [eq]
      exact .inr (.inl ⟨blockRoot, state, newState, rfl⟩)
  have baseU : FromHeld (anchorState := anchorState) (anchorBlock :=
    anchorBlock) after
      base.unrealizedFinalizedCheckpoint (· ≤ epoch) := by
    rw [baseU]
    exact oldU
  have pending : FromHeld (anchorState := anchorState) (anchorBlock :=
    anchorBlock) after
      (base.updateUnrealizedCheckpoints pulled.currentJustifiedCheckpoint
        pulled.finalizedCheckpoint).unrealizedFinalizedCheckpoint (· ≤ epoch) := by
    rcases updateUnrealized_cases base pulled.currentJustifiedCheckpoint
      pulled.finalizedCheckpoint with eq | eq
    · rw [eq]
      exact baseU
    · rw [eq]
      exact pulledHeld _ blockLe
  rcases moved with ⟨earlier, rfl⟩ | ⟨-, rfl⟩
  · refine ⟨?_, ?_⟩
    · rcases Store.updateCheckpoints_finalizedCheckpoint _ pulled.currentJustifiedCheckpoint
        pulled.finalizedCheckpoint with eq | eq
      · rw [eq, Store.updateUnrealizedCheckpoints_finalizedCheckpoint]
        exact baseJ
      · rw [eq]
        exact pulledHeld _ earlier
    · rw [Store.updateCheckpoints_unrealizedFinalizedCheckpoint]
      exact pending
  · refine ⟨?_, pending⟩
    rw [Store.updateUnrealizedCheckpoints_finalizedCheckpoint]
    exact baseJ

/-- Forward clocks keep the origins of both justified fields. -/
private theorem origins_forward {store : Store preset fork}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    (forward : Store.ForwardReachable config anchorState anchorBlock store) :
    ∃ current, store.getCurrentSlot config = .ok current ∧
      -- The updated store keeps the origins invariant.
    Origins (anchorState := anchorState) (anchorBlock := anchorBlock) store
        (computeEpochAtSlot preset current) := by
  induction forward with
  | anchor made =>
    refine ⟨anchorState.slot, getCurrentSlot_getForkchoiceStore slots made, ?_⟩
    obtain ⟨anchorRun⟩ := getForkchoiceStore_ok made
    exact ⟨.inl ⟨anchorRun.anchorRoot, anchorRun.anchorRootOk, anchorRun.finalizedCheckpointOk⟩,
      .inl ⟨anchorRun.anchorRoot, anchorRun.anchorRootOk,
        anchorRun.unrealizedFinalizedCheckpointOk⟩⟩
  | tick _ le tick ih =>
    obtain ⟨old, clock, oldJ, oldU⟩ := ih
    obtain ⟨current, currentOk, slotLe, same, justified, _⟩ :=
      Store.onTick_finalizedCheckpoint_of_unrealized positive clock le tick
    have epochLe : computeEpochAtSlot preset old ≤ computeEpochAtSlot preset current :=
      UInt64.le_iff_toNat_le.mpr (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp slotLe))
    have frame := Store.onTick_frame tick
    refine ⟨current, currentOk, ?_, ?_⟩
    · rcases justified with eq | ⟨eq, cross⟩
      · rw [eq]
        exact oldJ.mono (fun r b h => by rw [frame.2.2.1]; exact h)
          (fun r s h => by rw [frame.2.2.2]; exact h)
          (fun _ h => UInt64.lt_of_lt_of_le h epochLe)
      · rw [eq]
        exact oldU.mono (fun r b h => by rw [frame.2.2.1]; exact h)
          (fun r s h => by rw [frame.2.2.2]; exact h)
          (fun _ h => UInt64.lt_of_le_of_lt h cross)
    · rw [same]
      exact oldU.mono (fun r b h => by rw [frame.2.2.1]; exact h)
        (fun r s h => by rw [frame.2.2.2]; exact h)
        (fun _ h => UInt64.le_trans h epochLe)
  | block previous added ih =>
    obtain ⟨current, clock, h⟩ := ih
    exact ⟨current, (Store.onBlock_sameClock added).getCurrentSlot.trans clock,
      origins_block previous.reachable (by simp [Store.getCurrentStoreEpoch, clock, bind,
        Except.bind, pure, Except.pure]) h added⟩
  | attestation _ attested ih =>
    obtain ⟨current, clock, h⟩ := ih
    refine ⟨current, (Store.onAttestation_sameClock attested).getCurrentSlot.trans clock, ?_⟩
    have frame := Store.onAttestation_frame attested
    rw [Origins, frame.2.2.2.1.finalized, frame.2.2.2.1.unrealizedFinalized]
    exact ⟨h.1.mono (fun r b k => by rw [frame.2.1]; exact k)
        (fun r s k => by rw [frame.2.2.1]; exact k) (fun _ k => k),
      h.2.mono (fun r b k => by rw [frame.2.1]; exact k)
        (fun r s k => by rw [frame.2.2.1]; exact k) (fun _ k => k)⟩
  | attesterSlashing _ slashed ih =>
    obtain ⟨current, clock, h⟩ := ih
    refine ⟨current, (Store.onAttesterSlashing_sameClock slashed).getCurrentSlot.trans clock, ?_⟩
    have frame := Store.onAttesterSlashing_frame slashed
    rw [Origins, frame.2.2.2.1.finalized, frame.2.2.2.1.unrealizedFinalized]
    exact ⟨h.1.mono (fun r b k => by rw [frame.2.1]; exact k)
        (fun r s k => by rw [frame.2.2.1]; exact k) (fun _ k => k),
      h.2.mono (fun r b k => by rw [frame.2.1]; exact k)
        (fun r s k => by rw [frame.2.2.1]; exact k) (fun _ k => k)⟩
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- The finalized checkpoint of a store is from the anchor, a held state or a held block. -/
private theorem finalized_origins {store : Store preset fork}
    -- The hypothesis holds.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    -- The hypothesis holds.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    {current : Slot}
    -- The hypothesis holds.
    (currentOk : store.getCurrentSlot config = .ok current) :
    -- The conclusion holds.
    (∃ root, Serialization.Ssz.SszType.hashTreeRoot anchorBlock = .ok root ∧
      store.finalizedCheckpoint = ({ epoch := getCurrentEpoch anchorState, root } : Checkpoint)) ∨
    (∃ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some state ∧
        store.finalizedCheckpoint = state.finalizedCheckpoint) ∨
    ∃ (root : Root) (block : BeaconBlock preset fork) (state pulled : BeaconState preset fork),
      store.blocks[root]? = some block ∧ store.blockStates[root]? = some state ∧
      processJustificationAndFinalization state = .ok pulled ∧
      store.finalizedCheckpoint = pulled.finalizedCheckpoint ∧
      computeEpochAtSlot preset block.slot < computeEpochAtSlot preset current := by
  obtain ⟨now, nowOk, origins, _⟩ := origins_forward positive slots forward
  cases Except.ok.inj (currentOk.symm.trans nowOk)
  exact origins

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {a b store : Store preset fork}
  {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {firstState : BeaconState preset fork} {firstBlock : BeaconBlock preset fork}

/-- A reachable store keeps each block at its own root. -/
private theorem own_root (reachable : Store.Reachable config anchorState anchorBlock store) :
    ∀ (root : Root) (block : BeaconBlock preset fork), store.blocks[root]? = some block →
      SszType.hashTreeRoot block = .ok root := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRoot, hashed, blocks, -⟩ := getForkchoiceStore_maps made
    intro root block found
    rw [blocks, getElem?_insert_root] at found
    split at found
    · rename_i same
      cases found
      exact same ▸ hashed
    · simp at found
  | tick _ ticked ih => rw [(Store.onTick_frame ticked).2.2.1]; exact ih
  | block previous added ih =>
    intro root block found
    rcases Store.onBlock_pulledUp added with rfl | ⟨blockRoot, _, _, _, _, hashed, -, blocks, -⟩
    · exact ih root block found
    · rw [blocks, getElem?_insert_root] at found
      split at found
      · rename_i same
        cases found
        exact same ▸ hashed
      · exact ih root block found
  | attestation _ attested ih => rw [(Store.onAttestation_frame attested).2.1]; exact ih
  | attesterSlashing _ slashed ih => rw [(Store.onAttesterSlashing_frame slashed).2.1]; exact ih
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- An engine that accepts every payload. -/
private def anyEngine : ExecutionEngine preset fork where
  isValidBlockHash _ _ _ := true
  isValidVersionedHashes _ := true
  notifyNewPayload _ _ _ := true
  verifyAndNotifyNewPayload _ := .ok true

/-- The answer of the engine does not change the state after a payload. -/
private theorem payload_any {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork ∧ fork < .glamsterdam}
    (ran : processExecutionPayload config engine state body bellatrix = .ok after) :
    processExecutionPayload config anyEngine state body bellatrix = .ok after := by
  unfold processExecutionPayload at ran ⊢
  simp only [bind_ok_iff] at ran ⊢
  obtain ⟨_, h1, mix, h2, _, h3, time, h4, _, h5, _, h6, valid, h7, _, h8, header, h9, h10⟩ := ran
  exact ⟨_, h1, mix, h2, _, h3, time, h4, _, h5, _, h6, true, rfl, (), rfl, header, h9, h10⟩

private theorem execution_any {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ran : processBlockExecution config checks engine state body bellatrix = .ok after) :
    processBlockExecution config checks anyEngine state body bellatrix = .ok after := by
  unfold processBlockExecution at ran ⊢
  by_cases gloas : .glamsterdam ≤ fork
  · simpa only [gloas, ↓reduceDIte] using ran
  simp only [gloas, ↓reduceDIte] at ran ⊢
  by_cases capella : .shapella ≤ fork
  · simp only [capella, ↓reduceDIte, bind_ok_iff] at ran ⊢
    obtain ⟨paid, one, two⟩ := ran
    exact ⟨paid, one, payload_any two⟩
  · simp only [capella, ↓reduceDIte] at ran ⊢
    by_cases enabled : isExecutionEnabled state body ⟨bellatrix, Nat.lt_of_not_le gloas⟩
    · simp only [enabled, ↓reduceIte] at ran ⊢
      exact payload_any ran
    · simpa only [enabled, Bool.false_eq_true, ↓reduceIte] using ran

private theorem before_any {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    (ran : stateBeforeOperations config checks engine state block = .ok after) :
    stateBeforeOperations config checks anyEngine state block = .ok after := by
  unfold stateBeforeOperations at ran ⊢
  simp only [bind_ok_iff] at ran ⊢
  obtain ⟨s1, h1, s2, h2, s3, h3, rest⟩ := ran
  refine ⟨s1, h1, s2, h2, s3, ?_, rest⟩
  by_cases bellatrix : .bellatrix ≤ fork
  · simp only [bellatrix, ↓reduceDIte] at h3 ⊢
    exact execution_any h3
  · simpa only [bellatrix, ↓reduceDIte] using h3

private theorem block_any {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    (ran : processBlock config checks engine state block = .ok after) :
    processBlock config checks anyEngine state block = .ok after := by
  unfold processBlock at ran ⊢
  by_cases altair : .altair ≤ fork
  · simp only [altair, ↓reduceDIte] at ran ⊢
    unfold processBlockAltair at ran ⊢
    simp only [bind_ok_iff] at ran ⊢
    obtain ⟨s, one, rest⟩ := ran
    exact ⟨s, before_any one, rest⟩
  · simp only [altair, ↓reduceDIte, bind_ok_iff] at ran ⊢
    obtain ⟨s, one, rest⟩ := ran
    exact ⟨s, before_any one, rest⟩

/-- One block gives one state to one parent state, under one setting of the checks. -/
private theorem transition_same {engine engine' : ExecutionEngine preset fork}
    {state left right : BeaconState preset fork}
    {one two : SignedBeaconBlock preset fork} (message : one.message = two.message)
    (lt : stateTransition config checks engine state one true = .ok left)
    (rt : stateTransition config checks engine' state two true = .ok right) : left = right := by
  obtain ⟨leftRun, rfl⟩ := stateTransition_steps lt
  obtain ⟨rightRun, rfl⟩ := stateTransition_steps rt
  have lslots := leftRun.advancedOk
  have rslots := rightRun.advancedOk
  have lprocess := block_any leftRun.block.processedOk
  have rprocess := block_any rightRun.block.processedOk
  rw [message] at lslots
  have advanced := Except.ok.inj (lslots.symm.trans rslots)
  conv at lprocess => lhs; rw [advanced, message]
  exact Except.ok.inj (lprocess.symm.trans rprocess)

/-- A store that starts at a block of another store gives every shared block the same state. -/
private theorem states_same
    -- The hypothesis holds.
    (old : Store.ForwardReachableWith config checks anchorState anchorBlock a)
    -- The hypothesis holds.
    (new : Store.ForwardReachableWith config checks firstState firstBlock b)
    -- The hypothesis holds.
    (slot : firstBlock.slot ≤ firstState.slot)
    -- The hypothesis holds.
    (absentOld : a.blocks[anchorBlock.parentRoot]? = none)
    -- The hypothesis holds.
    (absentNew : b.blocks[firstBlock.parentRoot]? = none) {first : Root}
    -- The hypothesis holds.
    (hashed : SszType.hashTreeRoot firstBlock = .ok first)
    -- The hypothesis holds.
    (stored : a.blockStates[first]? = some firstState)
    -- The hypothesis holds.
    (within : ∀ (root : Root) (block : BeaconBlock preset fork),
      b.blocks[root]? = some block → a.blocks[root]? = some block)
    {root : Root} {x y : BeaconState preset fork}
    -- The hypothesis holds.
    (left : a.blockStates[root]? = some x)
    -- The hypothesis holds.
    (right : b.blockStates[root]? = some y) : x = y := by
  obtain ⟨block, held⟩ := new.reachable.known_of_blockState right
  generalize bound : block.slot.toNat = n
  induction n using Nat.strong_induction_on generalizing root block x y with
  | _ n ih =>
    obtain ⟨y', foundY, atFirst, later⟩ := new.blockStatesFromParents held
    obtain rfl : y' = y := by simpa using foundY.symm.trans right
    by_cases same : block = firstBlock
    · obtain rfl : root = first := by
        have own := own_root new.reachable _ _ held
        rw [same, hashed] at own
        exact (Except.ok.inj own).symm
      obtain rfl := atFirst same
      simpa using left.symm.trans stored
    obtain ⟨parentNew, _, engine, signed, rfl, message, parentRight, ranNew⟩ := later same
    obtain ⟨parent, parentHeld⟩ := new.reachable.known_of_blockState parentRight
    have notOld : block ≠ anchorBlock := by
      rintro rfl
      have := within _ _ parentHeld
      rw [absentOld] at this
      cases this
    obtain ⟨x', foundX, -, laterOld⟩ := old.blockStatesFromParents (within _ _ held)
    obtain rfl : x' = x := by simpa using foundX.symm.trans left
    obtain ⟨parentOld, _, engine', signed', rfl, message', parentLeft, ranOld⟩ := laterOld notOld
    have lower := new.reachable.parentsBelow slot absentNew _ _ _ held parentHeld
    obtain rfl := ih _ (bound ▸ UInt64.lt_iff_toNat_lt.mp lower) parentLeft parentRight parent
      parentHeld rfl
    exact transition_same (message'.trans message.symm) ranOld ranNew

/-- Two stores with one state of a checkpoint block read one state of the checkpoint. -/
private theorem targets_same {checks : SignatureChecks}
    (old : Store.ForwardReachableWith config checks anchorState anchorBlock a)
    (new : Store.ForwardReachableWith config checks firstState firstBlock b)
    {target : Checkpoint} (states : a.blockStates[target.root]? = b.blockStates[target.root]?)
    {x y : BeaconState preset fork} (left : a.checkpointState target = .ok x)
    (right : b.checkpointState target = .ok y) : x = y := by
  obtain ⟨base₁, slot₁, stored₁, boundary₁, cases₁⟩ :=
    old.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp left)
  obtain ⟨base₂, slot₂, stored₂, boundary₂, cases₂⟩ :=
    new.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp right)
  rw [states] at stored₁
  cases Option.some.inj (stored₁.symm.trans stored₂)
  cases Except.ok.inj (boundary₁.symm.trans boundary₂)
  rcases cases₁ with ⟨le₁, rfl⟩ | ⟨lt₁, run₁⟩ <;> rcases cases₂ with ⟨le₂, rfl⟩ | ⟨lt₂, run₂⟩
  · rfl
  · exact absurd le₁ (UInt64.not_le.mpr lt₂)
  · exact absurd le₂ (UInt64.not_le.mpr lt₁)
  · obtain ⟨_, rfl, r₁⟩ := run₁; obtain ⟨_, rfl, r₂⟩ := run₂; exact Except.ok.inj (r₁.symm.trans r₂)

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {a b store : Store preset fork}
  {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {firstState : BeaconState preset fork} {firstBlock : BeaconBlock preset fork}

/-- A walk to a slot goes through the block of each later slot. -/
private theorem walk_trans {node visited : ForkChoiceNode} {slot early : Slot} (le : early ≤ slot)
    (walk : store.getAncestor node slot = .ok visited) :
    store.getAncestor node early = store.getAncestor visited early := by
  induction walk using Store.getAncestor_ok_induction with
  | stop node block found _ => rfl
  | step node ancestor block parent found above parentFound lower walk ih =>
    rw [Store.getAncestor_step found (fun low => above (UInt64.le_trans low le)) parentFound lower]
    exact ih

/-- A walk ends at a held block at or before its slot. -/
private theorem walk_end {node visited : ForkChoiceNode} {slot : Slot}
    (walk : store.getAncestor node slot = .ok visited) :
    ∃ block, store.blocks[visited.root]? = some block ∧ block.slot ≤ slot := by
  induction walk using Store.getAncestor_ok_induction with
  | stop node block found le => exact ⟨block, found, le⟩
  | step node ancestor block parent found above parentFound lower walk ih => exact ih

/-- Every walk to the slot of the anchor or later ends. -/
private theorem walk_ok (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (absent : store.blocks[anchorBlock.parentRoot]? = none) {node : ForkChoiceNode}
    {block : BeaconBlock preset fork} (held : store.blocks[node.root]? = some block)
    {slot : Slot} (from_ : anchorBlock.slot ≤ slot) :
    ∃ visited, store.getAncestor node slot = .ok visited :=
  Store.getAncestor_ok_of_orphans_le (fork := fork)
    (reachable.parentsBelow anchorSlot absent) (slot := slot)
    (fun root block held orphan => by
      by_cases same : block = anchorBlock
      · rw [same]; exact from_
      · obtain ⟨_, known⟩ := parent_held reachable held same
        rw [orphan] at known; cases known) held

/-- A walk in a store is a walk in each store that holds its blocks. -/
private theorem walk_within (within : ∀ (root : Root) (block : BeaconBlock preset fork),
      b.blocks[root]? = some block → a.blocks[root]? = some block)
    {node visited : ForkChoiceNode} {slot : Slot}
    (walk : b.getAncestor node slot = .ok visited) :
    a.getAncestor node slot = .ok visited := by
  induction walk using Store.getAncestor_ok_induction with
  | stop node block found le => exact Store.getAncestor_of_le (within _ _ found) le
  | step node ancestor block parent found above parentFound lower walk ih =>
    exact (Store.getAncestor_step (within _ _ found) above (within _ _ parentFound) lower).trans ih

/-- A checkpoint read of a store is one of each store that holds its blocks. -/
private theorem read_within (within : ∀ (root : Root) (block : BeaconBlock preset fork),
      b.blocks[root]? = some block → a.blocks[root]? = some block)
    {root final : Root} {epoch : Epoch}
    (read : b.getCheckpointBlock root epoch = .ok final) :
    a.getCheckpointBlock root epoch = .ok final := by
  obtain ⟨start, visited, startOk, walk, rfl⟩ :=
    checkpoint_walk (node := ⟨root, .pending⟩) read
  exact walk_checkpoint (node := ⟨root, .pending⟩) startOk (walk_within within walk)

/-- Every block of a store reads the anchor block at the slot of the anchor. -/
private theorem reads_first (new : Store.Reachable config firstState firstBlock b)
    (slot : firstBlock.slot ≤ firstState.slot)
    (absent : b.blocks[firstBlock.parentRoot]? = none) {first : Root}
    (hashed : SszType.hashTreeRoot firstBlock = .ok first) {epoch : Epoch}
    (startOk : computeStartSlotAtEpoch preset epoch = .ok firstBlock.slot) {root : Root}
    {block : BeaconBlock preset fork} (held : b.blocks[root]? = some block) :
    b.getCheckpointBlock root epoch = .ok first := by
  obtain ⟨visited, walk⟩ := walk_ok new slot absent (node := ⟨root, .pending⟩) held
    (UInt64.le_refl _)
  obtain ⟨last, lastHeld, le⟩ := walk_end walk
  have same : last = firstBlock := by
    by_contra different
    obtain ⟨parent, parentHeld⟩ := parent_held new lastHeld different
    have lower := new.parentsBelow slot absent _ _ _ lastHeld parentHeld
    have low := anchor_le new slot absent parentHeld
    exact UInt64.lt_irrefl _ (UInt64.lt_of_le_of_lt low (UInt64.lt_of_lt_of_le lower le))
  have own := own_root new _ _ (same ▸ lastHeld)
  rw [hashed, Except.ok.injEq] at own
  rw [own]
  exact walk_checkpoint (node := ⟨root, .pending⟩) startOk walk

/-- Two stores with one block and state agree on its voting source when neither anchors on it. -/
private theorem source_two {root : Root} {block : BeaconBlock preset fork}
    {state : BeaconState preset fork}
    -- The hypothesis holds.
    (left : Store.Reachable config anchorState anchorBlock a)
    -- The hypothesis holds.
    (right : Store.Reachable config firstState firstBlock b)
    -- The hypothesis holds.
    (leftOff : SszType.hashTreeRoot anchorBlock ≠ .ok root)
    -- The hypothesis holds.
    (rightOff : SszType.hashTreeRoot firstBlock ≠ .ok root)
    -- The hypothesis holds.
    (leftBlock : a.blocks[root]? = some block) (rightBlock : b.blocks[root]? = some block)
    -- The hypothesis holds.
    (leftState : a.blockStates[root]? = some state)
    -- The hypothesis holds.
    (rightState : b.blockStates[root]? = some state)
    -- The hypothesis holds.
    (clock : a.getCurrentStoreEpoch config = b.getCurrentStoreEpoch config) :
    -- The hypothesis holds.
    (a.getVotingSource config root).map (·.epoch) =
      (b.getVotingSource config root).map (·.epoch) := by
  obtain ⟨first, firstOk⟩ := Option.isSome_iff_exists.mp
    (left.unrealizedJustification_isSome (root := root)
      (by simp [Std.TreeMap.contains_eq_isSome_getElem?, leftBlock]))
  obtain ⟨second, secondOk⟩ := Option.isSome_iff_exists.mp
    (right.unrealizedJustification_isSome (root := root)
      (by simp [Std.TreeMap.contains_eq_isSome_getElem?, rightBlock]))
  have same : first.epoch = second.epoch := by
    obtain ⟨-, p, run₁, one⟩ :=
      (entries_of_reachable left _ _ _ firstOk leftState).resolve_left fun h => leftOff h.1
    obtain ⟨-, q, run₂, two⟩ :=
      (entries_of_reachable right _ _ _ secondOk rightState).resolve_left fun h => rightOff h.1
    rw [run₁, Except.ok.injEq] at run₂
    rw [one, two, run₂]
  simp only [Store.getVotingSource, Store.block_ok_iff.mpr leftBlock,
    Store.block_ok_iff.mpr rightBlock, clock, firstOk, secondOk, leftState,
    rightState, bind, Except.bind]
  cases b.getCurrentStoreEpoch config with
  | error fault => rfl
  | ok epoch =>
    dsimp only
    split
    · simp [pure, Except.pure, Except.map, same]
    · rfl

/-- Two stores give a node one score, when each vote counts for the node in both or in neither. -/
private theorem score_two (before : fork < .glamsterdam) {node : ForkChoiceNode}
    {state : BeaconState preset fork}
    -- The hypothesis holds.
    (left : ∀ (index : ValidatorIndex) (message : LatestMessage fork),
      a.latestMessages[index]? = some message →
      ∃ descends, a.isAncestor ⟨message.root, .pending⟩ node = .ok descends)
    -- The hypothesis holds.
    (right : ∀ (index : ValidatorIndex) (message : LatestMessage fork),
      b.latestMessages[index]? = some message →
      ∃ descends, b.isAncestor ⟨message.root, .pending⟩ node = .ok descends)
    -- The hypothesis holds.
    (same : ∀ index, a.voteCountsFor node index = b.voteCountsFor node index) :
    -- The conclusion holds.
    a.scoreFromTally (a.tallyVotes state) node =
      b.scoreFromTally (b.tallyVotes state) node := by
  have one := a.getAttestationScore_eq_of_checked (node := node) (state := state)
    (fun entry _ message held _ => by
      rw [Store.getSupportedNode_of_lt before]
      exact left entry.1 message held)
  have two := b.getAttestationScore_eq_of_checked (node := node) (state := state)
    (fun entry _ message held _ => by
      rw [Store.getSupportedNode_of_lt before]
      exact right entry.1 message held)
  simp only [same] at one
  exact one.trans two.symm

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {a b s t : Store preset fork}
  {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {firstState : BeaconState preset fork} {firstBlock : BeaconBlock preset fork}

/-- A checkpoint that a state justifies or finalizes, by itself or at the end of its epoch. -/
private def Names (_config : Config) (state : BeaconState preset fork) (c : Checkpoint) : Prop :=
  c = state.currentJustifiedCheckpoint ∨ c = state.finalizedCheckpoint ∨
    ∃ pulled, processJustificationAndFinalization state = .ok pulled ∧
      (c = pulled.currentJustifiedCheckpoint ∨ c = pulled.finalizedCheckpoint)

/-- The block of a state reads each later checkpoint that the state names. -/
private theorem names_read (reachable : Store.Reachable config anchorState anchorBlock s)
    -- The hypothesis holds.
    (sound : Invariant anchorState) (slot : anchorBlock.slot ≤ anchorState.slot)
    -- The hypothesis holds.
    (notZero : SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- The hypothesis holds.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The hypothesis holds.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {root : Root} {state : BeaconState preset fork} {c : Checkpoint}
    -- The hypothesis holds.
    (stored : s.blockStates[root]? = some state) (names : Names config state c)
    -- The hypothesis holds.
    (later : getCurrentEpoch anchorState < c.epoch) :
    -- The conclusion holds.
    s.getCheckpointBlock root c.epoch = .ok c.root := by
  refine ((reachable.getCheckpointBlock_of_blockState sound slot positive window stored ?_
    later).resolve_right notZero).1
  rcases names with same | same | ⟨pulled, run, same | same⟩
  · exact .inl (by simp [same])
  · exact .inl (by simp [same])
  · exact .inr ⟨pulled, run, by simp [same]⟩
  · exact .inr ⟨pulled, run, by simp [same]⟩

/-- The justified checkpoint of a store is that of its anchor, or a held state names it. -/
private theorem justified_from (forward : Store.ForwardReachable config anchorState anchorBlock s)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS) :
    (SszType.hashTreeRoot anchorBlock = .ok s.justifiedCheckpoint.root ∧
      s.justifiedCheckpoint.epoch = getCurrentEpoch anchorState) ∨
    ∃ (root : Root) (state : BeaconState preset fork),
      s.blockStates[root]? = some state ∧
      Names config state s.justifiedCheckpoint := by
  obtain ⟨current, currentOk⟩ := forward.exists_getCurrentSlot slots
  rcases forward.justified_origins_epoch positive slots currentOk with
    ⟨root, hashed, same⟩ | ⟨root, state, stored, same⟩ |
      ⟨root, block, state, pulled, known, stored, run, same, -⟩
  · exact .inl (by rw [same]; exact ⟨hashed, rfl⟩)
  · exact .inr ⟨root, state, stored, .inl same⟩
  · exact .inr ⟨root, state, stored, .inr (.inr ⟨pulled, run, .inl same⟩)⟩

/-- The finalized checkpoint of a store is that of its anchor, or a held state names it. -/
private theorem finalized_from (forward : Store.ForwardReachable config anchorState anchorBlock s)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS) :
    (SszType.hashTreeRoot anchorBlock = .ok s.finalizedCheckpoint.root ∧
      s.finalizedCheckpoint.epoch = getCurrentEpoch anchorState) ∨
    ∃ (root : Root) (state : BeaconState preset fork),
      s.blockStates[root]? = some state ∧
      Names config state s.finalizedCheckpoint := by
  obtain ⟨current, currentOk⟩ := forward.exists_getCurrentSlot slots
  rcases finalized_origins forward positive slots currentOk with
    ⟨root, hashed, same⟩ | ⟨root, state, stored, same⟩ |
      ⟨root, block, state, pulled, known, stored, run, same, -⟩
  · exact .inl (by rw [same]; exact ⟨hashed, rfl⟩)
  · exact .inr ⟨root, state, stored, .inr (.inl same)⟩
  · exact .inr ⟨root, state, stored, .inr (.inr ⟨pulled, run, .inr same⟩)⟩

/-- The justified epoch of a store is at most that of a store that holds the block behind it. -/
private theorem justified_carried (from_ : Store.ForwardReachable config anchorState anchorBlock s)
    -- The hypothesis holds.
    (dest : Store.ForwardReachable config firstState firstBlock t) (sound : Invariant firstState)
    -- The hypothesis holds.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    -- The hypothesis holds.
    (clock : s.getCurrentSlot config = t.getCurrentSlot config)
    -- The hypothesis holds.
    (base : getCurrentEpoch anchorState ≤ t.justifiedCheckpoint.epoch)
    -- The hypothesis holds.
    (carry : ∀ (root : Root) (block : BeaconBlock preset fork)
      (state : BeaconState preset fork), s.blocks[root]? = some block →
      s.blockStates[root]? = some state → Names config state s.justifiedCheckpoint →
        t.blocks[root]? = some block ∧ t.blockStates[root]? = some state) :
    -- The conclusion holds.
    s.justifiedCheckpoint.epoch ≤ t.justifiedCheckpoint.epoch := by
  obtain ⟨current, currentOk⟩ := from_.exists_getCurrentSlot slots
  rcases from_.justified_origins_epoch positive slots currentOk with
    ⟨root, _, same⟩ | ⟨root, state, stored, same⟩ |
      ⟨root, block, state, pulled, known, stored, run, same, earlier⟩
  · rw [same]; exact base
  · obtain ⟨block, known⟩ := from_.reachable.known_of_blockState stored
    have held := (carry root block state known stored (.inl same)).2
    rw [same]
    exact dest.reachable.justified_le_of_blockState sound held
  · obtain ⟨blockHeld, stateHeld⟩ :=
      carry root _ state known stored (.inr (.inr ⟨pulled, run, .inl same⟩))
    rw [same]
    exact dest.justified_le_of_pulledUp sound positive slots (clock ▸ currentOk) blockHeld stateHeld
      run earlier

/-- The finalized epoch of a store is at most that of a store that holds the block behind it. -/
private theorem finalized_carried (from_ : Store.ForwardReachable config anchorState anchorBlock s)
    -- The hypothesis holds.
    (dest : Store.ForwardReachable config firstState firstBlock t) (sound : Invariant firstState)
    -- The hypothesis holds.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    -- The hypothesis holds.
    (clock : s.getCurrentSlot config = t.getCurrentSlot config)
    -- The hypothesis holds.
    (base : getCurrentEpoch anchorState ≤ t.finalizedCheckpoint.epoch)
    -- The hypothesis holds.
    (carry : ∀ (root : Root) (block : BeaconBlock preset fork)
      (state : BeaconState preset fork), s.blocks[root]? = some block →
      s.blockStates[root]? = some state → Names config state s.finalizedCheckpoint →
        t.blocks[root]? = some block ∧ t.blockStates[root]? = some state) :
    -- The conclusion holds.
    s.finalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch := by
  obtain ⟨current, currentOk⟩ := from_.exists_getCurrentSlot slots
  rcases finalized_origins from_ positive slots currentOk with
    ⟨root, _, same⟩ | ⟨root, state, stored, same⟩ |
      ⟨root, block, state, pulled, known, stored, run, same, earlier⟩
  · rw [same]; exact base
  · obtain ⟨block, known⟩ := from_.reachable.known_of_blockState stored
    have held := (carry root block state known stored (.inr (.inl same))).2
    rw [same]
    exact (dest.reachable.ordered_finalized sound).2 held
  · obtain ⟨blockHeld, stateHeld⟩ :=
      carry root _ state known stored (.inr (.inr ⟨pulled, run, .inr same⟩))
    rw [same]
    obtain ⟨now, nowOk, adopted⟩ := adoption sound dest positive slots
    cases Except.ok.inj ((clock ▸ currentOk).symm.trans nowOk)
    exact (adopted root _ state pulled blockHeld stateHeld run).2 earlier

/-- Two checkpoints with one epoch are one, when each is the trusted one or named by a state. -/
private theorem one_checkpoint {trusted c d : Checkpoint} (epochs : c.epoch = d.epoch)
    (low : trusted.epoch ≤ c.epoch)
    (atFirst : c.epoch = trusted.epoch → c.root = trusted.root ∧ d.root = trusted.root)
    (above : trusted.epoch < c.epoch → c = d) : c = d := by
  by_cases same : c.epoch = trusted.epoch
  · obtain ⟨one, two⟩ := atFirst same
    cases c; cases d
    simp_all
  · refine above (UInt64.lt_iff_toNat_lt.mpr ?_)
    have := UInt64.le_iff_toNat_le.mp low
    have : c.epoch.toNat ≠ trusted.epoch.toNat := fun h => same (UInt64.toNat_inj.mp h)
    omega

/-- A node started at a trusted checkpoint matches the older node's checkpoints. -/
private theorem checkpoints
    -- The hypothesis holds.
    (old : Store.ForwardReachableWith config checks anchorState anchorBlock a)
    -- The hypothesis holds.
    (new : Store.ForwardReachableWith config checks firstState firstBlock b)
    -- The hypothesis holds.
    (sound : Invariant anchorState) (oldSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The hypothesis holds.
    (newSlot : firstBlock.slot ≤ firstState.slot)
    -- The hypothesis holds.
    (notZero : SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- The hypothesis holds.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    -- The hypothesis holds.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The hypothesis holds.
    (absentOld : a.blocks[anchorBlock.parentRoot]? = none)
    -- The hypothesis holds.
    (absentNew : b.blocks[firstBlock.parentRoot]? = none) {first : Root}
    -- The hypothesis holds.
    (hashed : SszType.hashTreeRoot firstBlock = .ok first)
    -- The hypothesis holds.
    (stored : a.blockStates[first]? = some firstState)
    -- The hypothesis holds.
    (startOk : computeStartSlotAtEpoch preset (getCurrentEpoch firstState) = .ok firstBlock.slot)
    -- The hypothesis holds.
    (older : getCurrentEpoch anchorState < getCurrentEpoch firstState)
    -- The hypothesis holds.
    (final : getCurrentEpoch firstState ≤ a.finalizedCheckpoint.epoch)
    -- The hypothesis holds.
    (finalRead : a.getCheckpointBlock a.finalizedCheckpoint.root (getCurrentEpoch firstState) =
      .ok first)
    -- The hypothesis holds.
    (justRead : a.getCheckpointBlock a.justifiedCheckpoint.root (getCurrentEpoch firstState) =
      .ok first)
    -- The hypothesis holds.
    (within : ∀ (root : Root) (block : BeaconBlock preset fork),
      b.blocks[root]? = some block → a.blocks[root]? = some block)
    -- The hypothesis holds.
    (got : ∀ (root : Root) (block : BeaconBlock preset fork), a.blocks[root]? = some block →
      a.getCheckpointBlock root (getCurrentEpoch firstState) = .ok first →
        b.blocks[root]? = some block)
    -- The hypothesis holds.
    (clock : a.getCurrentSlot config = b.getCurrentSlot config)
    -- The hypothesis holds.
    (single : ∀ (r r' : Root) (x y : BeaconState preset fork) (c d : Checkpoint),
      a.blockStates[r]? = some x → a.blockStates[r']? = some y →
      Names config x c → Names config y d → getCurrentEpoch firstState < c.epoch →
      c.epoch = d.epoch → c = d) :
    -- The conclusion holds.
    a.justifiedCheckpoint = b.justifiedCheckpoint ∧
      a.finalizedCheckpoint = b.finalizedCheckpoint := by
  have soundNew : Invariant firstState := (old.reachable.ordered sound).2 stored
  have orderA := old.reachable.finalized_le_justified sound
  have orderB := new.reachable.finalized_le_justified soundNew
  have lowB := new.reachable.anchor_le_finalized
  -- A state of the new node is the state of the old node.
  have back : ∀ (root : Root) (block : BeaconBlock preset fork)
      (state : BeaconState preset fork), b.blocks[root]? = some block →
      b.blockStates[root]? = some state →
        a.blocks[root]? = some block ∧ a.blockStates[root]? = some state := by
    intro root block state held right
    have known := within _ _ held
    obtain ⟨x, left, -⟩ := old.reachable.blockStatesFromParents known
    obtain rfl := states_same old new newSlot absentOld absentNew hashed stored within left right
    exact ⟨known, left⟩
  -- A state of the old node behind a checkpoint on the trusted chain is at the new node.
  have carry : ∀ (c : Checkpoint), getCurrentEpoch firstState ≤ c.epoch →
      a.getCheckpointBlock c.root (getCurrentEpoch firstState) = .ok first →
      ∀ (root : Root) (block : BeaconBlock preset fork)
      (state : BeaconState preset fork), a.blocks[root]? = some block →
        a.blockStates[root]? = some state → Names config state c →
          b.blocks[root]? = some block ∧ b.blockStates[root]? = some state := by
    intro c le read root block state held left names
    have through := names_read old.reachable sound oldSlot notZero positive window left names
      (UInt64.lt_of_lt_of_le older le)
    have arrived := got root block held (by
      rw [Store.getCheckpointBlock_trans through le]; exact read)
    obtain ⟨y, right, -⟩ := new.reachable.blockStatesFromParents arrived
    obtain rfl := states_same old new newSlot absentOld absentNew hashed stored within left right
    exact ⟨arrived, right⟩
  have lowA := UInt64.le_trans final orderA
  have olderLe := UInt64.le_of_lt older
  have justEpochs := UInt64.le_antisymm
    (justified_carried old.forwardReachable new.forwardReachable soundNew positive slots clock
      (UInt64.le_trans olderLe (UInt64.le_trans lowB orderB)) (carry _ lowA justRead))
    (justified_carried new.forwardReachable old.forwardReachable sound positive slots clock.symm
      lowA (fun root block state held right _ => back root block state held right))
  have finalEpochs := UInt64.le_antisymm
    (finalized_carried old.forwardReachable new.forwardReachable soundNew positive slots clock
      (UInt64.le_trans olderLe lowB) (carry _ final finalRead))
    (finalized_carried new.forwardReachable old.forwardReachable sound positive slots clock.symm
      final (fun root block state held right _ => back root block state held right))
  -- The checkpoint of the old node is named by one of its states.
  have ofOld : ∀ c : Checkpoint, getCurrentEpoch firstState ≤ c.epoch →
      ((SszType.hashTreeRoot anchorBlock = .ok c.root ∧ c.epoch = getCurrentEpoch anchorState) ∨
        ∃ (root : Root) (state : BeaconState preset fork),
      a.blockStates[root]? = some state ∧ Names config state c) →
      ∃ (root : Root) (state : BeaconState preset fork),
      a.blockStates[root]? = some state ∧ Names config state c := by
    rintro c le (⟨-, same⟩ | found)
    · exact absurd (same ▸ UInt64.lt_of_lt_of_le older le) (UInt64.lt_irrefl _)
    · exact found
  have join : ∀ c d : Checkpoint, c.epoch = d.epoch → getCurrentEpoch firstState ≤ c.epoch →
      a.getCheckpointBlock c.root (getCurrentEpoch firstState) = .ok first →
      (∃ (root : Root) (state : BeaconState preset fork),
      a.blockStates[root]? = some state ∧ Names config state c) →
      ((SszType.hashTreeRoot firstBlock = .ok d.root ∧ d.epoch = getCurrentEpoch firstState) ∨
        ∃ (root : Root) (state : BeaconState preset fork),
      b.blockStates[root]? = some state ∧ Names config state d) →
      c = d := by
    rintro c d epochs low read ⟨root, state, left, names⟩ other
    refine one_checkpoint (trusted := ⟨getCurrentEpoch firstState, first⟩) epochs low ?_ ?_
    · intro same
      dsimp only at same ⊢
      have through := names_read old.reachable sound oldSlot notZero positive window left names
        (UInt64.lt_of_lt_of_le older low)
      have own := Store.getCheckpointBlock_trans through (UInt64.le_refl _)
      rw [through, same, read, Except.ok.injEq] at own
      refine ⟨own, ?_⟩
      rcases other with ⟨anchored, -⟩ | ⟨root', state', right, names'⟩
      · exact Except.ok.inj (anchored.symm.trans hashed)
      · obtain ⟨block, held⟩ := new.reachable.known_of_blockState right
        have moved := (back _ _ _ held right).2
        have reads := names_read old.reachable sound oldSlot notZero positive window moved names'
          (UInt64.lt_of_lt_of_le older (epochs ▸ low))
        have trusted := read_within within
          (reads_first new.reachable newSlot absentNew hashed startOk held)
        rw [← epochs, same, trusted, Except.ok.injEq] at reads
        exact reads.symm
    · intro above
      rcases other with ⟨-, same⟩ | ⟨root', state', right, names'⟩
      · rw [epochs, same] at above
        exact absurd above (UInt64.lt_irrefl _)
      · obtain ⟨block, held⟩ := new.reachable.known_of_blockState right
        exact single _ _ _ _ _ _ left (back _ _ _ held right).2 names names' above epochs
  exact ⟨join _ _ justEpochs lowA justRead
      (ofOld _ lowA (justified_from old.forwardReachable positive slots))
      (justified_from new.forwardReachable positive slots),
    join _ _ finalEpochs final finalRead
      (ofOld _ final (finalized_from old.forwardReachable positive slots))
      (finalized_from new.forwardReachable positive slots)⟩

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {a b : Store preset fork}
  {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {firstState : BeaconState preset fork} {firstBlock : BeaconBlock preset fork}

/-- Two stores share the tree above a set of roots, but for the viability of its top. -/
private structure Split (config : Config) (fork : Fork) (tree : Root → Prop)
    (top : Root) (a b : Store preset fork) :
    Prop where
  held : ∀ root, tree root → ∃ block, a.blocks[root]? = some block ∧ b.blocks[root]? = some block
  child : ∀ root, tree root → ∀ (next : Root) (block : BeaconBlock preset fork),
    block.parentRoot = root →
    (a.blocks[next]? = some block ↔ b.blocks[next]? = some block)
  up : ∀ root, tree root → ∀ (next : Root) (block : BeaconBlock preset fork),
    block.parentRoot = root →
    a.blocks[next]? = some block → tree next
  low : ∀ root, tree root → ∀ (next : Root) (block : BeaconBlock preset fork),
    block.parentRoot = root → a.blocks[next]? = some block → next ≠ top
  viable : ∀ root, tree root → root ≠ top → a.isViableLeaf config ⟨root, .pending⟩ =
    b.isViableLeaf config ⟨root, .pending⟩

private theorem children_two {tree : Root → Prop} {top : Root}
    (shared : Split config fork tree top a b)
    (before : fork < .glamsterdam) {node : ForkChoiceNode} (inside : tree node.root) :
    a.getNodeChildren node = b.getNodeChildren node := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  simp only [Store.getNodeChildren, later, false_and, ↓reduceIte]
  have lists := filter_toList (x := a.blocks) (y := b.blocks)
    (test := fun block => decide (block.parentRoot = node.root))
    (fun root block ok => shared.child _ inside root block (of_decide_eq_true ok))
  exact congrArg (fun l => (pure (l.map fun p => (⟨p.1, .pending⟩ : ForkChoiceNode)) :
    Except ForkChoiceError (List ForkChoiceNode))) lists

private theorem children_kept {tree : Root → Prop} {top : Root}
    (shared : Split config fork tree top a b)
    (before : fork < .glamsterdam) {node : ForkChoiceNode} (inside : tree node.root)
    {children : List ForkChoiceNode} (read : a.getNodeChildren node = .ok children) :
    ∀ child ∈ children, tree child.root ∧ child = ⟨child.root, .pending⟩ := by
  intro child mem
  obtain ⟨status, block, found, parent⟩ := (Store.mem_getNodeChildren before read).mp mem
  refine ⟨shared.up _ inside _ _ parent found, ?_⟩
  cases child
  simp only at status
  rw [status]

private theorem rank_two {tree : Root → Prop} {top : Root} (shared : Split config fork tree top a b)
    {node : ForkChoiceNode} (inside : tree node.root) : a.nodeRank node = b.nodeRank node := by
  obtain ⟨block, left, right⟩ := shared.held _ inside
  simp only [Store.nodeRank, left, right]

/-- The filtered tree of a shared node is the same in both stores. -/
private theorem filter_two {tree : Root → Prop} {top : Root}
    (shared : Split config fork tree top a b)
    (before : fork < .glamsterdam) (root : Root) (inside : tree root)
    (off : root ≠ top ∨ ∃ (next : Root) (block : BeaconBlock preset fork),
      a.blocks[next]? = some block ∧ block.parentRoot = root) :
    a.filterNodeTree config ⟨root, .pending⟩ =
      b.filterNodeTree config ⟨root, .pending⟩ := by
  generalize bound : a.nodeRank ⟨root, .pending⟩ = n
  induction n using Nat.strong_induction_on generalizing root with
  | _ n ih =>
    rw [Store.filterNodeTree, Store.filterNodeTree, ← children_two shared before inside]
    cases read : a.getNodeChildren ⟨root, .pending⟩ with
    | error fault => rfl
    | ok children =>
      have inner := children_kept shared before inside read
      simp only [bind, Except.bind]
      by_cases empty : children.isEmpty
      · rcases off with off | ⟨next, block, held, parent⟩
        · simp only [empty, ↓reduceIte, shared.viable root inside off]
        · have mem := (Store.mem_getNodeChildren (child := ⟨next, .pending⟩) before read).mpr
            ⟨rfl, block, held, parent⟩
          rw [List.isEmpty_iff.mp empty] at mem
          cases mem
      · simp only [empty, Bool.false_eq_true, ↓reduceIte]
        rw [flatMapM_congr (g := fun child =>
          if _lower : b.nodeRank child < b.nodeRank ⟨root, .pending⟩ then
            b.filterNodeTree config child
          else throw (.parentSlotNotLower child.root))]
        intro child mem
        obtain ⟨kept, form⟩ := inner child mem
        obtain ⟨-, block, held, parent⟩ := (Store.mem_getNodeChildren before read).mp mem
        have offChild := shared.low _ inside _ _ parent held
        rw [rank_two shared kept, rank_two shared (node := ⟨root, .pending⟩) inside]
        by_cases lower : b.nodeRank child < b.nodeRank ⟨root, .pending⟩
        · simp only [lower, ↓reduceDIte]
          rw [form]
          refine ih _ ?_ _ kept (.inl offChild) rfl
          rw [← bound, ← form, rank_two shared kept,
            rank_two shared (node := ⟨root, .pending⟩) inside]
          exact lower
        · simp only [lower, ↓reduceDIte]

/-- The walk to the head is the same in both stores. -/
private theorem walk_two {tree : Root → Prop} {top : Root} (shared : Split config fork tree top a b)
    (before : fork < .glamsterdam) {one two : Except ForkChoiceError VoteTally}
    (weigh : ∀ root, tree root → a.getWeight config one ⟨root, .pending⟩ =
      b.getWeight config two ⟨root, .pending⟩)
    (nodes : List ForkChoiceNode) (root : Root) (inside : tree root) :
    a.getHeadFrom config one nodes ⟨root, .pending⟩ =
      b.getHeadFrom config two nodes ⟨root, .pending⟩ := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  generalize bound : a.nodeRank ⟨root, .pending⟩ = n
  induction n using Nat.strong_induction_on generalizing root with
  | _ n ih =>
    have heaviest : a.heaviestChild config one nodes ⟨root, .pending⟩ =
        b.heaviestChild config two nodes ⟨root, .pending⟩ := by
      rw [Store.heaviestChild, Store.heaviestChild, ← children_two shared before inside]
      cases read : a.getNodeChildren ⟨root, .pending⟩ with
      | error fault => rfl
      | ok children =>
        have inner := children_kept shared before inside read
        simp only [bind, Except.bind]
        rw [mapM_congr (g := b.weighNode config two)]
        intro child mem
        obtain ⟨kept, form⟩ := inner child (List.mem_of_mem_filter mem)
        rw [form]
        simp only [Store.weighNode, Store.tiebreaker, later, ↓reduceDIte, weigh _ kept]
    rw [Store.getHeadFrom, Store.getHeadFrom, ← heaviest]
    cases chosen : a.heaviestChild config one nodes ⟨root, .pending⟩ with
    | error fault => rfl
    | ok result =>
      cases result with
      | none => rfl
      | some child =>
        obtain ⟨children, weighted, read, weighed, choice⟩ := Store.heaviestChild_eq chosen
        obtain ⟨_, _, mem, -⟩ := chooseHeaviest_some choice
        obtain ⟨source, member, pair⟩ := mapM_ok_mem weighed _ mem
        obtain ⟨rfl, -⟩ := Store.weighNode_ok_iff.mp pair
        obtain ⟨kept, form⟩ := children_kept shared before inside read _
          (List.mem_of_mem_filter member)
        simp only [bind, Except.bind]
        rw [rank_two shared kept, rank_two shared (node := ⟨root, .pending⟩) inside]
        split
        · rename_i lower
          simp only at form kept lower
          rw [form]
          refine ih _ ?_ _ kept rfl
          rw [← bound, ← form, rank_two shared kept,
            rank_two shared (node := ⟨root, .pending⟩) inside]
          exact lower
        · rfl

/-- Two stores with one score, one boost and one answer on the boosted block give one weight. -/
private theorem weight_two (before : fork < .glamsterdam) {one two : VoteTally}
    {node : ForkChoiceNode}
    -- The hypothesis holds.
    (scores : a.scoreFromTally one node = b.scoreFromTally two node)
    -- The hypothesis holds.
    (boost : a.proposerBoostRoot = b.proposerBoostRoot)
    -- The hypothesis holds.
    (boosted : a.proposerBoostRoot ≠ Vector.replicate 32 0 →
      a.isAncestor ⟨a.proposerBoostRoot, .pending⟩ node =
        b.isAncestor ⟨a.proposerBoostRoot, .pending⟩ node)
    -- The hypothesis holds.
    (score : a.getProposerScore config = b.getProposerScore config) :
    -- The conclusion holds.
    a.getWeight config (.ok one) node = b.getWeight config (.ok two) node := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  by_cases none : a.proposerBoostRoot = Vector.replicate 32 0
  · simp [Store.getWeight, bind, Except.bind, pure, Except.pure, later, scores, ← boost, none]
  · simp [Store.getWeight, bind, Except.bind, pure, Except.pure, later, scores, ← boost, none,
      boosted none, score]

/-- A node with no child is its own head. -/
private theorem head_alone (before : fork < .glamsterdam) {root : Root} {head : ForkChoiceNode}
    {tally : Except ForkChoiceError VoteTally} {nodes : List ForkChoiceNode}
    (alone : ∀ (next : Root) (block : BeaconBlock preset fork),
      a.blocks[next]? = some block → block.parentRoot ≠ root)
    (tree : a.filterNodeTree config ⟨root, .pending⟩ = .ok nodes)
    (walk : a.getHeadFrom config tally nodes ⟨root, .pending⟩ = .ok head) :
    head = ⟨root, .pending⟩ := by
  rw [Store.filterNodeTree, bind_ok_iff] at tree
  obtain ⟨children, read, tree⟩ := tree
  have empty : children = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun child mem => ?_
    obtain ⟨-, block, held, parent⟩ := (Store.mem_getNodeChildren before read).mp mem
    exact alone _ _ held parent
  simp only [empty, List.isEmpty_nil, ↓reduceIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at tree
  obtain ⟨viable, -, rfl⟩ := tree
  rcases Store.getHeadFrom_mem walk with same | mem
  · exact same
  · cases viable <;> simp_all

/-- Two stores with the same blocks since the anchor of the second choose one head. -/
private theorem heads_two (before : fork < .glamsterdam)
    -- The hypothesis holds.
    (old : Store.ForwardReachableWith config checks anchorState anchorBlock a)
    -- The hypothesis holds.
    (new : Store.ForwardReachableWith config checks firstState firstBlock b)
    -- The hypothesis holds.
    (oldSlot : anchorBlock.slot ≤ anchorState.slot) (newSlot : firstBlock.slot ≤ firstState.slot)
    -- The hypothesis holds.
    (absentOld : a.blocks[anchorBlock.parentRoot]? = none)
    -- The hypothesis holds.
    (absentNew : b.blocks[firstBlock.parentRoot]? = none) {first : Root}
    -- The hypothesis holds.
    (hashed : SszType.hashTreeRoot firstBlock = .ok first)
    -- The hypothesis holds.
    (known : a.blocks[first]? = some firstBlock)
    -- The hypothesis holds.
    (stored : a.blockStates[first]? = some firstState)
    {epoch : Epoch}
    -- The new anchor sits at the start of the epoch.
    (startOk : computeStartSlotAtEpoch preset epoch = .ok firstBlock.slot)
    -- The hypothesis holds.
    (final : epoch ≤ a.finalizedCheckpoint.epoch)
    -- The hypothesis holds.
    (finalRead : a.getCheckpointBlock a.finalizedCheckpoint.root epoch = .ok first)
    -- The hypothesis holds.
    (within : ∀ (root : Root) (block : BeaconBlock preset fork),
      b.blocks[root]? = some block → a.blocks[root]? = some block)
    -- The hypothesis holds.
    (got : ∀ (root : Root) (block : BeaconBlock preset fork), a.blocks[root]? = some block →
      a.getCheckpointBlock root epoch = .ok first → b.blocks[root]? = some block)
    -- The hypothesis holds.
    (clock : a.getCurrentSlot config = b.getCurrentSlot config)
    -- The hypothesis holds.
    (justified : a.justifiedCheckpoint = b.justifiedCheckpoint)
    -- The hypothesis holds.
    (finalized : a.finalizedCheckpoint = b.finalizedCheckpoint)
    -- The hypothesis holds.
    (boost : a.proposerBoostRoot = b.proposerBoostRoot)
    -- The hypothesis holds.
    (chain : a.getCheckpointBlock a.justifiedCheckpoint.root a.finalizedCheckpoint.epoch =
      .ok a.finalizedCheckpoint.root)
    -- The hypothesis holds.
    (room : ∀ block start, a.blocks[a.justifiedCheckpoint.root]? = some block →
      computeStartSlotAtEpoch preset a.finalizedCheckpoint.epoch = .ok start → start ≤ block.slot)
    -- The hypothesis holds.
    (slashed : ∀ i : ValidatorIndex,
      a.equivocatingIndices.contains i = b.equivocatingIndices.contains i)
    -- The hypothesis holds.
    (votes : ∀ i : ValidatorIndex, a.equivocatingIndices.contains i = false →
      a.latestMessages[i]? = b.latestMessages[i]? ∨ b.latestMessages[i]? = none ∧
        ∀ message, a.latestMessages[i]? = some message →
          a.getCheckpointBlock message.root epoch ≠ .ok first)
    -- The hypothesis holds.
    (heldA : ∀ (i : ValidatorIndex) (message : LatestMessage fork),
      a.latestMessages[i]? = some message →
      ∃ block, a.blocks[message.root]? = some block)
    -- The hypothesis holds.
    (heldB : ∀ (i : ValidatorIndex) (message : LatestMessage fork),
      b.latestMessages[i]? = some message →
      ∃ block, b.blocks[message.root]? = some block)
    {headA headB : ForkChoiceNode}
    -- The old store selects its head.
    (chosenA : a.getHead config = .ok headA)
    -- The hypothesis holds.
    (chosenB : b.getHead config = .ok headB) : headA = headB := by
  have later : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  have epochs : a.getCurrentStoreEpoch config = b.getCurrentStoreEpoch config := by
    simp only [Store.getCurrentStoreEpoch, clock]
  have firstLe : anchorBlock.slot ≤ firstBlock.slot :=
    anchor_le old.reachable oldSlot absentOld known
  obtain ⟨start, base, finalOk, walk, -⟩ :=
    checkpoint_walk (node := ⟨a.justifiedCheckpoint.root, .pending⟩) chain
  have aboveFirst : firstBlock.slot ≤ start := by
    have one := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    have two := (computeStartSlotAtEpoch_ok_iff.mp finalOk).2
    rw [UInt64.le_iff_toNat_le, one, two]
    exact Nat.mul_le_mul_right _ (UInt64.le_iff_toNat_le.mp final)
  -- A block that reads the finalized checkpoint is since the trusted one.
  have arrive : ∀ {root : Root} {block : BeaconBlock preset fork},
      a.blocks[root]? = some block → a.getCheckpointBlock root a.finalizedCheckpoint.epoch =
        .ok a.finalizedCheckpoint.root → b.blocks[root]? = some block := by
    intro root block held read
    exact got root block held (by
      rw [Store.getCheckpointBlock_trans read final]; exact finalRead)
  have readBack : ∀ {root : Root} {block : BeaconBlock preset fork},
      b.blocks[root]? = some block → a.getCheckpointBlock root a.finalizedCheckpoint.epoch =
        .ok a.finalizedCheckpoint.root →
      b.getCheckpointBlock root a.finalizedCheckpoint.epoch =
        .ok a.finalizedCheckpoint.root := by
    intro root block held read
    obtain ⟨visited, walked⟩ := walk_ok new.reachable newSlot absentNew
      (node := ⟨root, .pending⟩) held aboveFirst
    have mine := walk_checkpoint (node := ⟨root, .pending⟩) finalOk walked
    rw [read_within within mine, Except.ok.injEq] at read
    rw [mine, read]
  have rootOff : ∀ {next : Root} {block parent : BeaconBlock preset fork},
      b.blocks[next]? = some block → b.blocks[block.parentRoot]? = some parent →
        next ≠ first := by
    rintro next block parent held parentHeld rfl
    obtain rfl := Option.some.inj ((within _ _ held).symm.trans known)
    exact absurd (absentNew.symm.trans parentHeld) (by simp)
  have shared : Split config fork (Tree fork a b start) first a b := by
    have upA : ∀ root, Tree fork a b start root →
        ∀ (next : Root) (block : BeaconBlock preset fork),
        block.parentRoot = root → a.blocks[next]? = some block →
        b.blocks[next]? = some block ∧ Tree fork a b start next := by
      rintro root ⟨parent, heldLeft, -, above, readLeft, -⟩ next block rfl held
      obtain ⟨past, read⟩ :=
        read_child old.reachable oldSlot absentOld finalOk held heldLeft above readLeft
      have moved := arrive held read
      exact ⟨moved, block, held, moved, UInt64.le_of_lt past, read, readBack moved read⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro root ⟨block, one, two, -⟩
      exact ⟨block, one, two⟩
    · exact fun root inside next block parent =>
        ⟨fun held => (upA root inside next block parent held).1, within next block⟩
    · exact fun root inside next block parent held => (upA root inside next block parent held).2
    · rintro root ⟨parent, -, parentHeld, above, readLeft, readRight⟩ next block rfl held
      exact rootOff (upA _ ⟨parent, within _ _ parentHeld, parentHeld, above, readLeft, readRight⟩
        next block rfl held).1 parentHeld
    · rintro root ⟨block, one, two, -, readLeft, readRight⟩ off
      obtain ⟨x, stateLeft, -⟩ := old.reachable.blockStatesFromParents one
      obtain ⟨y, stateRight, -⟩ := new.reachable.blockStatesFromParents two
      obtain rfl := states_same old new newSlot absentOld absentNew hashed stored within
        stateLeft stateRight
      have offFirst : SszType.hashTreeRoot firstBlock ≠ .ok root := fun same =>
        off (Except.ok.inj (same.symm.trans hashed))
      refine viable_same (source_two old.reachable new.reachable ?_ offFirst one two stateLeft
        stateRight epochs) epochs justified finalized (readLeft.trans readRight.symm)
      intro same
      have notFirst : block ≠ firstBlock := by
        intro eq
        have own := own_root new.reachable _ _ (eq ▸ two)
        exact offFirst own
      obtain ⟨parent, parentHeld⟩ := parent_held new.reachable two notFirst
      obtain ⟨anchorRoot, anchored, anchorFound⟩ := old.reachable.anchor_known
      obtain rfl := Except.ok.inj (anchored.symm.trans same)
      obtain eq := Option.some.inj (one.symm.trans anchorFound)
      rw [eq] at parentHeld
      exact absurd (absentOld.symm.trans (within _ _ parentHeld)) (by simp)
  obtain ⟨justifiedBlock, justifiedHeld⟩ := walk_held walk
  have inside : Tree fork a b start a.justifiedCheckpoint.root := by
    have moved := arrive justifiedHeld chain
    exact ⟨justifiedBlock, justifiedHeld, moved, room _ _ justifiedHeld finalOk, chain,
      readBack moved chain⟩
  have copyA := chosenA
  have copyB := chosenB
  simp only [Store.getHead, Store.getFilteredNodeTree, later, false_and, ↓reduceIte,
    bind_ok_iff] at copyA copyB
  obtain ⟨nodes, treeA, walkA⟩ := copyA
  obtain ⟨nodes', treeB, walkB⟩ := copyB
  rw [← justified] at treeB walkB
  -- A justified block with no child is the head of both nodes.
  by_cases child : ∃ (next : Root) (block : BeaconBlock preset fork),
      a.blocks[next]? = some block ∧
      block.parentRoot = a.justifiedCheckpoint.root
  swap
  · push Not at child
    rw [head_alone before child treeA walkA,
      head_alone before (fun next block held => child next block (within _ _ held)) treeB walkB]
  have trees := filter_two shared before _ inside (.inr child)
  obtain rfl := Except.ok.inj (treeA.symm.trans (trees.trans treeB))
  by_cases lone : ∀ x ∈ nodes, x = ⟨a.justifiedCheckpoint.root, .pending⟩
  · have endA : headA = ⟨a.justifiedCheckpoint.root, .pending⟩ :=
      (Store.getHeadFrom_mem walkA).elim id (lone _)
    have endB : headB = ⟨a.justifiedCheckpoint.root, .pending⟩ :=
      (Store.getHeadFrom_mem walkB).elim id (lone _)
    rw [endA, endB]
  push Not at lone
  obtain ⟨other, member, differs⟩ := lone
  obtain ⟨baseA, baseAOk⟩ := Store.checkpointState_justified_of_getHead treeA chosenA member
    differs (fun gloas => absurd gloas later)
  obtain ⟨baseB, baseBOk⟩ := Store.checkpointState_justified_of_getHead
    (store := b) (by rw [Store.getFilteredNodeTree, ← justified]; exact treeB) chosenB member
    (by rw [← justified]; exact differs) (fun gloas => absurd gloas later)
  rw [← justified] at baseBOk
  have baseStates : a.blockStates[a.justifiedCheckpoint.root]? =
      b.blockStates[a.justifiedCheckpoint.root]? := by
    have moved := arrive justifiedHeld chain
    obtain ⟨x, stateLeft, -⟩ := old.reachable.blockStatesFromParents justifiedHeld
    obtain ⟨y, stateRight, -⟩ := new.reachable.blockStatesFromParents moved
    rw [stateLeft, stateRight, states_same old new newSlot absentOld absentNew hashed stored within
      stateLeft stateRight]
  obtain rfl := targets_same old new baseStates baseAOk baseBOk
  have tallyA : a.justifiedTally = .ok (a.tallyVotes baseA) := by
    simp only [Store.justifiedTally, baseAOk, bind, Except.bind, pure, Except.pure]
  have tallyB : b.justifiedTally = .ok (b.tallyVotes baseA) := by
    simp only [Store.justifiedTally, ← justified, baseBOk, bind, Except.bind, pure, Except.pure]
  rw [tallyA] at walkA
  rw [tallyB] at walkB
  refine Except.ok.inj (walkA.symm.trans (Eq.trans ?_ walkB))
  refine walk_two shared before ?_ nodes _ inside
  rintro root ⟨block, one, two, above, readLeft, -⟩
  have slotLe : firstBlock.slot ≤ block.slot := UInt64.le_trans aboveFirst above
  have trusted : a.getCheckpointBlock root epoch = .ok first := by
    rw [Store.getCheckpointBlock_trans readLeft final]; exact finalRead
  -- A block of the new node answers alike in both stores.
  have answer : ∀ {voted : Root} {x : BeaconBlock preset fork}, b.blocks[voted]? = some x →
      ∃ descends, a.isAncestor ⟨voted, .pending⟩ ⟨root, .pending⟩ = .ok descends ∧
        b.isAncestor ⟨voted, .pending⟩ ⟨root, .pending⟩ = .ok descends := by
    intro voted x held
    obtain ⟨visited, walked⟩ := walk_ok new.reachable newSlot absentNew
      (node := ⟨voted, .pending⟩) held slotLe
    refine ⟨visited == ⟨root, .pending⟩, ?_, ?_⟩
    · simp only [Store.isAncestor, Store.block_ok_iff.mpr one, walk_within within walked, later,
        ↓reduceIte, bind, Except.bind, pure, Except.pure]
    · simp only [Store.isAncestor, Store.block_ok_iff.mpr two, walked, later,
        ↓reduceIte, bind, Except.bind, pure, Except.pure]
  have answerOld : ∀ {voted : Root} {x : BeaconBlock preset fork}, a.blocks[voted]? = some x →
      ∃ descends, a.isAncestor ⟨voted, .pending⟩ ⟨root, .pending⟩ = .ok descends ∧
        (descends = true → a.getCheckpointBlock voted epoch = .ok first) := by
    intro voted x held
    obtain ⟨visited, walked⟩ := walk_ok old.reachable oldSlot absentOld
      (node := ⟨voted, .pending⟩) held (UInt64.le_trans firstLe slotLe)
    refine ⟨visited == ⟨root, .pending⟩, ?_, fun same => ?_⟩
    · simp only [Store.isAncestor, Store.block_ok_iff.mpr one, walked, later,
        ↓reduceIte, bind, Except.bind, pure, Except.pure]
    · obtain rfl := beq_iff_eq.mp same
      obtain ⟨start', last, startOk', walk', rfl⟩ :=
        checkpoint_walk (node := ⟨root, .pending⟩) trusted
      obtain rfl := Except.ok.inj (startOk.symm.trans startOk')
      exact walk_checkpoint (node := ⟨voted, .pending⟩) startOk
        ((walk_trans slotLe walked).trans walk')
  refine weight_two before (score_two before ?_ ?_ ?_) boost ?_ ?_
  · intro index message held
    obtain ⟨x, found⟩ := heldA _ _ held
    obtain ⟨descends, ok, -⟩ := answerOld found
    exact ⟨descends, ok⟩
  · intro index message held
    obtain ⟨x, found⟩ := heldB _ _ held
    obtain ⟨descends, -, ok⟩ := answer found
    exact ⟨descends, ok⟩
  · intro index
    simp only [Store.voteCountsFor, ← slashed]
    cases counted : a.equivocatingIndices.contains index with
    | true => cases a.latestMessages[index]? <;> cases b.latestMessages[index]? <;> simp
    | false =>
      rcases votes index counted with same | ⟨none, stale⟩
      · rw [← same]
        cases held : a.latestMessages[index]? with
        | none => rfl
        | some message =>
          obtain ⟨x, found⟩ := heldB _ _ (same.symm.trans held)
          obtain ⟨descends, left, right⟩ := answer found
          simp only [Store.getSupportedNode_of_lt before, bind, Except.bind, left, right]
      · rw [none]
        cases held : a.latestMessages[index]? with
        | none => rfl
        | some message =>
          obtain ⟨x, found⟩ := heldA _ _ held
          obtain ⟨descends, left, reads⟩ := answerOld found
          cases descends with
          | false => simp [Store.getSupportedNode_of_lt before, bind, Except.bind, left]
          | true => exact absurd (reads rfl) (stale message held)
  · intro boosted
    obtain ⟨y, -, heldBoost, -⟩ := (boost_held new.reachable).resolve_left (boost ▸ boosted)
    obtain ⟨descends, left, right⟩ := answer heldBoost
    rw [boost, left, right]
  · simp only [Store.getProposerScore, ← justified, baseAOk, baseBOk]

end

section

open EthLib EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz

variable {preset : Preset} {config : Config} {fork : Fork} {a b store : Store preset fork}
  {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {firstState : BeaconState preset fork} {firstBlock : BeaconBlock preset fork}

/-- A store holds the block of each vote that it keeps. -/
private theorem vote_held (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (i : ValidatorIndex) (message : LatestMessage fork)
    (found : store.latestMessages[i]? = some message) :
    ∃ block, store.blocks[message.root]? = some block := by
  obtain ⟨attestation, rfl, origin⟩ := forward.votesHaveOrigins found
  obtain ⟨block, held, -⟩ := origin.voted
  exact ⟨block, held⟩

/-- Two nodes with one head, one head block and one head state give one vote to sign. -/
private theorem answer_same {head : ForkChoiceNode} {block : BeaconBlock preset fork}
    {state : BeaconState preset fork}
    -- The hypothesis holds.
    (headA : a.getHead config = .ok head) (headB : b.getHead config = .ok head)
    -- The hypothesis holds.
    (blockA : a.blocks[head.root]? = some block) (blockB : b.blocks[head.root]? = some block)
    -- The hypothesis holds.
    (stateA : a.blockStates[head.root]? = some state)
    -- The hypothesis holds.
    (stateB : b.blockStates[head.root]? = some state)
    -- The hypothesis holds.
    (clock : a.getCurrentSlot config = b.getCurrentSlot config)
    {here there : OptimisticStore preset fork} {slot : Slot} {index : CommitteeIndex}
    {one two : AttestationData}
    -- The hypothesis holds.
    (left : BeaconApi.produceAttestationData config a here slot index = .ok one)
    -- The hypothesis holds.
    (right : BeaconApi.produceAttestationData config b there slot index = .ok two) :
    -- The conclusion holds.
    one = two := by
  unfold BeaconApi.produceAttestationData at left right
  simp only [headA, headB, blockA, blockB, stateA, stateB, clock, Except.mapError, bind,
    Except.bind] at left right
  cases first : BeaconApi.checkNodeVerified config here head with
  | error fault => simp [first] at left
  | ok _ =>
    cases second : BeaconApi.checkNodeVerified config there head with
    | error fault => simp [second] at right
    | ok _ =>
      simp only [first] at left
      simp only [second] at right
      exact Except.ok.inj (left.symm.trans right)

/-- A node started from a recent finalized checkpoint matches an older node.

Once it holds the blocks and votes on that chain, checkpoints, head, and vote data agree. -/
theorem checkpointSync_same_head_and_finality (before : fork < .glamsterdam)
    -- The old node is reached from its anchor state and block.
    (old : Store.ForwardReachableWith config checks anchorState anchorBlock a)
    -- The new node is reached from the checkpoint-sync state and block.
    (new : Store.ForwardReachableWith config checks firstState firstBlock b)
    -- The old anchor state satisfies the consensus invariant.
    (sound : Invariant anchorState)
    -- The old anchor state has a nonzero hash tree root.
    (notZero : SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- Each anchor block sits at the slot of its anchor state.
    (oldSlot : anchorBlock.slot = anchorState.slot) (newSlot : firstBlock.slot = firstState.slot)
    -- The old node does not hold the parent of its anchor block.
    (absentOld : a.blocks[anchorBlock.parentRoot]? = none)
    -- The new node does not hold the parent of its anchor block.
    (absentNew : b.blocks[firstBlock.parentRoot]? = none)
    -- Slots per epoch and slot duration are positive.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (slots : 0 < config.SLOT_DURATION_MS)
    -- The historical root window spans at least two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    {start : Epoch}
    -- The new anchor state is in epoch `start`.
    (atStart : getCurrentEpoch firstState = start)
    {first : Root}
    -- The new anchor block has root `first`.
    (hashed : SszType.hashTreeRoot firstBlock = .ok first)
    -- The old node holds the new anchor block at `first`.
    (known : a.blocks[first]? = some firstBlock)
    -- The old node holds the new anchor state at `first`.
    (stored : a.blockStates[first]? = some firstState)
    -- The new anchor block is at the first slot of epoch `start`.
    (startOk : computeStartSlotAtEpoch preset start = .ok firstBlock.slot)
    -- The old anchor epoch is strictly earlier than `start`.
    (older : getCurrentEpoch anchorState < start)
    {since : Root → Prop}
    -- A root satisfies `since` when its checkpoint block at `start` is `first`.
    (reads : ∀ root, since root ↔ a.getCheckpointBlock root start = .ok first)
    {justified finalized : Checkpoint}
    -- The old node has justified checkpoint `justified`.
    (atJustified : a.justifiedCheckpoint = justified)
    -- The old node has finalized checkpoint `finalized`.
    (atFinalized : a.finalizedCheckpoint = finalized)
    -- The finalized epoch is at least `start` and its root is on the chain of `first`.
    (final : start ≤ finalized.epoch) (finalSince : since finalized.root)
    -- The justified block's checkpoint at the finalized epoch is the finalized root.
    (chain : a.getCheckpointBlock justified.root finalized.epoch = .ok finalized.root)
    -- The justified block is not earlier than the start slot of the finalized epoch.
    (room : ∀ block slot, a.blocks[justified.root]? = some block →
      computeStartSlotAtEpoch preset finalized.epoch = .ok slot → slot ≤ block.slot)
    {named : Checkpoint → Prop}
    -- `named` holds every justified and finalized checkpoint of old-node states and pull-ups.
    (naming : ∀ (root : Root) (held state : BeaconState preset fork),
      a.blockStates[root]? = some held →
      state = held ∨ processJustificationAndFinalization held = .ok state →
        named state.currentJustifiedCheckpoint ∧ named state.finalizedCheckpoint)
    -- No two distinct named checkpoints share an epoch after `start`.
    (single : ∀ c d, named c → named d → start < c.epoch → c.epoch = d.epoch → c = d)
    -- The new node holds exactly the old node's blocks on the chain of `first`.
    (synced : ∀ (root : Root) (block : BeaconBlock preset fork),
      b.blocks[root]? = some block ↔ a.blocks[root]? = some block ∧ since root)
    -- Both nodes are at the same current slot.
    (clock : a.getCurrentSlot config = b.getCurrentSlot config)
    -- Both nodes have the same proposer boost root.
    (boost : a.proposerBoostRoot = b.proposerBoostRoot)
    -- Both nodes record the same equivocating validators.
    (slashed : ∀ i : ValidatorIndex,
      a.equivocatingIndices.contains i = b.equivocatingIndices.contains i)
    -- For each unslashed validator, votes match or the new node omits a vote off the chain.
    (votes : ∀ i : ValidatorIndex, a.equivocatingIndices.contains i = false →
      a.latestMessages[i]? = b.latestMessages[i]? ∨ b.latestMessages[i]? = none ∧
        ∀ message, a.latestMessages[i]? = some message →
          ¬ since message.root)
    {headA headB : ForkChoiceNode}
    -- The old node selects `headA`.
    (chosenA : a.getHead config = .ok headA)
    -- The new node selects `headB`.
    (chosenB : b.getHead config = .ok headB) :
    -- Then they agree on what is justified, on what is final and on the head.
    b.justifiedCheckpoint = justified ∧ b.finalizedCheckpoint = finalized ∧ headA = headB ∧
      -- A validator that asks both nodes for its vote gets one and the same data to sign.
      ∀ (here there : OptimisticStore preset fork) slot index one two,
        BeaconApi.produceAttestationData config a here slot index = .ok one →
        BeaconApi.produceAttestationData config b there slot index = .ok two → one = two := by
  subst atStart atJustified atFinalized
  have finalRead := (reads _).mp finalSince
  have within := fun root block held => ((synced root block).mp held).1
  have got := fun root block held read => (synced root block).mpr ⟨held, (reads root).mpr read⟩
  have justRead : a.getCheckpointBlock a.justifiedCheckpoint.root
      (getCurrentEpoch firstState) = .ok first := by
    rw [Store.getCheckpointBlock_trans chain final]; exact finalRead
  have mem : ∀ (root : Root) (held : BeaconState preset fork) (c : Checkpoint),
      a.blockStates[root]? = some held → Names config held c → named c := by
    intro root held c found names
    rcases names with rfl | rfl | ⟨pulled, run, rfl | rfl⟩
    · exact (naming _ _ _ found (.inl rfl)).1
    · exact (naming _ _ _ found (.inl rfl)).2
    · exact (naming _ _ _ found (.inr run)).1
    · exact (naming _ _ _ found (.inr run)).2
  obtain ⟨justified, finalized⟩ := checkpoints old new sound (UInt64.le_of_eq oldSlot)
    (UInt64.le_of_eq newSlot) notZero positive slots window absentOld absentNew hashed stored
    startOk older final finalRead justRead within got clock
    (fun _ _ _ _ c d hx hy cx dy => single c d (mem _ _ _ hx cx) (mem _ _ _ hy dy))
  have oneHead : headA = headB := heads_two before old new (UInt64.le_of_eq oldSlot)
    (UInt64.le_of_eq newSlot) absentOld absentNew hashed known stored startOk final finalRead
    within got clock justified finalized boost chain room slashed
    (fun i counted => (votes i counted).imp id fun lacking =>
      ⟨lacking.1, fun message held read => lacking.2 message held ((reads _).mpr read)⟩)
    (vote_held old.forwardReachable) (vote_held new.forwardReachable) chosenA chosenB
  refine ⟨justified.symm, finalized.symm, oneHead,
    fun here there slot index one two left right => ?_⟩
  subst oneHead
  obtain ⟨block, heldB⟩ := Store.getHead_known chosenB
  have heldA := within _ _ heldB
  obtain ⟨x, stateA, -⟩ := old.reachable.blockStatesFromParents heldA
  obtain ⟨y, stateB, -⟩ := new.reachable.blockStatesFromParents heldB
  obtain rfl := states_same old new (UInt64.le_of_eq newSlot) absentOld absentNew hashed stored
    within stateA stateB
  exact answer_same chosenA chosenB heldA heldB stateA stateB clock left right

end


end EthLib.Consensus.BeaconApi
