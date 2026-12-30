module

public import EthLib.Consensus.Proofs.ForkChoice.Network
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Transition.SigningContextKept

/-!
# Proofs: equivocators propagate across honest stores

An equivocator known to one honest node reaches every up-to-date honest node, and stays there.

It arrives one delay after both that event and GST, under three assumptions on its first slashing.

If a held block carried it, the receiver holds one such block.

Some state on both justified chains registers its signers.

If it came alone, standalone slashings are still open at the receiver.

From Fulu, a snapshot taken once the clock and finality reach activation bounds new equivocators.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Models Models.ForkChoice

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork}

/-- A slashing accepted by one store passes on another, through a shared state with its signers.

The state lies on the walk back from the justified block of each store. -/
theorem Store.onAttesterSlashing_of_common_ancestor
    -- The anchor block is at or before the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {a b after : Store preset fork} {common : BeaconState preset fork}
    -- The first store is built from the anchor by the handlers.
    (reachA : Store.Reachable config anchorState anchorBlock a)
    -- The second store is built from the anchor by the handlers.
    (reachB : Store.Reachable config anchorState anchorBlock b)
    {slashing : AttesterSlashing preset fork}
    -- The first store accepts the attester slashing.
    (accepted : a.onAttesterSlashing config checks slashing = .ok after)
    {x y : ForkChoiceNode} {s t : Slot}
    -- The justified block of the first store walks back to a node.
    (walkA : a.getAncestor { root := a.justifiedCheckpoint.root, payloadStatus := .pending } s =
      .ok x)
    -- The justified block of the second store walks back to a node.
    (walkB : b.getAncestor { root := b.justifiedCheckpoint.root, payloadStatus := .pending } t =
      .ok y)
    -- The first store holds the common state at its ancestor node.
    (atA : a.blockStates[x.root]? = some common)
    -- The second store holds the same state at its ancestor node.
    (atB : b.blockStates[y.root]? = some common)
    -- Every signer in either attestation is already in the registry of that common state.
    (inside : ∀ j, j ∈ slashing.attestation1.attestingIndices.data ∨
      j ∈ slashing.attestation2.attestingIndices.data → j.toNat < common.validators.data.size) :
    -- Then the second store accepts the same slashing.
    b.onAttesterSlashing config checks slashing = .ok (b.addEquivocators slashing) := by
  obtain ⟨slashable, ⟨stateA, read, one, two⟩, -⟩ := Store.onAttesterSlashing_eq_ok_iff.mp accepted
  have foundA : a.blockStates[a.justifiedCheckpoint.root]? = some stateA :=
    Store.blockState_ok_iff.mp read
  obtain ⟨_, held, -⟩ := Store.getAncestor_ok_cases walkB
  obtain ⟨stateB, foundB, -⟩ := reachB.blockStatesFromParents held
  have toA := reachA.relation_of_getAncestor SigningContextKept SigningContextKept.refl
    (fun p q => p.trans q) (fun ok => signingContextKept_stateTransition ok) anchorSlot walkA
    foundA atA
  have toB := reachB.relation_of_getAncestor SigningContextKept SigningContextKept.refl
    (fun p q => p.trans q) (fun ok => signingContextKept_stateTransition ok) anchorSlot walkB
    foundB atB
  refine Store.onAttesterSlashing_eq_ok_iff.mpr ⟨slashable, ⟨stateB, ?_, ?_, ?_⟩, rfl⟩
  · exact Store.blockState_ok_iff.mpr foundB
  · exact toA.isValidIndexedAttestation toB
      (fun j mem => inside j (.inl (by simpa using mem))) one
  · exact toA.isValidIndexedAttestation toB
      (fun j mem => inside j (.inr (by simpa using mem))) two

namespace Models.Network

variable {assignment : Assignment preset} {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- The accepted slashing, alone or in a held block, behind a new equivocator of a move. -/
private theorem Handles.new_equivocator {time : ℕ} {view : Set (Message preset fork)}
    {store after : Store preset fork} {i : ValidatorIndex}
    -- The move taken by the store.
    (handles : Handles config checks sources time view store after)
    -- The validator is on the equivocator list after the move.
    (member : i ∈ after.equivocatingIndices)
    -- The validator was not on the equivocator list before the move.
    (fresh : i ∉ store.equivocatingIndices) :
    -- Some accepted slashing in the view or in a held block names the validator in both votes.
    ∃ slashing : AttesterSlashing preset fork,
      store.onAttesterSlashing config checks slashing = .ok after ∧
      i ∈ slashing.attestation1.attestingIndices.data ∧
      i ∈ slashing.attestation2.attestingIndices.data ∧
      -- A standalone slashing comes while standalone slashings are open at the store.
      ((.attesterSlashing slashing ∈ view ∧ StandaloneSlashingsOpen config store) ∨
        ∃ (signed : SignedBeaconBlock preset fork) (root : Root), .block signed ∈ view ∧
          SszType.hashTreeRoot signed.message = .ok root ∧
          store.blocks.contains root ∧ slashing ∈ signed.message.body.attesterSlashings.data) := by
  cases handles with
  | tick _ _ ticked => exact absurd (Store.onTick_equivocatingIndices ticked ▸ member) fresh
  | block _ added => exact absurd (Store.onBlock_equivocatingIndices added ▸ member) fresh
  | blockAttestation _ _ _ _ attested =>
    exact absurd (Store.onAttestation_equivocatingIndices attested ▸ member) fresh
  | attestation _ attested =>
    exact absurd (Store.onAttestation_equivocatingIndices attested ▸ member) fresh
  | payloadAttestation _ voted =>
    exact absurd (Store.onPayloadAttestationMessage_equivocatingIndices voted ▸ member) fresh
  | envelope _ accepted =>
    exact absurd (Store.onExecutionPayloadEnvelope_equivocatingIndices accepted ▸ member) fresh
  | blockAttesterSlashing mem hashed holds carried slashed =>
    have both := ((Store.mem_equivocatingIndices_of_onAttesterSlashing slashed).mp
      member).resolve_left fresh
    exact ⟨_, slashed, both.1, both.2, .inr ⟨_, _, mem, hashed, holds, carried⟩⟩
  | attesterSlashing allowed slashed =>
    have both := ((Store.mem_equivocatingIndices_of_onAttesterSlashing slashed).mp
      member).resolve_left fresh
    exact ⟨_, slashed, both.1, both.2, .inl allowed⟩

/-- Some move between two events lists a validator that was absent at the first event. -/
private theorem Execution.first_seen_equivocator {v i : ValidatorIndex} {n k : ℕ}
    -- The events are in order.
    (later : n ≤ k)
    -- The validator is absent at the first event.
    (absent : i ∉ ((e.world n).state v).equivocatingIndices)
    -- The validator is present at the second event.
    (member : i ∈ ((e.world k).state v).equivocatingIndices) :
    -- Some event between them starts the move.
    ∃ m, n ≤ m ∧ m < k ∧
      -- The validator is absent before the move.
      i ∉ ((e.world m).state v).equivocatingIndices ∧
      -- It is present after the move.
      i ∈ ((e.world (m + 1)).state v).equivocatingIndices ∧
      -- The store takes the move with its view at that event.
      Handles config checks sources (e.world m).time ((e.world m).view v)
        ((e.world m).state v) ((e.world (m + 1)).state v) := by
  induction k, later using Nat.le_induction with
  | base => exact absurd member absent
  | succ k le ih =>
    by_cases old : i ∈ ((e.world k).state v).equivocatingIndices
    · obtain ⟨m, lower, lt, rest⟩ := ih old
      exact ⟨m, lower, Nat.lt_succ_of_lt lt, rest⟩
    · rcases e.state_succ k v with same | ⟨-, moved⟩
      · exact absurd (same ▸ member) old
      · exact ⟨k, le, Nat.lt_succ_self k, old, member, moved⟩

/-- Once a validator is on a store's equivocator list, it stays there at later events. -/
theorem Execution.mem_equivocatingIndices_of_le
    {u i : ValidatorIndex} {k l : ℕ}
    -- The second event is at or after the first.
    (later : k ≤ l)
    -- The validator is on the list at the earlier event.
    (known : i ∈ ((e.world k).state u).equivocatingIndices) :
    -- It remains on the list at the later event.
    i ∈ ((e.world l).state u).equivocatingIndices := by
  induction l, later using Nat.le_induction with
  | base => exact known
  | succ l _ ih =>
    rcases e.state_succ l u with same | ⟨-, moved⟩
    · exact same ▸ ih
    · cases moved with
      | tick _ _ ticked => exact Store.onTick_equivocatingIndices ticked ▸ ih
      | block _ added => exact Store.onBlock_equivocatingIndices added ▸ ih
      | blockAttestation _ _ _ _ attested =>
        exact Store.onAttestation_equivocatingIndices attested ▸ ih
      | attestation _ attested => exact Store.onAttestation_equivocatingIndices attested ▸ ih
      | payloadAttestation _ voted =>
        exact Store.onPayloadAttestationMessage_equivocatingIndices voted ▸ ih
      | envelope _ accepted =>
        exact Store.onExecutionPayloadEnvelope_equivocatingIndices accepted ▸ ih
      | blockAttesterSlashing _ _ _ _ slashed =>
        exact (Store.mem_equivocatingIndices_of_onAttesterSlashing slashed).mpr (.inl ih)
      | attesterSlashing _ slashed =>
        exact (Store.mem_equivocatingIndices_of_onAttesterSlashing slashed).mpr (.inl ih)

/-! ## Equivocators during the pause

A block is in the pause by its slot, and a standalone slashing by the store clock.

EIP-8560 at ac34b0a5761332f33805f910d6aab52ccc495954, §Activation and End.
-/

/-- From Fulu, once finality reaches activation, a held block with a slashing was held already. -/
private theorem Execution.blocks_of_carried_slashing
    {v : ValidatorIndex} {n k : ℕ} {root : Root} {block : BeaconBlock preset fork}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- The finalized epoch at the snapshot has reached activation.
    (finalized : config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤
      ((e.world n).state v).finalizedCheckpoint.epoch)
    -- The store holds this block at event k.
    (held : ((e.world k).state v).blocks[root]? = some block)
    {slashing : AttesterSlashing preset fork}
    -- Its body contains this attester slashing.
    (carried : slashing ∈ block.body.attesterSlashings.data) :
    -- The snapshot already contains the same block at that root.
    ((e.world n).state v).blocks[root]? = some block := by
  rcases e.exists_addBlockRun_of_blocks held with initial | ⟨j, -, signed, -, rfl, -, ⟨run⟩⟩
  · -- The trusted anchor need not have passed block validation.
    exact e.blocks_of_le (Nat.zero_le n) initial
  rcases Nat.lt_or_ge j n with before | since
  · -- The block entered before the snapshot and remains there.
    apply e.blocks_of_le (Nat.succ_le_of_lt before)
    simp [run.blocks]
  -- A newly imported block must have a slot after the start of the finalized epoch.
  obtain ⟨start, startOk, lt⟩ := (Store.validateOnBlock_checks run.validOk).2.1
  have reached := UInt64.le_trans finalized (e.checkpointsAdvance_of_le v since).2.epoch_le
  rw [← computeEpochAtSlot_computeStartSlotAtEpoch
    (UInt64.lt_iff_toNat_lt.mpr preset.slotsPerEpoch_toNat_pos) startOk] at reached
  have paused := UInt64.le_trans reached (UInt64.le_iff_toNat_le.mpr
    (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp (UInt64.le_of_lt lt))))
  -- Such a block is subject to the pause, so it cannot carry the slashing.
  have empty := Store.validateOnBlock_attesterSlashings_empty run.validOk fulu paused
  simp [Array.isEmpty_iff.mp empty] at carried

/-- Once the clock and finality reach activation, new equivocators come from blocks held then.

The other outcome is a block of the view whose body differs from the block stored at its root. -/
theorem Execution.exists_slashing_of_new_equivocator
    {v i : ValidatorIndex} {n k : ℕ} {epoch : Epoch}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork)
    -- Event k is at or after the snapshot at n.
    (later : n ≤ k)
    -- The store reads this epoch at the snapshot.
    (read : ((e.world n).state v).getCurrentStoreEpoch config = .ok epoch)
    -- The store clock has reached activation.
    (paused : config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤ epoch)
    -- So has its finalized epoch.
    (finalized : config.ATTESTER_SLASHINGS_DISABLED_EPOCH ≤
      ((e.world n).state v).finalizedCheckpoint.epoch)
    -- The snapshot does not list the validator as an equivocator.
    (absent : i ∉ ((e.world n).state v).equivocatingIndices)
    -- The later store lists it.
    (member : i ∈ ((e.world k).state v).equivocatingIndices) :
    -- The snapshot holds a block.
    (∃ (root : Root) (block : BeaconBlock preset fork),
      ((e.world n).state v).blocks[root]? = some block ∧
      -- The block carries an attester slashing.
      ∃ slashing ∈ block.body.attesterSlashings.data,
        -- The first vote of the slashing names the validator.
        i ∈ slashing.attestation1.attestingIndices.data ∧
        -- The second vote names it too.
        i ∈ slashing.attestation2.attestingIndices.data) ∨
      -- Or, at k, a block of the view and the block stored at its root differ in body.
      ∃ (signed : SignedBeaconBlock preset fork) (root : Root) (block : BeaconBlock preset fork),
        .block signed ∈ (e.world k).view v ∧ SszType.hashTreeRoot signed.message = .ok root ∧
        ((e.world k).state v).blocks[root]? = some block ∧ signed.message.body ≠ block.body ∧
        -- The block of the view carries an attester slashing.
        ∃ slashing ∈ signed.message.body.attesterSlashings.data,
          -- Both votes of the slashing name the validator.
          i ∈ slashing.attestation1.attestingIndices.data ∧
            i ∈ slashing.attestation2.attestingIndices.data := by
  obtain ⟨m, since, lt, fresh, listed, moved⟩ := e.first_seen_equivocator later absent member
  obtain ⟨slashing, -, one, two, source⟩ := moved.new_equivocator listed fresh
  rcases source with ⟨-, opened⟩ | ⟨signed, root, seen, hashed, held, carried⟩
  · -- The store clock cannot return to an epoch that permits a standalone slashing.
    simp only [Store.getCurrentStoreEpoch, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at read
    obtain ⟨slot, slotOk, rfl⟩ := read
    obtain ⟨now, nowOk, le⟩ := (e.clock_of_le v since).2.2 slot slotOk
    have reached := UInt64.le_trans paused (UInt64.le_iff_toNat_le.mpr
      (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp le)))
    refine (not_standaloneSlashingsOpen_of_le fulu ?_ reached opened).elim
    rw [Store.getCurrentStoreEpoch, nowOk]
    rfl
  · -- The view and the stored entry persist to k, where their bodies agree or differ.
    obtain ⟨block, found⟩ := Option.isSome_iff_exists.mp
      (Std.TreeMap.contains_eq_isSome_getElem?.symm.trans held)
    have atK := e.blocks_of_le (Nat.le_of_lt lt) found
    by_cases same : signed.message.body = block.body
    · rw [same] at carried
      exact .inl ⟨root, block, e.blocks_of_carried_slashing fulu finalized found carried,
        slashing, carried, one, two⟩
    · exact .inr ⟨signed, root, block, e.monotone_view v (Nat.le_of_lt lt) seen, hashed, atK, same,
        slashing, carried, one, two⟩

/-! ## Delivery between honest stores -/

/-- An equivocator known to one honest node reaches an up-to-date honest node and stays there.

It arrives one delay after both the sender's event and GST.

The receiver holds a block that carried the first slashing, if any, and a state with its signers.

Standalone slashings must still be open at the receiver if that slashing came alone. -/
theorem Execution.mem_equivocatingIndices_of_partiallySynchronous
    {anchor : Store preset fork}
    -- The shared anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at or before the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {v u : ValidatorIndex}
    -- The sending node is honest.
    (hv : v ∈ J)
    -- The receiving node is honest.
    (hu : u ∈ J)
    -- The sender starts from the anchor store.
    (startV : e.start v = anchor)
    -- The receiver starts from the anchor store.
    (startU : e.start u = anchor)
    {GST Δ : ℕ}
    -- After GST the network delivers every message within Δ.
    (sync : e.PartiallySynchronous GST Δ)
    {n k : ℕ}
    -- Event k is at least one delay after event n and GST.
    (late : max (e.world n).time GST + Δ ≤ (e.world k).time)
    -- At event k the receiving node has processed all messages in its view.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    {i : ValidatorIndex}
    -- Standalone slashings are open at the receiver if the sender first took one naming `i` alone.
    (openSlashings : ∀ m < n, ∀ slashing : AttesterSlashing preset fork,
      i ∈ slashing.attestation1.attestingIndices.data →
      i ∈ slashing.attestation2.attestingIndices.data →
      i ∉ ((e.world m).state v).equivocatingIndices →
      ((e.world m).state v).onAttesterSlashing config checks slashing =
        .ok ((e.world (m + 1)).state v) →
      .attesterSlashing slashing ∈ (e.world m).view v →
      StandaloneSlashingsOpen config ((e.world m).state v) →
      StandaloneSlashingsOpen config ((e.world k).state u))
    -- If a held block carried the slashing that first named `i`, the receiver holds one such block.
    (blocks : ∀ m < n, ∀ slashing : AttesterSlashing preset fork,
      i ∈ slashing.attestation1.attestingIndices.data →
      i ∈ slashing.attestation2.attestingIndices.data →
      i ∉ ((e.world m).state v).equivocatingIndices →
      ((e.world m).state v).onAttesterSlashing config checks slashing =
        .ok ((e.world (m + 1)).state v) →
      (∃ (signed : SignedBeaconBlock preset fork) (root : Root),
        .block signed ∈ (e.world m).view v ∧ SszType.hashTreeRoot signed.message = .ok root ∧
        ((e.world m).state v).blocks.contains root ∧
        slashing ∈ signed.message.body.attesterSlashings.data) →
      ∃ (signed : SignedBeaconBlock preset fork) (root : Root),
        .block signed ∈ (e.world m).view v ∧ SszType.hashTreeRoot signed.message = .ok root ∧
        ((e.world m).state v).blocks.contains root ∧
        slashing ∈ signed.message.body.attesterSlashings.data ∧
        ((e.world k).state u).blocks.contains root)
    -- The slashing that first named `i` at the sender has its signers in a shared state.
    (shared : ∀ m < n, ∀ slashing : AttesterSlashing preset fork,
      i ∈ slashing.attestation1.attestingIndices.data →
      i ∈ slashing.attestation2.attestingIndices.data →
      i ∉ ((e.world m).state v).equivocatingIndices →
      ((e.world m).state v).onAttesterSlashing config checks slashing =
        .ok ((e.world (m + 1)).state v) →
      -- The state sits on the walk back from the justified block of each of the two stores.
      ∃ (x y : ForkChoiceNode) (s t : Slot) (common : BeaconState preset fork),
        ((e.world m).state v).getAncestor
          { root := ((e.world m).state v).justifiedCheckpoint.root,
            payloadStatus := .pending } s = .ok x ∧
        ((e.world k).state u).getAncestor
          { root := ((e.world k).state u).justifiedCheckpoint.root,
            payloadStatus := .pending } t = .ok y ∧
        ((e.world m).state v).blockStates[x.root]? = some common ∧
        ((e.world k).state u).blockStates[y.root]? = some common ∧
        -- Its registry holds every signer of either attestation.
        ∀ j, j ∈ slashing.attestation1.attestingIndices.data ∨
          j ∈ slashing.attestation2.attestingIndices.data →
          j.toNat < common.validators.data.size)
    -- The validator is on the sender's equivocator list at event n.
    (known : i ∈ ((e.world n).state v).equivocatingIndices)
    {l : ℕ}
    -- Any event from k onward.
    (later : k ≤ l) :
    -- The validator is on the receiver's equivocator list at event l.
    i ∈ ((e.world l).state u).equivocatingIndices := by
  have absent : i ∉ ((e.world 0).state v).equivocatingIndices := by
    change i ∉ (e.start v).equivocatingIndices
    simp [startV, Store.getForkchoiceStore_equivocatingIndices anchored]
  have reachV := fun j => e.reachable_of_start (startV ▸ Store.Reachable.anchor anchored) j
  have reachU := e.reachable_of_start (startU ▸ Store.Reachable.anchor anchored) k
  obtain ⟨m, -, lt, fresh, member, moved⟩ :=
    e.first_seen_equivocator (Nat.zero_le n) absent known
  obtain ⟨slashing, accepted, one, two, source⟩ := moved.new_equivocator member fresh
  obtain ⟨x, y, s, t, common, walkA, walkB, atA, atB, inside⟩ :=
    shared m lt slashing one two fresh accepted
  have ok := Store.onAttesterSlashing_of_common_ancestor anchorSlot (reachV m) reachU accepted
    walkA walkB atA atB inside
  have timeLe : (e.world m).time ≤ (e.world n).time := e.monotone_time (Nat.le_of_lt lt)
  have bound : max (e.world m).time GST + Δ ≤ (e.world k).time := by omega
  have positive := sync.1
  have order : m ≤ k := by
    by_contra! wrong
    have : (e.world k).time ≤ (e.world m).time := e.monotone_time (Nat.le_of_lt wrong)
    omega
  have move : Handles config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u) (((e.world k).state u).addEquivocators slashing) := by
    rcases source with ⟨mem, opened⟩ | ⟨signed, root, mem, hashed, holds, carried⟩
    · -- A standalone slashing moved the sender, so slashings were open there.
      have receiverOpen := openSlashings m lt slashing one two fresh accepted mem opened
      exact .attesterSlashing ⟨sync.2.2 m k order v hv u hu _ mem bound, receiverOpen⟩ ok
    · -- The receiver holds some held block of the sender that carried the slashing.
      obtain ⟨signed', root', mem', hashed', -, carried', received⟩ :=
        blocks m lt slashing one two fresh accepted ⟨signed, root, mem, hashed, holds, carried⟩
      exact .blockAttesterSlashing (sync.2.2 m k order v hv u hu _ mem' bound) hashed' received
        carried' ok
  have atK : i ∈ ((e.world k).state u).equivocatingIndices := by
    rw [← upToDate.2 _ move]
    exact Store.mem_addEquivocators.mpr (.inr ⟨one, two⟩)
  exact e.mem_equivocatingIndices_of_le later atK

end Models.Network

end EthLib.Consensus
