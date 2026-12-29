module

public import EthLib.Consensus.Proofs.ForkChoice.Network
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.Transition.SigningContextKept

/-!
# Proofs: equivocators propagate across honest stores

An equivocator known to one honest node reaches every up-to-date honest node, and stays there.

It arrives one delay after both that event and GST, under three assumptions on its first slashing.

If a held block carried it, the receiver holds one such block.

Some state on both justified chains registers its signers.

If it came alone, standalone slashings are still open at the receiver.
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

/-- Every known equivocator entered the store by a slashing at some earlier event. -/
private theorem Execution.first_seen_equivocator {v i : ValidatorIndex}
    (empty : (e.start v).equivocatingIndices = []) :
    ∀ n, i ∈ ((e.world n).state v).equivocatingIndices →
      ∃ m, m < n ∧ i ∉ ((e.world m).state v).equivocatingIndices ∧
        i ∈ ((e.world (m + 1)).state v).equivocatingIndices ∧
        Handles config checks sources (e.world m).time ((e.world m).view v)
          ((e.world m).state v) ((e.world (m + 1)).state v) := by
  intro n
  induction n with
  | zero =>
    intro member
    have : i ∈ (e.start v).equivocatingIndices := member
    rw [empty] at this
    cases this
  | succ n ih =>
    intro member
    by_cases old : i ∈ ((e.world n).state v).equivocatingIndices
    · obtain ⟨m, lt, rest⟩ := ih old
      exact ⟨m, Nat.lt_succ_of_lt lt, rest⟩
    · rcases e.state_succ n v with same | ⟨-, moved⟩
      · exact absurd (same ▸ member) old
      · exact ⟨n, Nat.lt_succ_self n, old, member, moved⟩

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
  have emptyV : (e.start v).equivocatingIndices = [] := by
    rw [startV]
    exact Store.getForkchoiceStore_equivocatingIndices anchored
  have reachV := fun j => e.reachable_of_start (startV ▸ Store.Reachable.anchor anchored) j
  have reachU := e.reachable_of_start (startU ▸ Store.Reachable.anchor anchored) k
  obtain ⟨m, lt, fresh, member, moved⟩ := e.first_seen_equivocator emptyV n known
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
