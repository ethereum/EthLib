module

public import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
public import EthLib.Consensus.Proofs.Transition.SigningContextKept

/-!
# Proofs: equivocator propagation among honest nodes from PQ

A store records an equivocator only from an accepted attester slashing, and keeps the record.

Under partial synchrony, an honest receiver sees that slashing one delay after stabilization.

From PQ, it accepts the slashing when both justified states read the same signer keys and domain.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Models.Network

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A newly recorded equivocator comes from an accepted attester slashing in the node's view. -/
private theorem new_equivocator {time : ℕ} {view : Set (Message preset fork)}
    {store after : Store preset} {i : ValidatorIndex}
    -- The step updates the store from `store` to `after`.
    (handles : Handles config checks sources time view store after)
    -- Validator `i` is recorded in `after` but was not in `store`.
    (mem : i ∈ after.equivocatingIndices) (fresh : i ∉ store.equivocatingIndices) :
    -- Some accepted attester slashing in the view names `i` in both attestations.
    ∃ slashing : AttesterSlashing preset fork,
      store.onAttesterSlashing config checks slashing = .ok after ∧
      i ∈ slashing.attestation1.attestingIndices.data ∧
      i ∈ slashing.attestation2.attestingIndices.data ∧
      (.attesterSlashing slashing ∈ view ∨
        ∃ (signed : SignedBeaconBlock preset fork) (root : Root), .block signed ∈ view ∧
          SszType.hashTreeRoot signed.message = .ok root ∧
          store.blocks.contains root ∧ slashing ∈ signed.message.body.attesterSlashings.data) := by
  cases handles with
  | tick _ _ ticked => exact absurd (Store.onTick_equivocatingIndices ticked ▸ mem) fresh
  | block _ added => exact absurd (Store.onBlock_equivocatingIndices added ▸ mem) fresh
  | blockAttestation _ _ _ _ attested =>
    exact absurd (Store.onAttestation_equivocatingIndices attested ▸ mem) fresh
  | attestation _ attested =>
    exact absurd (Store.onAttestation_equivocatingIndices attested ▸ mem) fresh
  | payloadAttestation _ voted =>
    exact absurd (Store.onPayloadAttestationMessage_equivocatingIndices voted ▸ mem) fresh
  | envelope _ accepted =>
    exact absurd (Store.onExecutionPayloadEnvelope_equivocatingIndices accepted ▸ mem) fresh
  | blockAttesterSlashing seen hashed holds carried slashed =>
    have both := ((Store.mem_equivocatingIndices_of_onAttesterSlashing slashed).mp
      mem).resolve_left fresh
    exact ⟨_, slashed, both.1, both.2, .inr ⟨_, _, seen, hashed, holds, carried⟩⟩
  | attesterSlashing seen slashed =>
    have both := ((Store.mem_equivocatingIndices_of_onAttesterSlashing slashed).mp
      mem).resolve_left fresh
    exact ⟨_, slashed, both.1, both.2, .inl seen⟩

/-- Starting from an empty equivocator list, any recorded equivocator was added at some step. -/
private theorem first_seen {v i : ValidatorIndex}
    -- The node starts with no known equivocator.
    (empty : (e.start v).equivocatingIndices = []) :
    -- Some step before `n` added `i` to the equivocators of the node.
    ∀ n, i ∈ ((e.world n).state v).equivocatingIndices →
      ∃ m, m < n ∧ i ∉ ((e.world m).state v).equivocatingIndices ∧
        i ∈ ((e.world (m + 1)).state v).equivocatingIndices ∧
        Handles config checks sources (e.world m).time ((e.world m).view v)
          ((e.world m).state v) ((e.world (m + 1)).state v) := by
  intro n
  induction n with
  | zero =>
    intro mem
    have : i ∈ (e.start v).equivocatingIndices := mem
    rw [empty] at this
    cases this
  | succ n ih =>
    intro mem
    by_cases old : i ∈ ((e.world n).state v).equivocatingIndices
    · obtain ⟨m, lt, rest⟩ := ih old
      exact ⟨m, Nat.lt_succ_of_lt lt, rest⟩
    · rcases e.state_succ n v with same | ⟨-, moved⟩
      · exact absurd (same ▸ mem) old
      · exact ⟨n, Nat.lt_succ_self n, old, mem, moved⟩

/-- An attester slashing accepted by one PQ store is accepted by another with a shared context. -/
private theorem accepted_elsewhere
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {a b after : Store preset} {common stateA stateB : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    -- Store `a` accepts the slashing.
    (accepted : a.onAttesterSlashing config checks slashing = .ok after)
    -- Store `a` holds a justified state at `fork`.
    (foundA : a.blockStates[a.justifiedCheckpoint.root]? = some ⟨fork, stateA⟩)
    -- Store `b` holds a justified state at `fork`.
    (foundB : b.blockStates[b.justifiedCheckpoint.root]? = some ⟨fork, stateB⟩)
    -- Both justified states keep the signing context of `common`.
    (toA : SigningContextKept common stateA) (toB : SigningContextKept common stateB)
    -- Every attesting index exists in `common`.
    (inside : ∀ j, j ∈ slashing.attestation1.attestingIndices.data ∨
      j ∈ slashing.attestation2.attestingIndices.data → j.toNat < common.validators.data.size)
    -- The registry of each justified state holds the keys of its fork.
    (keysA : KeysOfFork stateA) (keysB : KeysOfFork stateB) :
    -- Store `b` also accepts the slashing and records its equivocators.
    b.onAttesterSlashing config checks slashing = .ok (b.addEquivocators slashing) := by
  obtain ⟨slashable, ⟨forked, read, one, two⟩, -⟩ := Store.onAttesterSlashing_eq_ok_iff.mp accepted
  have readA : a.blockStates[a.justifiedCheckpoint.root]? = some forked := by
    unfold Store.forkedBlockState at read
    cases found : a.blockStates[a.justifiedCheckpoint.root]? with
    | none => simp [found, throw, throwThe, MonadExceptOf.throw] at read
    | some value => simpa [found, pure, Except.pure] using read
  have forkedEq : forked = ⟨fork, stateA⟩ := by
    rw [foundA] at readA
    exact (Option.some.inj readA).symm
  subst forkedEq
  refine Store.onAttesterSlashing_eq_ok_iff.mpr ⟨slashable, ⟨⟨fork, stateB⟩, ?_, ?_, ?_⟩, rfl⟩
  · simp [Store.forkedBlockState, foundB, pure, Except.pure]
  · exact toA.isValidIndexedAttestation_of_pq pq toB keysA keysB
      (fun j mem => inside j (.inl (by simpa using mem))) one
  · exact toA.isValidIndexedAttestation_of_pq pq toB keysA keysB
      (fun j mem => inside j (.inr (by simpa using mem))) two

/-- Once a validator is recorded as an equivocator by a node, it stays recorded at later steps. -/
private theorem equivocator_kept
    {u i : ValidatorIndex} {k l : ℕ}
    -- The later step is at or after the step where the equivocator is known.
    (later : k ≤ l)
    -- The node already knows the equivocator at the earlier step.
    (known : i ∈ ((e.world k).state u).equivocatingIndices) :
    -- The node still knows the equivocator at the later step.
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

/-- From PQ, an up-to-date honest receiver knows an honest sender's equivocator a delay later.

The delay counts from the later of the time of the step and `GST`, and the record then stays.

Acceptance of the slashing needs a signing context that the two justified states share. -/
theorem Models.Network.Execution.mem_equivocatingIndices_of_pq
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {anchor : Store preset}
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The sender `v` and the receiver `u` are honest.
    {v u : ValidatorIndex} (senderHonest : v ∈ J) (receiverHonest : u ∈ J)
    -- The sender starts from the anchor store.
    (start : e.start v = anchor)
    -- The network is partially synchronous with stabilization time and delay.
    {GST Δ : ℕ} (sync : e.PartiallySynchronous GST Δ) {n k : ℕ} {i : ValidatorIndex}
    -- The sender knows `i` as an equivocator at step `n`.
    (known : i ∈ ((e.world n).state v).equivocatingIndices)
    -- Step `k` is at least one network delay after both step `n` and stabilization.
    (late : max (e.world n).time GST + Δ ≤ (e.world k).time)
    -- The receiver has processed its view by step `k`.
    (upToDate : UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- A block in the sender's view and store before it records `i`, carrying a slashing of `i`.
    (blocks : ∀ m < n, ∀ (signed : SignedBeaconBlock preset fork) (root : Root)
      (slashing : AttesterSlashing preset fork),
      i ∉ ((e.world m).state v).equivocatingIndices →
      .block signed ∈ (e.world m).view v → SszType.hashTreeRoot signed.message = .ok root →
      ((e.world m).state v).blocks.contains root →
      slashing ∈ signed.message.body.attesterSlashings.data →
      i ∈ slashing.attestation1.attestingIndices.data →
      i ∈ slashing.attestation2.attestingIndices.data →
      -- The receiver's store holds that block at step `k`.
      ((e.world k).state u).blocks.contains root)
    -- A slashing of `i` the sender's store would accept before step `n`, before it records `i`.
    (shared : ∀ m < n, ∀ (slashing : AttesterSlashing preset fork) after,
      i ∉ ((e.world m).state v).equivocatingIndices →
      ((e.world m).state v).onAttesterSlashing config checks slashing = .ok after →
      i ∈ slashing.attestation1.attestingIndices.data →
      i ∈ slashing.attestation2.attestingIndices.data →
      -- Sender and receiver share a state for the checks of that slashing.
      ∃ (common stateA stateB : BeaconState preset fork),
        -- The sender's justified state at step `m` is `stateA`.
        ((e.world m).state v).blockStates[
          ((e.world m).state v).justifiedCheckpoint.root]? = some ⟨fork, stateA⟩ ∧
        -- The receiver's justified state at step `k` is `stateB`.
        ((e.world k).state u).blockStates[
          ((e.world k).state u).justifiedCheckpoint.root]? = some ⟨fork, stateB⟩ ∧
        -- Both keep the signing context of the common state.
        SigningContextKept common stateA ∧ SigningContextKept common stateB ∧
        -- Every signer of the slashing is in the registry of the common state.
        (∀ j, j ∈ slashing.attestation1.attestingIndices.data ∨
          j ∈ slashing.attestation2.attestingIndices.data →
          j.toNat < common.validators.data.size) ∧
        -- The registries of both justified states hold the keys of their fork.
        KeysOfFork stateA ∧ KeysOfFork stateB) :
    -- The receiver knows `i` as an equivocator from step `k` on.
    ∀ l, k ≤ l → i ∈ ((e.world l).state u).equivocatingIndices := by
  intro l later
  have empty : (e.start v).equivocatingIndices = [] := by
    rw [start]
    exact Store.getForkchoiceStore_equivocatingIndices anchored
  obtain ⟨m, lt, fresh, mem, moved⟩ := first_seen empty n known
  obtain ⟨slashing, accepted, one, two, source⟩ := new_equivocator moved mem fresh
  obtain ⟨common, stateA, stateB, foundA, foundB, toA, toB, inside, keysA, keysB⟩ :=
    shared m lt slashing _ fresh accepted one two
  have ok := accepted_elsewhere pq accepted foundA foundB toA toB inside keysA keysB
  have timeLe : (e.world m).time ≤ (e.world n).time := e.monotone_time (Nat.le_of_lt lt)
  have bound : max (e.world m).time GST + Δ ≤ (e.world k).time := by omega
  have positive := sync.1
  have order : m ≤ k := by
    by_contra! wrong
    have : (e.world k).time ≤ (e.world m).time := e.monotone_time (Nat.le_of_lt wrong)
    omega
  -- The receiver sees the slashing, as a message or in a block, and can accept it.
  have move : Handles config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u) (((e.world k).state u).addEquivocators slashing) := by
    rcases source with mem | ⟨signed, root, mem, hashed, holds, carried⟩
    · exact .attesterSlashing (sync.2.2 m k order v senderHonest u receiverHonest _ mem bound) ok
    · exact .blockAttesterSlashing
        (sync.2.2 m k order v senderHonest u receiverHonest _ mem bound) hashed
        (blocks m lt signed root slashing fresh mem hashed holds carried one two) carried ok
  -- An up-to-date receiver has already made that move.
  have atK : i ∈ ((e.world k).state u).equivocatingIndices := by
    rw [← upToDate.2 _ move]
    exact Store.mem_addEquivocators.mpr (.inr ⟨one, two⟩)
  exact equivocator_kept later atK

end EthLib.Consensus
