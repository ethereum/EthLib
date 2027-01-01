module

public import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
public import EthLib.Consensus.Proofs.Transition.SigningContextKept

/-!
# Proofs: equivocator propagation among honest nodes after the PQ upgrade

Once an honest fork-choice store records a validator as an equivocator, it keeps that record.

After the PQ upgrade, a double voter caught by one honest node is known to every honest node.

Delivery takes one network delay once the honest stores share a PQ signing context.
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
private theorem first_seen {v i : ValidatorIndex} (empty : (e.start v).equivocatingIndices = []) :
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

/-- Indexed attestation validity transfers across PQ states sharing a signing context. -/
private theorem valid_indexed_of_pq
    -- The fork is at or after the PQ upgrade.
    (pq : .pq ≤ fork) {common one other : BeaconState preset fork}
    {indexed : IndexedAttestation preset fork}
    -- Both states keep the signing context of a common ancestor.
    (toOne : SigningContextKept common one) (toOther : SigningContextKept common other)
    -- Every attesting index exists in the common ancestor.
    (inside : ∀ j ∈ indexed.attestingIndices.data.toList,
      j.toNat < common.validators.data.size)
    -- Every attesting validator carries a valid PQ key in both states.
    (keys : ∀ (state : BeaconState preset fork) j w, (state = one ∨ state = other) →
      j ∈ indexed.attestingIndices.data.toList →
      state.validators.data[j.toNat]? = some w → w.KeysAt fork)
    -- The indexed attestation is valid in the first state.
    (valid : isValidIndexedAttestation config checks one indexed = .ok true) :
    -- It is also valid in the second state.
    isValidIndexedAttestation config checks other indexed = .ok true := by
  have read : ∀ j ∈ indexed.attestingIndices.data.toList,
      (Validator.xmssPubkey <$> liftAccessor (getValidator other j)) =
        (Validator.xmssPubkey <$> liftAccessor (getValidator one j)) := by
    intro j mem
    obtain ⟨c, fc⟩ : ∃ c, common.validators.data[j.toNat]? = some c :=
      ⟨_, Array.getElem?_eq_getElem (inside j mem)⟩
    obtain ⟨v, f1, k1⟩ :=
      validators_getElem?_of_validatorKeys_prefix toOne.keys fc
    obtain ⟨w, f2, k2⟩ :=
      validators_getElem?_of_validatorKeys_prefix toOther.keys fc
    have form : ∀ (state : BeaconState preset fork) w, (state = one ∨ state = other) →
        state.validators.data[j.toNat]? = some w →
        w.pubkey = requestPubkey w.xmssPubkey := fun state w which found => by
      simpa [Validator.KeysAt, pq] using keys state j w which mem found
    have xmss : w.xmssPubkey = v.xmssPubkey := requestPubkey_injective
      ((form other w (.inr rfl) f2).symm.trans
        (k2.trans (k1.symm.trans (form one v (.inl rfl) f1))))
    simp [getValidator_eq_ok_iff.mpr f1, getValidator_eq_ok_iff.mpr f2,
      liftAccessor, Except.mapError, Functor.map, Except.map, xmss]
  have domain : getDomain config other DOMAIN_BEACON_ATTESTER
        (some indexed.data.target.epoch) =
      getDomain config one DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) := by
    simp only [getDomain, Option.getD_some,
      toOther.forkVersions.trans toOne.forkVersions.symm,
      toOther.genesisValidatorsRoot.trans toOne.genesisValidatorsRoot.symm]
  have nb : ¬ fork < .pq := Nat.not_lt.mpr pq
  unfold isValidIndexedAttestation at valid ⊢
  simp only [nb, ↓reduceDIte, bind_pure_comp,
    Array.mapM_eq_mapM_toList] at valid ⊢
  rw [mapM_congr read, domain]
  exact valid

/-- An attester slashing accepted by one PQ store is accepted by another with a shared context. -/
private theorem accepted_elsewhere
    -- The fork is at or after the PQ upgrade.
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
    -- Every attesting validator carries a valid PQ key in both justified states.
    (keys : ∀ (state : BeaconState preset fork) j w,
      (state = stateA ∨ state = stateB) →
      (j ∈ slashing.attestation1.attestingIndices.data ∨
        j ∈ slashing.attestation2.attestingIndices.data) →
      state.validators.data[j.toNat]? = some w → w.KeysAt fork) :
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
  · refine valid_indexed_of_pq pq toA toB (fun j mem => inside j (.inl (by simpa using mem))) ?_ one
    intro state j w which mem found
    exact keys state j w which (.inl (by simpa using mem)) found
  · refine valid_indexed_of_pq pq toA toB (fun j mem => inside j (.inr (by simpa using mem))) ?_ two
    intro state j w which mem found
    exact keys state j w which (.inr (by simpa using mem)) found

/-- Once a validator is recorded as an equivocator by a node, it stays recorded at later steps. -/
theorem Models.Network.Execution.mem_equivocatingIndices_of_le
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

/-- After PQ, an equivocator known to one honest node is known to every honest node one delay later.

The record persists at every subsequent step once delivered. -/
theorem Models.Network.Execution.mem_equivocatingIndices_of_pq
    -- The execution runs at a PQ fork.
    (pq : .pq ≤ fork)
    {anchor : Store preset}
    -- The anchor store is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Every honest node starts from that anchor store.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The network is partially synchronous with stabilization time and delay.
    {GST Δ : ℕ} (sync : e.PartiallySynchronous GST Δ) {n k : ℕ}
    -- Step `k` is at least one network delay after both step `n` and stabilization.
    (late : max (e.world n).time GST + Δ ≤ (e.world k).time)
    -- Every honest node has processed its view by step `k`.
    (upToDate : ∀ u ∈ J, UpToDate config checks sources (e.world k).time ((e.world k).view u)
      ((e.world k).state u))
    -- Every block known to an honest node at step `n` is known to every honest node at step `k`.
    (blocks : ∀ v ∈ J, ∀ u ∈ J, ∀ root : Root, ((e.world n).state v).blocks.contains root →
      ((e.world k).state u).blocks.contains root)
    -- Justified states share a PQ signing context covering every slashing accepted before step `n`.
    (shared : ∀ v ∈ J, ∀ u ∈ J, ∀ m < n, ∀ (slashing : AttesterSlashing preset fork) after,
      ((e.world m).state v).onAttesterSlashing config checks slashing = .ok after →
      ∃ (common stateA stateB : BeaconState preset fork),
        ((e.world m).state v).blockStates[
          ((e.world m).state v).justifiedCheckpoint.root]? = some ⟨fork, stateA⟩ ∧
        ((e.world k).state u).blockStates[
          ((e.world k).state u).justifiedCheckpoint.root]? = some ⟨fork, stateB⟩ ∧
        SigningContextKept common stateA ∧ SigningContextKept common stateB ∧
        (∀ j, j ∈ slashing.attestation1.attestingIndices.data ∨
          j ∈ slashing.attestation2.attestingIndices.data →
          j.toNat < common.validators.data.size) ∧
        ∀ (state : BeaconState preset fork) j w, (state = stateA ∨ state = stateB) →
          (j ∈ slashing.attestation1.attestingIndices.data ∨
            j ∈ slashing.attestation2.attestingIndices.data) →
          state.validators.data[j.toNat]? = some w → w.KeysAt fork) :
    -- Every equivocator known to an honest node at step `n` is known to every honest node from `k`.
    ∀ v ∈ J, ∀ i ∈ ((e.world n).state v).equivocatingIndices,
      ∀ u ∈ J, ∀ l, k ≤ l → i ∈ ((e.world l).state u).equivocatingIndices := by
  have empty : ∀ w ∈ J, (e.start w).equivocatingIndices = [] := fun w hw => by
    rw [start w hw]
    exact Store.getForkchoiceStore_equivocatingIndices anchored
  have spread : ∀ v ∈ J, ∀ u ∈ J, ∀ i ∈ ((e.world n).state v).equivocatingIndices,
      i ∈ ((e.world k).state u).equivocatingIndices := by
    intro v hv u hu i known
    obtain ⟨m, lt, fresh, mem, moved⟩ := first_seen (empty v hv) n known
    obtain ⟨slashing, accepted, one, two, source⟩ := new_equivocator moved mem fresh
    obtain ⟨common, stateA, stateB, foundA, foundB, toA, toB, inside, keys⟩ :=
      shared v hv u hu m lt slashing _ accepted
    have ok := accepted_elsewhere pq accepted foundA foundB toA toB inside keys
    have timeLe : (e.world m).time ≤ (e.world n).time := e.monotone_time (Nat.le_of_lt lt)
    have bound : max (e.world m).time GST + Δ ≤ (e.world k).time := by omega
    have positive := sync.1
    have order : m ≤ k := by
      by_contra! wrong
      have : (e.world k).time ≤ (e.world m).time := e.monotone_time (Nat.le_of_lt wrong)
      omega
    have move : Handles config checks sources (e.world k).time ((e.world k).view u)
        ((e.world k).state u) (((e.world k).state u).addEquivocators slashing) := by
      rcases source with mem | ⟨signed, root, mem, hashed, holds, carried⟩
      · exact .attesterSlashing (sync.2.2 m k order v hv u hu _ mem bound) ok
      · refine .blockAttesterSlashing (sync.2.2 m k order v hv u hu _ mem bound) hashed
          (blocks v hv u hu root ?_) carried ok
        obtain ⟨block, found⟩ : ∃ block, ((e.world m).state v).blocks[root]? = some block :=
          Option.isSome_iff_exists.mp (by simpa using holds)
        have now := e.blocks_of_le (Nat.le_of_lt lt) found
        have : (((e.world n).state v).blocks[root]?).isSome := by rw [now]; rfl
        simpa using this
    rw [← (upToDate u hu).2 _ move]
    exact Store.mem_addEquivocators.mpr (.inr ⟨one, two⟩)
  exact fun v hv i known u hu l later =>
    e.mem_equivocatingIndices_of_le later (spread v hv u hu i known)

end EthLib.Consensus
