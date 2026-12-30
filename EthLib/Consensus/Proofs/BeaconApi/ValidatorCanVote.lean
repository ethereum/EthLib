module

public import EthLib.Consensus.Proofs.BeaconApi.ValidatorDataReachable
public import EthLib.Consensus.Proofs.CommitteeReads
public import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
public import EthLib.Consensus.Proofs.HonestSlotAggregate
public import EthLib.Consensus.Proofs.Transition.SigningContextKept
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.HonestAggregation

/-!
# Proofs: a validator on duty can vote

On mainnet from Electra before Gloas, a validator on duty gets its data and builds its vote.

Its node accepts the vote after one tick to a later slot of the same or the next epoch.

This holds within 6500 epochs of the first epoch of the chain, and before the next fork.

At any fork, the held states of such a store go through the empty slots to the current slot.
-/

@[expose] public section

namespace EthLib.Consensus

section Vote

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz Cryptography Cryptography.Bls
  Cryptography.Xmss

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-- A vote that names one committee of a state, with one bit per member, passes the check there. -/
private theorem check_of_constructed {state : BeaconState preset fork} (electra : .pectra ≤ fork)
    -- The vote `attestation` aggregates one single vote on committee `index`.
    {attestation : Attestation preset fork} {index : CommitteeIndex}
    {single : SingleAttestation fork} {count : UInt64}
    -- The aggregate is built from that single vote.
    (built : constructAggregateOfSingleAttestations config state attestation.data index [single] =
      .ok attestation)
    -- The count of committees per slot at the target epoch is `count`, above the index.
    (counted : getCommitteeCountPerSlotChecked config state attestation.data.target.epoch =
      .ok count) (below : index < count)
    -- The index of the data is valid at the fork.
    (valid : isValidDataIndex fork attestation.data.index = true) :
    -- The committee check of the state passes.
    checkAttestationCommittees config state attestation = .ok () := by
  obtain ⟨-, committee, committeeOk, seated, bits, -, -, -⟩ :=
    constructAggregateOfSingleAttestations_spec built
  have sized : attestation.aggregationBits.bits.size = committee.size := by simp [bits]
  have some : committeeSingles attestation.data index [single] ≠ [] := by
    intro none
    unfold constructAggregateOfSingleAttestations at built
    split at built
    · simp [none, throw, throwThe, MonadExceptOf.throw] at built
    · simp [throw, throwThe, MonadExceptOf.throw] at built
  obtain ⟨attesters, attestersOk⟩ := committeeAttesters_ok
    (bits := attestation.aggregationBits.bits) (committee := committee) sized
  have someAttester : attesters ≠ [] := by
    obtain ⟨one, member⟩ := List.exists_mem_of_ne_nil _ some
    obtain ⟨seat, inside, at'⟩ := Array.mem_iff_getElem.mp (seated one member)
    refine List.ne_nil_of_mem
      ((mem_committeeAttesters_iff attestersOk).mpr ⟨seat, inside, at', ?_⟩)
    simp only [bits, Nat.zero_add]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp only [inside, ↓reduceDIte, Option.getD_some, List.any_eq_true, decide_eq_true_eq]
    exact ⟨one, member, at'.symm⟩
  refine (checkAttestationCommittees_eq_ok_iff_of_electra electra).mpr ⟨?_, ?_⟩
  · unfold isValidDataIndex at valid
    by_cases gloas : .glamsterdam ≤ fork
    · simp only [gloas, ↓reduceIte, decide_eq_true_eq] at valid ⊢
      rw [UInt64.lt_iff_toNat_lt]
      have := UInt64.le_iff_toNat_le.mp (by simpa using valid)
      exact Nat.lt_succ_of_le this
    · simpa [gloas, electra] using valid
  · rw [getCommitteeIndices_constructAggregateOfSingleAttestations electra built,
      attestationCommitteesSize_cons, counted, committeeOk]
    simp only [liftAccessor, mapError_ok_bind, ensure, below, ↓reduceIte, ok_bind,
      attestersOk, attestationCommitteesSize_nil, sized, ne_eq, someAttester,
      not_false_eq_true, Nat.zero_add]

/-- The second state follows the first and keeps its committees and its signing context. -/
private structure Kept (first second : BeaconState preset fork) : Prop where
  run : RunKept first second
  signing : SigningContextKept first second

private theorem Kept.refl (state : BeaconState preset fork) : Kept state state :=
  ⟨RunKept.refl _, SigningContextKept.refl _⟩

private theorem Kept.trans {a b c : BeaconState preset fork} (one : Kept a b) (two : Kept b c) :
    Kept a c := ⟨one.run.trans two.run, one.signing.trans two.signing⟩

private theorem kept_processSlots {state after : BeaconState preset fork} {slot : Slot}
    (ok : processSlots config checks state slot = .ok after) : Kept state after :=
  ⟨runKept_processSlots ok, signingContextKept_processSlots ok⟩

/-- Slots run from a slot on follow the slots that led there. -/
private theorem lookahead_split {base first second : BeaconState preset fork} {low high : Slot}
    (le : low ≤ high) (one : lookaheadState config checks base low = .ok first)
    (two : lookaheadState config checks base high = .ok second) : Kept first second := by
  rcases lookaheadState_eq_ok_iff.mp one with ⟨below, ran⟩ | ⟨-, rfl⟩
  · rcases lookaheadState_eq_ok_iff.mp two with ⟨-, all⟩ | ⟨back, -⟩
    · by_cases same : low = high
      · subst same
        rw [ran, Except.ok.injEq] at all
        exact all ▸ Kept.refl _
      · obtain ⟨mid, midOk, rest⟩ := processSlots_split below (UInt64.lt_of_le_of_ne le same) all
        rw [ran, Except.ok.injEq] at midOk
        exact midOk ▸ kept_processSlots rest
    · exact absurd below (UInt64.not_lt.mpr (UInt64.le_trans le back))
  · rcases lookaheadState_eq_ok_iff.mp two with ⟨-, all⟩ | ⟨-, rfl⟩
    · exact kept_processSlots all
    · exact Kept.refl _

/-- The state at the start of a target epoch runs on to the state that a voter reads. -/
theorem Store.ForwardReachableWith.runAndSigningKept_target_to_duty {store : Store preset}
    -- The store is built from the anchor by the handlers.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- The anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {root : Root} {target : Checkpoint} {start slot : Slot}
    {base targetState headState state : BeaconState preset fork}
    -- The checkpoint block of `root` at the target epoch is the target root.
    (walk : store.getCheckpointBlock fork root target.epoch = .ok target.root)
    -- The target epoch starts at slot `start`, at or before the duty slot.
    (startOk : computeStartSlotAtEpoch preset target.epoch = .ok start) (le : start ≤ slot)
    -- The store holds the state `base` of the target block.
    (baseFound : store.blockStates[target.root]? = some ⟨fork, base⟩)
    -- The store holds the state `headState` of the block `root`.
    (headFound : store.blockStates[root]? = some ⟨fork, headState⟩)
    -- Slots from `base` to the start of the epoch give `targetState`.
    (atTarget : lookaheadState config checks base start = .ok targetState)
    -- Slots from `headState` to the duty slot give `state`.
    (atDuty : lookaheadState config checks headState slot = .ok state) :
    -- The duty state follows the target state and keeps its committees and signing context.
    RunKept targetState state ∧ SigningContextKept targetState state := by
  suffices kept : Kept targetState state from ⟨kept.run, kept.signing⟩
  obtain ⟨block, found⟩ := reached.reachable.known_of_blockState headFound
  by_cases early : block.slot < start
  · -- The head block is before the epoch, so it is the target block.
    have same : target.root = root := by
      simp only [Store.getCheckpointBlock, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
        Except.ok.injEq] at walk
      obtain ⟨start', startOk', reach, reachOk, rooted⟩ := walk
      rw [startOk, Except.ok.injEq] at startOk'
      subst startOk'
      rw [Store.getAncestor_of_le found (UInt64.le_of_lt early), Except.ok.injEq] at reachOk
      rw [← rooted, ← reachOk]
    rw [same, headFound] at baseFound
    simp only [Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at baseFound
    subst baseFound
    exact lookahead_split le atTarget atDuty
  · obtain ⟨boundary, boundaryOk, run⟩ := reached.relation_of_checkpointPrefix Kept
      Kept.refl (fun one two => one.trans two)
      (fun ok => ⟨runKept_stateTransition ok, signingContextKept_stateTransition ok⟩)
      (fun slots bound ok => ⟨runKept_of_processSlots_of_stateTransition slots bound ok,
        relation_of_processSlots_of_stateTransition SigningContextKept
          (fun one two => one.trans two)
          (fun ok => signingContextKept_processSlots ok)
          (fun ok => signingContextKept_processBlock ok) slots bound ok⟩)
      anchorSlot walk found startOk (UInt64.not_lt.mp early) baseFound headFound
    rw [atTarget, Except.ok.injEq] at boundaryOk
    subst boundaryOk
    refine run.trans ?_
    rcases lookaheadState_eq_ok_iff.mp atDuty with ⟨-, ran⟩ | ⟨-, rfl⟩
    · exact kept_processSlots ran
    · exact Kept.refl _

/-- The block root that the state of a vote records is the ancestor of the head at that slot. -/
theorem Store.ForwardReachableWith.getAncestor_of_lookahead_blockRoot
    -- The store is built from the anchor by the handlers.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- The anchor block is not after the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- No held block has a zero state root, so no held state hashes to zero.
    (nonzero : ∀ (root : Root) (block : ForkedBeaconBlock preset),
      store.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0)
    -- The anchor state records the header of the anchor block, before its state root is filled.
    (tied : ∃ bodyRoot, SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot ∧
      anchorState.latestBlockHeader =
        { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
          parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    {root readRoot : Root} {state advanced : BeaconState preset fork} {slot query : Slot}
    -- The store holds the state `state` of block `root`.
    (stored : store.blockStates[root]? = some ⟨fork, state⟩)
    -- Slots from it give `advanced`.
    (computed : lookaheadState config checks state slot = .ok advanced)
    -- That state records `readRoot` at slot `query`.
    (read : getBlockRootAtSlot advanced query = .ok readRoot)
    -- The slot `query` is not before the anchor state.
    (later : anchorState.slot ≤ query) :
    -- The walk from `root` back to `query` reaches `readRoot`.
    (·.root) <$> store.getAncestor fork { root, payloadStatus := .pending } query =
      .ok readRoot := by
  have reachable := reached.reachable
  obtain ⟨forked, found⟩ := reachable.known_of_blockState stored
  obtain ⟨block, rfl⟩ := reachable.block_of_fork found
  by_cases same : block = anchorBlock
  swap
  · exact reachable.lookahead_history_ancestor_of_ne_anchor anchorSlot nonzero stored
      (fun other otherFound => by
        rw [found] at otherFound
        simp only [Option.some.injEq, Forked.mk.injEq, heq_eq_eq, true_and] at otherFound
        exact otherFound ▸ same) computed read later .pending
  obtain ⟨post, postOk, anchored, -⟩ := reachable.blockStatesFromParents found
  simp only [stored, Option.some.injEq, ForkedBeaconState.mk.injEq, heq_eq_eq, true_and]
    at postOk
  subst post
  obtain rfl := anchored same
  subst same
  rcases lookaheadState_eq_ok_iff.mp computed with ⟨-, slotsOk⟩ | ⟨-, rfl⟩
  · obtain ⟨bodyRoot, bodyOk, header⟩ := tied
    have eq := getBlockRootAtSlot_processSlots_header (reachable.blockState_root found stored)
      (nonzero _ _ found) slotsOk read later
    have filled := processSlots_latestBlockHeader_of_zero (by rw [header])
      (reachable.blockState_root found stored) (nonzero _ _ found) slotsOk
    have blockHash := (BeaconBlock.hashTreeRoot_header bodyOk).trans (reachable.root found)
    rw [filled, header] at eq
    simp only [ForkedBeaconBlock.stateRoot_mk] at eq
    rw [blockHash, Except.ok.injEq] at eq
    rw [Store.getAncestor_of_le found (UInt64.le_trans anchorSlot later)]
    simp only [Functor.map, Except.map, eq]
  · exact reachable.blockState_history_ancestor anchorSlot nonzero stored read later .pending

/-- One member of a committee can sign and build its vote, which passes every check there. -/
private theorem vote_built {state : BeaconState preset fork}
    -- The fork is Electra or later, before PQ.
    (electra : .pectra ≤ fork) (beforePq : fork < .pq) {data : AttestationData}
    {index : CommitteeIndex}
    {committee : Array ValidatorIndex} {v : ValidatorIndex} {key : Signatures.SecretKey}
    {validator : Validator}
    -- The committee `committee` sits at index `index` in the slot of the data.
    (committeeOk : getBeaconCommittee config state data.slot index = .ok committee)
    -- The validator `v` sits in it, and the committee fits an attestation.
    (member : v ∈ committee) (fits : committee.size ≤ maxAttesters preset fork)
    -- The index is below the largest number of committees of a slot.
    (inside : index < maxCommitteesPerSlot preset fork)
    -- The registry holds the validator at `v`.
    (validatorOk : getValidator state v = .ok validator)
    -- The registry holds the public key of the secret key.
    (registry : validator.pubkey = Signatures.skToPk key)
    -- The signature of the data is not the point at infinity.
    (apart : ∀ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
      computeSigningRoot data domain = .ok root → Signatures.Apart [key] (bytesOfVector root))
    (prover : XMSSProver) (xmssKey : Since .pq fork Bytes32) (leaf : Since .pq fork UInt64) :
    -- The single vote of `v` is built.
    ∃ single attestation,
      constructSingleAttestation config state prover data index v (fun _ => key) xmssKey leaf =
        .ok single ∧
      -- The aggregate of that one vote is built on the same data.
      constructAggregateOfSingleAttestations config state data index [single] =
        .ok attestation ∧ attestation.data = data ∧
      -- Its indexed form passes the signature check.
      ∃ indexed, getIndexedAttestation config state attestation (.absent beforePq) =
        .ok indexed ∧ isValidIndexedAttestation config .bls state indexed = .ok true := by
  obtain ⟨domain, domained⟩ :=
    getDomain_total config state DOMAIN_BEACON_ATTESTER (some data.target.epoch)
  obtain ⟨root, rooted⟩ :=
    computeSigningRoot_total data (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  -- The key signs the signing root, and its signature alone is not the point at infinity.
  obtain ⟨signature, signs⟩ := Signatures.sign_ok key (bytesOfVector root)
  obtain ⟨joint, joined⟩ := Signatures.aggregate_sign_exists_ok (keys := [key])
    (signatures := [signature]) (.cons signs .nil) (List.cons_ne_nil _ _)
  have finite : joint ≠ Signatures.G2_POINT_AT_INFINITY := fun infinity =>
    apart domain root domained rooted [signature] (.cons signs .nil) (infinity ▸ joined)
  have signed : getAttestationSignature config state data key = .ok signature := by
    rw [getAttestationSignature, signAtEpoch, domained, mapError_ok_bind, rooted,
      mapError_ok_bind, signs]
    rfl
  obtain ⟨single, made⟩ := constructSingleAttestation_exists_ok (prover := prover)
    (xmssKey := xmssKey) (leafIndex := leaf) (committeeIndex := index) (index := v) beforePq signed
  obtain ⟨attester, sameData, sameIndex, signature', -⟩ := constructSingleAttestation_spec made
  have singles : committeeSingles data index [single] = [single] := by
    simp [committeeSingles, sameData, sameIndex]
  have sameSignature : single.signature beforePq = signature := by
    have := (signature' beforePq).symm.trans signed
    rwa [Except.ok.injEq] at this
  obtain ⟨attestation, built⟩ : ∃ attestation : Attestation preset fork,
      constructAggregateOfSingleAttestations config state data index [single] =
        .ok attestation := by
    cases failed : constructAggregateOfSingleAttestations config state data index [single] with
    | ok attestation => exact ⟨attestation, rfl⟩
    | error fault =>
    exfalso
    have failed := Exists.intro (p := fun fault => constructAggregateOfSingleAttestations config
      state data index [single] = .error fault) fault failed
    rcases exists_constructAggregateOfSingleAttestations_eq_error_iff.mp failed with
      outside | empty | ⟨error, failedCommittee⟩ | ⟨other, otherOk, fault⟩
    · exact absurd inside (UInt64.not_lt.mpr outside)
    · simp [singles] at empty
    · rw [committeeOk] at failedCommittee
      cases failedCommittee
    rw [committeeOk, Except.ok.injEq] at otherOk
    subst otherOk
    rw [singles] at fault
    rcases fault with ⟨one, oneIn, outside⟩ | above | ⟨_, error, failedAggregate⟩ | ⟨_, infinity⟩
    · rw [List.mem_singleton] at oneIn
      subst oneIn
      exact outside (attester ▸ member)
    · exact Nat.not_le_of_lt above fits
    · simp only [List.map_cons, List.map_nil, sameSignature, joined] at failedAggregate
      cases failedAggregate
    · simp only [List.map_cons, List.map_nil, sameSignature, joined, Except.ok.injEq] at infinity
      exact finite infinity
  obtain ⟨-, _, _, _, _, dataEq, _, -⟩ := constructAggregateOfSingleAttestations_spec built
  refine ⟨single, attestation, made, built, dataEq, ?_⟩
  -- The aggregate names the validator alone, whose key the registry holds.
  have never : ∀ pq : .pq ≤ fork, False := fun pq => Nat.not_lt_of_le pq beforePq
  exact (isValidIndexedAttestation_constructAggregateOfSingleAttestations (signers := [v])
    (key := fun _ => key) (prover := prover) (xmssKey := fun _ => xmssKey)
    (leafIndex := fun _ => leaf) (aggregator := .zero) (checks := .rejectAll)
    (proof := .absent beforePq) electra (by rw [singles]; exact .cons made .nil)
    (fun _ => List.nodup_singleton v)
    (fun _ index member => by
      obtain rfl := List.mem_singleton.mp member
      exact ⟨validator, validatorOk, registry⟩)
    (fun _ => by simpa using key.property) (fun pq => (never pq).elim)
    (fun pq => (never pq).elim) built (fun pq => (never pq).elim)).1 beforePq

private theorem lookaheadState_slot_le {checks : SignatureChecks}
    {base state : BeaconState preset fork}
    {first current : Slot} (baseLe : base.slot ≤ current) (firstLe : first ≤ current)
    (ok : lookaheadState config checks base first = .ok state) : state.slot ≤ current := by
  rcases lookaheadState_eq_ok_iff.mp ok with ⟨-, ran⟩ | ⟨-, rfl⟩
  · exact (processSlots_slot ran).2 ▸ firstLe
  · exact baseLe

/-- From Electra before PQ, with a head and slot advances, an attester's vote is accepted. -/
theorem Store.ForwardReachableWith.vote_accepted_of_head
    -- The fork is Electra or later, before PQ.
    (electra : .pectra ≤ fork) (beforePq : fork < .pq)
    -- The store is built from the anchor by the handlers, with the BLS checks.
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block starts an epoch.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The anchor state records the header of the anchor block, before its state root is filled.
    (tied : ∃ bodyRoot, SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot ∧
      anchorState.latestBlockHeader =
        { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
          parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    -- No held block has a zero state root.
    (nonzero : ∀ (root : Root) (block : ForkedBeaconBlock preset),
      store.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0)
    -- A slot lasts a positive time.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The current slot of the store is `current`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- The current slot is before the next fork.
    (window : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- An epoch has a slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    -- The buffer of block roots covers an epoch.
    (covered : preset.SLOTS_PER_EPOCH ≤ preset.SLOTS_PER_HISTORICAL_ROOT)
    -- The current slot plus that buffer fits in 64 bits.
    (fitsRoots : current.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The seed lookahead fits in the buffer of random mixes.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- A held state advanced to the current slot reads its committee count, at most the cap.
    (counts : ∀ (root : Root) (base state : BeaconState preset fork) epoch,
      store.blockStates[root]? = some ⟨fork, base⟩ →
      lookaheadState config .bls base current = .ok state →
      getCommitteeCountPerSlotChecked config state epoch =
        .ok (getCommitteeCountPerSlot config state epoch) ∧
      getCommitteeCountPerSlot config state epoch ≤ maxCommitteesPerSlot preset fork)
    -- Each held state goes through the empty slots to each later slot up to the current one.
    (advance : ∀ (root : Root) (state : BeaconState preset fork) (slot : Slot),
      store.blockStates[root]? = some ⟨fork, state⟩ → state.slot < slot → slot ≤ current →
        ∃ after, processSlots config .bls state slot = .ok after)
    -- The store has the head `head`.
    {head : ForkChoiceNode} (headOk : store.getHead config fork = .ok head) :
    -- There are a head block, its state, and that state at the current slot.
    ∃ (headBlock : ForkedBeaconBlock preset) (headState state : BeaconState preset fork),
      store.blocks[head.root]? = some headBlock ∧
      -- The store holds the state of the head.
      store.blockState fork head.root = .ok headState ∧
      -- That state goes to the current slot.
      lookaheadState config .bls headState current = .ok state ∧
      -- Each validator assigned to the current slot then gets its data and builds its vote.
      ∀ (v : ValidatorIndex) (committee : Array ValidatorIndex) (index : CommitteeIndex)
        (validator : Validator) (key : Signatures.SecretKey),
        getCommitteeAssignment config state (computeEpochAtSlot preset current) v =
          .ok (some { committee, committeeIndex := index, slot := current }) →
        -- The committee fits an attestation.
        committee.size ≤ maxAttesters preset fork →
        -- The registry holds the validator, with the public key of the secret key.
        getValidator state v = .ok validator → validator.pubkey = Signatures.skToPk key →
        -- Then the data of its vote exists.
        ∃ data, getAttestationData state head.root headBlock.slot index head.payloadStatus =
            .ok data ∧
          -- If the signature of the data is not the point at infinity, the vote is built.
          ((∀ domain root,
            getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
            computeSigningRoot data domain = .ok root →
              Signatures.Apart [key] (bytesOfVector root)) →
          ∀ (prover : XMSSProver) (xmssKey : Since .pq fork Bytes32)
            (leaf : Since .pq fork UInt64),
          -- It signs and builds its vote in that state, as the honest validator guide says.
          ∃ single attestation,
            constructSingleAttestation config state prover data index v (fun _ => key) xmssKey
              leaf = .ok single ∧
            constructAggregateOfSingleAttestations config state data index [single] =
              .ok attestation ∧ attestation.data = data ∧
            -- After a tick to a later slot of this epoch or the next, its node accepts the vote.
            ∀ (time : UInt64) (next : Store preset) (later : Slot),
              store.onTick config time = .ok next → next.getCurrentSlot config = .ok later →
              current < later →
              (computeEpochAtSlot preset later).toNat ≤
                (computeEpochAtSlot preset current).toNat + 1 →
              ∃ after, next.onAttestation config .bls attestation .wire = .ok after) := by
  have reachable := reached.reachable
  have anchorLe := UInt64.le_of_eq anchorSlot
  obtain ⟨current', currentOk', blocksLe, statesLe⟩ :=
    reached.forwardReachable.slots_le_current slots anchorLe
  obtain rfl : current = current' := Except.ok.inj (currentOk.symm.trans currentOk')
  -- The head has a state, which goes through the empty slots to the current slot.
  obtain ⟨headState, headFound⟩ := reachable.blockState_of_getHead headOk
  have headStateOk : store.blockState fork head.root = .ok headState :=
    Store.blockState_ok_iff.mpr headFound
  obtain ⟨headBlock, blockFound⟩ := Store.getHead_known headOk
  have lookahead : ∀ (root : Root) (base : BeaconState preset fork) (slot : Slot),
      store.blockStates[root]? = some ⟨fork, base⟩ → slot ≤ current →
        ∃ after, lookaheadState config .bls base slot = .ok after := by
    intro root base slot held le
    by_cases lt : base.slot < slot
    · obtain ⟨after, ok⟩ := advance root base slot held lt le
      exact ⟨after, lookaheadState_eq_ok_iff.mpr (.inl ⟨lt, ok⟩)⟩
    · exact ⟨base, lookaheadState_eq_ok_iff.mpr (.inr ⟨UInt64.not_lt.mp lt, rfl⟩)⟩
  obtain ⟨state, stateOk⟩ := lookahead _ _ _ headFound (UInt64.le_refl _)
  have stateSlot := lookaheadState_slot (statesLe _ _ headFound) stateOk
  have counted := counts _ _ _ (computeEpochAtSlot preset current) headFound stateOk
  refine ⟨headBlock, headState, state, blockFound, headStateOk, stateOk, ?_⟩
  intro v committee index validator key assigned fits validatorOk registry
  obtain ⟨-, below, committeeOk, member⟩ := getCommitteeAssignment_sound assigned
  -- The vote data exists: its failing case needs Gloas and a pending head, which never occurs.
  obtain ⟨data, dataOk⟩ := (exists_getAttestationData_eq_ok_iff (state := state)
    (headRoot := head.root) (headSlot := headBlock.slot) (committeeIndex := index)
    (payloadStatus := head.payloadStatus) positive covered (by rw [stateSlot]; exact fitsRoots)).mpr
      (fun bad => Store.getHead_ne_pending bad.1 headOk bad.2.2)
  obtain ⟨indexOk, rootOk, slotEq, rootEq, -, epochEq⟩ := getAttestationData_eq_ok_iff.mp dataOk
  have epochNow : data.target.epoch = computeEpochAtSlot preset current := by
    rw [epochEq, getCurrentEpoch, stateSlot]
  have inSlot : data.slot = current := slotEq.trans stateSlot
  refine ⟨data, dataOk, fun apart prover xmssKey leaf => ?_⟩
  obtain ⟨single, attestation, made, built, sameData, indexed, indexedOk, validOk⟩ :=
    vote_built electra beforePq (inSlot ▸ committeeOk) member fits
      (UInt64.lt_of_lt_of_le below counted.2) validatorOk registry apart prover
      xmssKey leaf
  refine ⟨single, attestation, made, built, sameData, ?_⟩
  intro time next later ticked laterOk after near
  subst sameData
  -- The vote passes the checks in the state of the duty.
  have passed := check_of_constructed electra built (epochNow ▸ counted.1)
    below (isValidDataIndex_of_attestationDataIndex electra indexOk)
  -- Its target is the block of the head's chain at the start of the epoch.
  obtain ⟨start, startOk⟩ : ∃ start,
      computeStartSlotAtEpoch preset attestation.data.target.epoch = .ok start := by
    rw [epochNow]
    exact ⟨_, computeStartSlotAtEpoch_computeEpochAtSlot current⟩
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have startLe : start ≤ current := by
    rw [UInt64.le_iff_toNat_le, startNat, epochNow, computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_mul_le_self _ _
  have walk : store.getCheckpointBlock fork head.root attestation.data.target.epoch =
      .ok attestation.data.target.root := by
    obtain ⟨head', headOk', walk⟩ := Models.Network.HonestVoteData.target_read_of_history
      reachable anchorSlot (.inl boundary)
      ⟨head, headBlock, headState, state, headOk, blockFound, headStateOk, stateOk, dataOk⟩
      fun _ _ stored advanced read later =>
        reached.getAncestor_of_lookahead_blockRoot anchorLe nonzero tied stored advanced read later
    obtain rfl : head = head' := Except.ok.inj (headOk.symm.trans headOk')
    exact walk
  -- The state of the target exists, and the state of the duty follows it.
  obtain ⟨_, targetBlock, _, targetKnown, _, _⟩ := Store.isAncestor_of_getCheckpointBlock walk
  obtain ⟨targetValue, rfl⟩ := reachable.block_of_fork targetKnown
  obtain ⟨base, baseFound, -, -⟩ := reachable.blockStatesFromParents targetKnown
  obtain ⟨targetState, targetOk⟩ := lookahead _ _ _ baseFound startLe
  have kept := reached.runAndSigningKept_target_to_duty anchorLe walk startOk startLe baseFound
    headFound targetOk stateOk
  have startEpochLe : (computeEpochAtSlot preset current).toNat ≤
      (getCurrentEpoch targetState).toNat := by
    have startLe' : start ≤ targetState.slot := by
      rcases lookaheadState_eq_ok_iff.mp targetOk with ⟨-, ran⟩ | ⟨le, rfl⟩
      · exact (processSlots_slot ran).2 ▸ UInt64.le_refl _
      · exact le
    rw [epochNow] at startOk
    rw [← computeEpochAtSlot_computeStartSlotAtEpoch positive startOk, getCurrentEpoch_toNat]
    exact epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp startLe')
  have epochState : getCurrentEpoch state = computeEpochAtSlot preset current := by
    rw [getCurrentEpoch, stateSlot]
  have targetEpochLe : (getCurrentEpoch targetState).toNat ≤
      (computeEpochAtSlot preset current).toNat := by
    have le := epoch_le_of_slot_le (preset := preset) _ _
      (UInt64.le_iff_toNat_le.mp ((lookaheadState_slot_le (statesLe _ _ baseFound) startLe
        targetOk)))
    rw [getCurrentEpoch_toNat]
    simpa [computeEpochAtSlot, UInt64.toNat_div] using le
  -- So the vote passes the same checks in the state of the target.
  have final : (computeEpochAtSlot preset attestation.data.slot).toNat ≤
      (getCurrentEpoch targetState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat := by
    rw [inSlot]
    omega
  have fixed : computeEpochAtSlot preset attestation.data.slot ≤
      activityFixedEpoch targetState := by
    rw [inSlot]
    exact UInt64.le_trans (UInt64.le_iff_toNat_le.mpr startEpochLe)
      (getCurrentEpoch_le_activityFixedEpoch targetState)
  have dutyRing : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
    rw [inSlot, epochState]
    omega
  have targetRing : (getCurrentEpoch targetState).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 <
      (computeEpochAtSlot preset attestation.data.slot).toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat := by
    rw [inSlot]
    omega
  obtain ⟨targetPassed, targetIndexed, targetIndexedOk, targetValid⟩ :=
    RunKept.attestationChecks electra beforePq (common := targetState) (one := state)
      (other := targetState) (attestation := attestation) kept.1 (RunKept.refl _)
      kept.2 (SigningContextKept.refl _) final fixed dutyRing targetRing
      (by rw [inSlot, epochNow]) passed ⟨indexed, indexedOk, validOk⟩
  -- The later store holds the same blocks and states, so it computes that target state.
  obtain ⟨-, -, blocksEq, statesEq⟩ := Store.onTick_frame ticked
  have checkpointsEq := (Store.onTick_checkpointStates_latestMessages ticked).1
  have startBefore : ∀ next ∈ config.nextConsensusFork fork,
      start.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat := fun next scheduled =>
    (UInt64.le_iff_toNat_le.mp startLe).trans_lt (window next scheduled)
  have computed : store.forkedBlockStateAtEpoch config .bls attestation.data.target.root
      attestation.data.target.epoch = .ok ⟨fork, targetState⟩ :=
    Store.forkedBlockStateAtEpoch_of_lookaheadState baseFound startOk startBefore targetOk
  have computedNext : next.computeCheckpointState config .bls attestation.data.target =
      .ok ⟨fork, targetState⟩ :=
    Store.forkedBlockStateAtEpoch_of_lookaheadState (statesEq ▸ baseFound) startOk startBefore
      targetOk
  obtain ⟨stored, readState, storing, reading⟩ :=
    EthLib.Consensus.Models.Network.Store.exists_storeTargetCheckpointState computedNext
  obtain rfl : readState = ⟨fork, targetState⟩ := by
    have storing' := storing
    unfold Store.storeTargetCheckpointState at storing'
    split at storing'
    · simp only [pure, Except.pure, Except.ok.injEq] at storing'
      subst storing'
      obtain ⟨_, rfl, ok⟩ := reached.checkpointStatesAdvanced
        (checkpointsEq ▸ Store.checkpointState_ok_iff.mp reading)
      exact Except.ok.inj (ok.symm.trans computed)
    · rw [computedNext, ok_bind] at storing'
      simp only [pure, Except.pure, Except.ok.injEq] at storing'
      subst storing'
      have := Store.checkpointState_ok_iff.mp reading
      simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at this
      exact this.symm
  have blocksKept : ∀ {root : Root} {block : ForkedBeaconBlock preset},
      store.blocks[root]? = some block → next.blocks[root]? = some block :=
    fun found => blocksEq ▸ found
  have afterNat := UInt64.lt_iff_toNat_lt.mp after
  have recent : attestation.data.target.epoch = computeEpochAtSlot preset later ∨
      attestation.data.target.epoch = saturatingSub (computeEpochAtSlot preset later) 1 := by
    rw [epochNow]
    have low : (computeEpochAtSlot preset current).toNat ≤
        (computeEpochAtSlot preset later).toNat := by
      simp only [computeEpochAtSlot, UInt64.toNat_div]
      exact Nat.div_le_div_right (by omega)
    by_cases same : (computeEpochAtSlot preset later).toNat =
        (computeEpochAtSlot preset current).toNat
    · exact .inl (UInt64.toNat_inj.mp same.symm)
    · refine .inr (UInt64.toNat_inj.mp ?_)
      rw [toNat_saturatingSub, UInt64.toNat_one]
      omega
  -- From Gloas the index of the vote says whether the store has the payload of the head.
  have payload : .glamsterdam ≤ fork →
      next.validatePayloadVote attestation headBlock = .ok () := by
    intro gloas
    have kept : next.isPayloadVerified head.root = store.isPayloadVerified head.root := by
      unfold Store.isPayloadVerified
      rw [Store.onTick_payloads ticked]
    rw [Store.validatePayloadVote_ok_iff, rootEq, kept, inSlot]
    by_cases same : headBlock.slot = current
    · have zero := eq_zero_of_attestationDataIndex_of_eq electra indexOk
        (same.trans stateSlot.symm)
      exact ⟨.inl zero, fun _ => zero, fun one => absurd (zero.symm.trans one) (by decide)⟩
    · have other : headBlock.slot ≠ state.slot := fun eq => same (eq.trans stateSlot)
      cases status : head.payloadStatus with
      | pending => exact absurd status (Store.getHead_ne_pending gloas headOk)
      | empty =>
        rw [status, attestationDataIndex_of_glamsterdam_of_ne gloas other] at indexOk
        have zero : attestation.data.index = 0 := (Except.ok.inj indexOk).symm
        exact ⟨.inl zero, fun eq => absurd eq same,
          fun one => absurd (zero.symm.trans one) (by decide)⟩
      | full =>
        rw [status, attestationDataIndex_of_glamsterdam_of_ne gloas other] at indexOk
        have one : attestation.data.index = 1 := (Except.ok.inj indexOk).symm
        exact ⟨.inr one, fun eq => absurd eq same,
          fun _ => Store.isPayloadVerified_of_getHead gloas headOk status⟩
  have validated : next.validateOnAttestation config attestation false = .ok () := by
    refine Models.Network.validateOnAttestation_of_facts laterOk recent ?_ (blocksKept targetKnown)
      (voted := headBlock) ?_ ?_ payload ?_ ?_
    · rw [inSlot, epochNow]
    · rw [rootEq]
      exact blocksKept blockFound
    · rw [inSlot]
      exact blocksLe _ _ blockFound
    · rw [rootEq]
      exact Store.getCheckpointBlock_of_blocks blocksKept walk
    · rw [inSlot]
      exact after
  refine ⟨stored.updateLatestMessages targetIndexed.attestingIndices.data.toList attestation, ?_⟩
  unfold Store.onAttestation
  have wire : (AttestationSource.wire : AttestationSource fork).isFromBlock = false := rfl
  have shuffled : next.validateBlockShuffling attestation .wire = .ok () := by
    simp [Store.validateBlockShuffling, pure, Except.pure]
  rw [wire, validated, ok_bind, shuffled, ok_bind, storing, ok_bind, reading, ok_bind]
  simp only [targetPassed, beforePq, ↓reduceDIte, targetIndexedOk, targetValid, Except.mapError,
    bind, Except.bind, pure, Except.pure, ↓reduceIte]

end Vote

section Store

open EthLib EthLib.Consensus EthLib.Base EthLib.Base.Uint64 EthLib.Consensus.Models

/-!
## The empty slots succeed on the states of a store

The states that a store holds are the ends of chains of blocks from its anchor state.

So the bounds of a chain hold at each of them, and the slots up to the current slot succeed.
-/

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-! ## The chain of a held state -/

/-- A held state is reached from the anchor state by a chain of blocks. -/
theorem Store.ForwardReachableWith.chain_of_held {limits : BlockLimits}
    -- The store is built from the anchor by the handlers, with the BLS checks.
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- A slot lasts a positive time, and the anchor block is not after the anchor state.
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The fork is a consensus fork, and the current slot is `current`.
    (consensus : fork.consensus = fork) {current : Slot}
    -- The store reads its current slot.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- The current slot is before the next fork.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Each held block after the anchor is within the limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock preset fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock →
        BlockBounded limits block.body)
    -- On the empty slots after a held state, the signers hold at most the active balance.
    (signers : ∀ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        SignersAtEnds config .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    {root : Root} {state : BeaconState preset fork}
    -- The store holds the state `state`.
    (held : store.blockStates[root]? = some ⟨fork, state⟩) :
    -- A chain of blocks within the limits takes the anchor state to it.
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
    (bounded _ _ found other) ?_ (.of_before early ?_) ?_⟩
  · intro steps below
    exact signers _ _ parentHeld steps (by dsimp only at below ⊢; omega)
  · dsimp only
    omega
  · rw [stateTransitionAcross_of_before consensus fun next scheduled =>
      stateLe.trans_lt (early next scheduled)]
    exact transitioned

/-- A state that keeps the facts of a chain has its effective balances within the budget. -/
theorem ChainHolds.effectiveBalanceSum_le {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {state : BeaconState preset fork}
    -- The chain bounds hold for `epochs` epochs from the start, under the balance `budget`.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The state keeps the facts of a chain from `startEpoch`.
    (holds : ChainHolds config start step budget startEpoch blocks state)
    -- The epoch of the state is at most `epochs` epochs after `startEpoch`.
    (within : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs) :
    -- The sum of the effective balances is at most the budget.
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
  exact holds.bounded.size_le.trans (holds.run conditions within).load.1

/-- The one consensus fork before Altair is Phase 0. -/
private theorem phase0_of_lt_altair : ∀ fork : Fork, fork.consensus = fork → fork < .altair →
    fork = .phase0 := by
  intro fork
  cases fork <;> decide

/-! ## The answer on mainnet -/

variable {fork : Fork} {anchorState : BeaconState Preset.mainnet fork}
  {anchorBlock : BeaconBlock Preset.mainnet fork} {store : Store Preset.mainnet}

/-- On mainnet, held states go through the empty slots to the current slot.

Each held state, and each state that those slots give, has its registry within the limit.

So does the justified state, whose effective balances sum to at most `2^57` Gwei. -/
theorem Store.ForwardReachableWith.heldStates_fit_and_advance_mainnet
    -- The fork is a consensus fork.
    (consensus : fork.consensus = fork)
    -- The handlers build the store from the anchor with the BLS checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The first epoch of the chain is at most 2^40.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    -- The anchor state keeps the facts of a chain, with the mainnet start, step and budget.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- The current slot of the store is `current`.
    {current : Slot} (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- The current slot is before the next fork.
    (early : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- The current epoch is at most 6500 epochs after the first epoch.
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
    -- On the same slots, each state from Gloas on the way is sized, so it has a root.
    (sized : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        StatesSized Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    -- The store holds the state of its justified checkpoint.
    {justified : BeaconState Preset.mainnet fork}
    -- The store holds that state at the fork.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, justified⟩) :
    -- Each held state has its registry within the limit.
    HeldRegistriesWithinLimit store fork ∧
      -- The effective balances of the justified state sum to at most `2^57` Gwei.
      effectiveBalanceSum justified ≤ 2 ^ 57 ∧
      -- The justified state has its registry within the limit.
      justified.RegistryWithinLimit ∧
      -- Each held state goes through the empty slots to each later slot up to the current one.
      (∀ (root : Root) (state : BeaconState Preset.mainnet fork) (slot : Slot),
        store.blockStates[root]? = some ⟨fork, state⟩ → state.slot < slot → slot ≤ current →
          ∃ after, processSlots Config.mainnet .bls state slot = .ok after) ∧
      -- Each state that those slots give has its registry within the limit.
      ∀ (root : Root) (state after : BeaconState Preset.mainnet fork) (slot : Slot),
        store.blockStates[root]? = some ⟨fork, state⟩ → state.slot < slot → slot ≤ current →
          processSlots Config.mainnet .bls state slot = .ok after → after.RegistryWithinLimit := by
  have forward := reached.forwardReachable
  have slots : 0 < Config.mainnet.SLOT_DURATION_MS := by decide
  -- Each held state ends a chain of blocks from the anchor state.
  have chains : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ → ∃ count spent,
        ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩ count spent
          ⟨fork, state⟩ ∧ spent ≤ BlockStep.mainnet.allowance := by
    intro root state held
    obtain ⟨count, spent, chain⟩ := reached.chain_of_held slots anchorSlot consensus currentOk
      early bounded signers held
    exact ⟨count, spent, chain, allowance _ _ held _ _ chain⟩
  -- So each slot advance from it succeeds and keeps the balance and registry bounds.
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
        -- Phase 0 ends at the Altair epoch, 74240, below the limit on epochs before Altair.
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
      have afterWithin : value.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
          startEpoch + 6500 := by
        rw [(processSlots_slot slotsOk).2]
        exact slotWithin
      exact ⟨value, rfl,
        kept.effectiveBalanceSum_le ((chainConditions_mainnet started).spend spentLe) afterWithin,
        registered_within ((chainConditions_mainnet started).spend spentLe) kept
        afterWithin⟩
  obtain ⟨current', currentOk', -, statesLe⟩ := forward.slots_le_current slots anchorSlot
  obtain rfl : current = current' := Except.ok.inj (currentOk.symm.trans currentOk')
  have epochOk : store.getCurrentStoreEpoch Config.mainnet =
      .ok (computeEpochAtSlot Preset.mainnet current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  -- Each held state has its balances within the budget and its registry within the limit.
  have keeps : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        effectiveBalanceSum state ≤ 2 ^ 57 ∧ state.RegistryWithinLimit := by
    intro root state held
    obtain ⟨count, spent, chain, spentLe⟩ := chains _ _ held
    have heldWithin := (Nat.div_le_div_right (c := Preset.mainnet.SLOTS_PER_EPOCH.toNat)
      (UInt64.le_iff_toNat_le.mp (statesLe _ _ held))).trans within
    have kept := ChainHolds.of_chainReaches (chainConditions_mainnet started) (Nat.le_refl _)
      (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide) holds chain
      spentLe heldWithin
    exact ⟨kept.effectiveBalanceSum_le ((chainConditions_mainnet started).spend spentLe) heldWithin,
      registered_within ((chainConditions_mainnet started).spend spentLe) kept heldWithin⟩
  -- The justified state is a held state, or such a state after empty slots.
  obtain ⟨base, start, baseHeld, startOk, fromBase⟩ :=
    reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp justifiedHeld)
  have justifiedFits : effectiveBalanceSum justified ≤ 2 ^ 57 ∧ justified.RegistryWithinLimit := by
    rcases fromBase with ⟨-, rfl⟩ | ⟨later, _, rfl, slotsOk⟩
    · exact keeps _ _ baseHeld
    · have startLe : start ≤ current := by
        have epochLe := UInt64.le_iff_toNat_le.mp
          (forward.justified_epoch_le_current holds.invariant slots anchorSlot epochOk).1
        rw [UInt64.le_iff_toNat_le, (computeStartSlotAtEpoch_ok_iff.mp startOk).2]
        refine (Nat.mul_le_mul_right _ epochLe).trans ?_
        simp only [computeEpochAtSlot, UInt64.toNat_div]
        exact Nat.div_mul_le_self _ _
      obtain ⟨after, computed, fits⟩ := advance _ _ _ baseHeld later startLe
      rw [slotsOk] at computed
      cases computed
      exact fits
  exact ⟨fun root state held => (keeps root state held).2, justifiedFits.1, justifiedFits.2,
    fun root state slot held later le => (advance root state slot held later le).imp
      fun _ both => both.1, fun root state after slot held later le slotsOk => by
    obtain ⟨other, otherOk, -, fits⟩ := advance root state slot held later le
    rw [slotsOk, Except.ok.injEq] at otherOk
    exact otherOk ▸ fits⟩

/-- On mainnet before Gloas, held states go through the empty slots and the store has a head. -/
theorem Store.ForwardReachableWith.heldStates_advance_and_head_mainnet
    -- The fork is a consensus fork before Gloas.
    (before : fork < .glamsterdam) (consensus : fork.consensus = fork)
    -- The handlers build the store from the anchor with the BLS checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor block starts an epoch.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The first epoch of the chain is at most 2^40.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    -- The anchor state keeps the facts of a chain, with the mainnet start, step and budget.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- The current slot of the store is `current`.
    {current : Slot} (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- The current slot is before the next fork.
    (early : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- The current epoch is at most 6500 epochs after the first epoch.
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
    -- The store holds the state of its justified checkpoint.
    {justified : BeaconState Preset.mainnet fork}
    -- The store holds that state at the fork.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, justified⟩) :
    -- Each held state goes through the empty slots to each later slot up to the current one.
    (∀ (root : Root) (state : BeaconState Preset.mainnet fork) (slot : Slot),
      store.blockStates[root]? = some ⟨fork, state⟩ → state.slot < slot → slot ≤ current →
        ∃ after, processSlots Config.mainnet .bls state slot = .ok after) ∧
      -- The store has a head.
      ∃ head, store.getHead Config.mainnet fork = .ok head := by
  have forward := reached.forwardReachable
  -- Before Gloas, the states on the way stay at the fork, so none is from Gloas.
  have sized : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        StatesSized Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat) :=
    fun _ _ _ steps below _ nextOk gloas => absurd gloas (by
      rw [advanceSlotsAcross_fork_of_before early steps (by omega) nextOk]
      exact Nat.not_le_of_lt before)
  obtain ⟨-, light, -, advance, -⟩ :=
    reached.heldStates_fit_and_advance_mainnet consensus anchorSlot
    started holds currentOk early within bounded allowance signers draws sized justifiedHeld
  -- The viable nodes are computed and the justified stake is small, so the head exists.
  obtain ⟨base, start, baseHeld, -, -⟩ :=
    reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp justifiedHeld)
  obtain ⟨nodes, tree⟩ := forward.getFilteredNodeTree_exists holds.invariant (by decide)
    anchorSlot boundary unknown (by decide) (forward.reachable.known_of_blockState baseHeld)
  obtain ⟨head, found⟩ := Store.getHead_exists before forward anchorSlot unknown (by decide)
    Config.proposerScoreFits_mainnet tree justifiedHeld
    ((Store.headWeightAtMost_of_effectiveBalanceSum_le store light _
      fun _ member => .inl member).trans (by decide))
  exact ⟨advance, head, found⟩

end Store

section Main

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz Cryptography Cryptography.Bls
  Cryptography.Xmss

variable {fork : Fork} {store : Store Preset.mainnet}
  {anchorState : BeaconState Preset.mainnet fork} {anchorBlock : BeaconBlock Preset.mainnet fork}

/-- On mainnet from Electra before Gloas, a validator on duty can vote.

The head and the data of the vote exist, and a key whose public key is registered builds it.

Its signature of the data must not be the point at infinity.

After one tick to a later slot of the same or the next epoch, the node accepts it. -/
theorem Store.ForwardReachableWith.validator_can_vote_mainnet
    -- The fork is Electra or Fulu.
    (electra : .pectra ≤ fork) (before : fork < .glamsterdam) (consensus : fork.consensus = fork)
    -- The handlers build the store from the anchor with the BLS checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor block is at the slot of its state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block starts an epoch.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The first epoch of the chain is at most 2^40.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    -- The anchor state keeps the facts of a chain, with the mainnet start, step and budget.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- The current slot of the store is `current`.
    {current : Slot} (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- The current slot is before the next fork.
    (early : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- The current epoch is at most 6500 epochs after the first epoch.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    -- Each held block after the anchor is within the mainnet limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock Preset.mainnet fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock →
        BlockBounded BlockLimits.mainnet block.body)
    -- For each held state, with the empty slots after it up to the current slot:
    (states : ∀ (root : Root) (state : BeaconState Preset.mainnet fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        -- The blocks of the chain to the state spend at most the mainnet allowance.
        (∀ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨fork, anchorState⟩
          count spent ⟨fork, state⟩ → spent ≤ BlockStep.mainnet.allowance) ∧
        -- On those slots, the signers hold at most the active balance.
        SignersAtEnds Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat) ∧
        -- On those slots, the random draws of the epoch transitions end.
        DrawsEnd Config.mainnet .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    -- The store holds the state of its justified checkpoint.
    {justified : BeaconState Preset.mainnet fork}
    -- The store holds that state at the fork.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, justified⟩)
    -- The anchor state records the header of the anchor block, with a zero state root.
    (tied : ∃ bodyRoot, SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot ∧
      anchorState.latestBlockHeader =
        { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
          parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    -- No held block has a zero state root.
    (nonzero : ∀ (root : Root) (block : ForkedBeaconBlock Preset.mainnet),
      store.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0) :
    -- There are a head, its block, its state, and that state at the current slot.
    ∃ (head : ForkChoiceNode) (headBlock : ForkedBeaconBlock Preset.mainnet)
      (headState state : BeaconState Preset.mainnet fork),
      -- The store has a head, and the state of the head goes to the current slot.
      store.getHead Config.mainnet fork = .ok head ∧
      store.blocks[head.root]? = some headBlock ∧
      store.blockState fork head.root = .ok headState ∧
      lookaheadState Config.mainnet .bls headState current = .ok state ∧
      -- Take any validator whose committee attests in the current slot.
      ∀ (v : ValidatorIndex) (committee : Array ValidatorIndex) (index : CommitteeIndex)
        (validator : Validator) (key : Signatures.SecretKey),
        getCommitteeAssignment Config.mainnet state (computeEpochAtSlot Preset.mainnet current) v =
          .ok (some { committee, committeeIndex := index, slot := current }) →
        -- The committee fits an attestation.
        committee.size ≤ maxAttesters Preset.mainnet fork →
        -- The registry holds the validator, with the public key of the secret key.
        getValidator state v = .ok validator → validator.pubkey = Signatures.skToPk key →
        -- Then the data of its vote exists.
        ∃ data, getAttestationData state head.root headBlock.slot index head.payloadStatus =
            .ok data ∧
          -- The signature of the data by the key is not the point at infinity.
          ((∀ domain root,
            getDomain Config.mainnet state DOMAIN_BEACON_ATTESTER (some data.target.epoch) =
              .ok domain →
            computeSigningRoot data domain = .ok root →
              Signatures.Apart [key] (bytesOfVector root)) →
          ∀ (prover : XMSSProver) (xmssKey : Since .pq fork Bytes32)
            (leaf : Since .pq fork UInt64),
          -- It signs and builds its vote in that state, as the honest validator guide says.
          ∃ single attestation,
            constructSingleAttestation Config.mainnet state prover data index v (fun _ => key)
              xmssKey leaf = .ok single ∧
            constructAggregateOfSingleAttestations Config.mainnet state data index [single] =
              .ok attestation ∧ attestation.data = data ∧
            -- After a tick to a later slot of this epoch or the next, its node accepts the vote.
            ∀ (time : UInt64) (next : Store Preset.mainnet) (later : Slot),
              store.onTick Config.mainnet time = .ok next →
              next.getCurrentSlot Config.mainnet = .ok later →
              current < later →
              (computeEpochAtSlot Preset.mainnet later).toNat ≤
                (computeEpochAtSlot Preset.mainnet current).toNat + 1 →
              ∃ after, next.onAttestation Config.mainnet .bls attestation .wire = .ok after) := by
  obtain ⟨advance, head, headOk⟩ := reached.heldStates_advance_and_head_mainnet before consensus
    (UInt64.le_of_eq anchorSlot) boundary unknown started holds currentOk early within bounded
    (fun root state held => (states root state held).1)
    (fun root state held => (states root state held).2.1)
    (fun root state held => (states root state held).2.2) justifiedHeld
  have slotNat : current.toNat < (startEpoch + 6501) * 32 := by
    have length : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
    rw [length] at within
    omega
  obtain ⟨headBlock, headState, state, rest⟩ := reached.vote_accepted_of_head electra
    (Nat.lt_trans before (by decide)) anchorSlot boundary tied nonzero (by decide) currentOk early
    (by decide) (by decide)
    (by
      have roots : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
      omega) (by decide)
    (fun _ _ state epoch _ _ => ⟨getCommitteeCountPerSlotChecked_of_within
      (BeaconState.registryWithinLimit_of_lt before state) epoch, UInt64.le_iff_toNat_le.mpr
        (toNat_getCommitteeCountPerSlot_le Config.committeeCountsValid_mainnet state epoch (by
          simp only [maxCommitteesPerSlot]
          split <;> decide))⟩) advance headOk
  exact ⟨head, headBlock, headState, state, headOk, rest⟩

end Main

end EthLib.Consensus
