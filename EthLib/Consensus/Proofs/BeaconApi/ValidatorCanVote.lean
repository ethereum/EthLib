module

public import EthLib.Consensus.Proofs.BeaconApi.ValidatorDataReachable
public import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
public import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
public import EthLib.Consensus.Proofs.HonestAggregation
public import EthLib.Consensus.Proofs.Time
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
public import EthLib.Consensus.Proofs.HonestAttestations
public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Consensus.Proofs.Transition.SigningContextKept
public import EthLib.Consensus.Proofs.HonestSlotAggregate
public import EthLib.Consensus.Proofs.CommitteeReads
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries

/-!
# Proofs: a validator on duty can always vote

On mainnet, a validator on duty gets its data, signs its vote, and its node accepts it.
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
    -- Preconditions and conclusion for this step.
    {attestation : Attestation preset fork} {index : CommitteeIndex}
    {single : SingleAttestation fork} {count : UInt64}
    -- Hypothesis for this step.
    (built : constructAggregateOfSingleAttestations config state attestation.data index [single] =
      .ok attestation)
    -- Hypothesis for this step.
    (counted : getCommitteeCountPerSlotChecked config state attestation.data.target.epoch =
      .ok count) (below : index < count)
    -- Hypothesis for this step.
    (valid : isValidDataIndex fork attestation.data.index = true) :
    -- Conclusion for this step.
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

/-- The state of the target of an honest vote runs on to the state that the voter reads. -/
private theorem target_runs_to_duty {store : Store preset}
    -- Preconditions and conclusion for this step.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- Hypothesis for this step.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    {root : Root} {target : Checkpoint} {start slot : Slot}
    {base targetState headState state : BeaconState preset fork}
    -- Hypothesis for this step.
    (walk : store.getCheckpointBlock fork root target.epoch = .ok target.root)
    -- Hypothesis for this step.
    (startOk : computeStartSlotAtEpoch preset target.epoch = .ok start) (le : start ≤ slot)
    -- Hypothesis for this step.
    (baseFound : store.blockStates[target.root]? = some ⟨fork, base⟩)
    -- Hypothesis for this step.
    (headFound : store.blockStates[root]? = some ⟨fork, headState⟩)
    -- Hypothesis for this step.
    (atTarget : lookaheadState config checks base start = .ok targetState)
    -- Hypothesis for this step.
    (atDuty : lookaheadState config checks headState slot = .ok state) :
    -- Conclusion for this step.
    Kept targetState state := by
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
private theorem walk_of_read
    -- Preconditions and conclusion for this step.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- Hypothesis for this step.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Hypothesis for this step.
    (nonzero : ∀ (root : Root) (block : ForkedBeaconBlock preset),
      store.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0)
    -- Hypothesis for this step.
    (tied : ∃ bodyRoot, SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot ∧
      anchorState.latestBlockHeader =
        { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
          parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    {root readRoot : Root} {state advanced : BeaconState preset fork} {slot query : Slot}
    -- Hypothesis for this step.
    (stored : store.blockStates[root]? = some ⟨fork, state⟩)
    -- Hypothesis for this step.
    (computed : lookaheadState config checks state slot = .ok advanced)
    -- Hypothesis for this step.
    (read : getBlockRootAtSlot advanced query = .ok readRoot)
    -- Hypothesis for this step.
    (later : anchorState.slot ≤ query) :
    -- Conclusion for this step.
    (·.root) <$> store.getAncestor fork ⟨root, .pending⟩ query = .ok readRoot := by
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
private theorem vote_built {state : BeaconState preset fork} (electra : .pectra ≤ fork)
    -- Preconditions and conclusion for this step.
    (beforePq : fork < .pq) {data : AttestationData} {index : CommitteeIndex}
    {committee : Array ValidatorIndex} {v : ValidatorIndex} {key : Signatures.SecretKey}
    {validator : Validator}
    -- Hypothesis for this step.
    (committeeOk : getBeaconCommittee config state data.slot index = .ok committee)
    -- Hypothesis for this step.
    (member : v ∈ committee) (fits : committee.size ≤ maxAttesters preset fork)
    -- Hypothesis for this step.
    (inside : index < maxCommitteesPerSlot preset fork)
    -- Hypothesis for this step.
    (validatorOk : getValidator state v = .ok validator)
    -- Hypothesis for this step.
    (apart : ∀ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
      computeSigningRoot data domain = .ok root →
        ∃ signature joint, Signatures.sign key (bytesOfVector root) = .ok signature ∧
          Signatures.aggregate #[signature] = .ok joint ∧
          joint ≠ Signatures.G2_POINT_AT_INFINITY ∧
          Signatures.fastAggregateVerify #[validator.pubkey] (bytesOfVector root)
            joint = true)
    (prover : XMSSProver) (xmssKey : Since .pq fork Bytes32) (leaf : Since .pq fork UInt64) :
    -- Conclusion for this step.
    ∃ single attestation,
      constructSingleAttestation config state prover data index v (fun _ => key) xmssKey leaf =
        .ok single ∧
      -- Conclusion for this step.
      constructAggregateOfSingleAttestations config state data index [single] =
        .ok attestation ∧ attestation.data = data ∧
      -- Conclusion for this step.
      ∃ indexed, getIndexedAttestation config state attestation (.absent beforePq) =
        .ok indexed ∧ isValidIndexedAttestation config .bls state indexed = .ok true := by
  obtain ⟨domain, domained⟩ :=
    getDomain_total config state DOMAIN_BEACON_ATTESTER (some data.target.epoch)
  obtain ⟨root, rooted⟩ :=
    computeSigningRoot_total data (Serialization.Ssz.SszType.AlwaysSized.sized _) domain
  obtain ⟨signature, joint, signs, joined, finite, verified⟩ := apart domain root domained rooted
  have signed : getAttestationSignature config state data key = .ok signature := by
    rw [getAttestationSignature, signAtEpoch, domained, mapError_ok_bind, rooted,
      mapError_ok_bind, signs]
    rfl
  obtain ⟨single, made⟩ : ∃ single, constructSingleAttestation config state prover data index v
      (fun _ => key) xmssKey leaf = .ok single :=
    ⟨{ committeeIndex := index, attesterIndex := v, data, signature := fun _ => signature
       xmssSignature := fun pq => absurd beforePq (Nat.not_lt_of_le pq) },
      by unfold constructSingleAttestation; rw [dite_eq_left beforePq, signed, ok_bind]; rfl⟩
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
  obtain ⟨-, _, _, _, _, dataEq, _, aggregated⟩ :=
    constructAggregateOfSingleAttestations_spec built
  have aggregated := aggregated beforePq
  rw [singles] at aggregated
  simp only [List.map_cons, List.map_nil, sameSignature, joined, Except.ok.injEq] at aggregated
  obtain ⟨indices, computed, members⟩ :=
    mem_getAttestingIndices_constructAggregateOfSingleAttestations electra built
  have sorted := getAttestingIndices_sorted computed
  have only : indices = [v] := eq_singleton_of_pairwise_lt sorted fun other => by
    rw [members]
    constructor
    · rintro ⟨one, oneIn, -, -, rfl⟩
      rw [List.mem_singleton] at oneIn
      exact oneIn ▸ attester
    · rintro rfl
      exact ⟨single, List.mem_singleton_self _, sameData, sameIndex, attester⟩
  refine ⟨single, attestation, made, built, dataEq, ?_⟩
  -- The indexed form names the validator alone, so the check reads its key alone.
  subst only
  have size : 1 ≤ maxAttesters preset fork :=
    (Array.size_pos_of_mem member : 0 < committee.size).trans_le fits
  obtain ⟨indexed, indexedOf⟩ : ∃ indexed,
      indexedAttestationOf attestation [v] (.absent beforePq) = .ok indexed := by
    unfold indexedAttestationOf
    rw [dite_eq_left (by simpa using size)]
    exact ⟨_, rfl⟩
  obtain ⟨-, sameIndices, indexedData, indexedSignature, -⟩ :=
    indexedAttestationOf_eq_ok_iff.mp indexedOf
  refine ⟨indexed, by unfold getIndexedAttestation; rw [computed, ok_bind]; exact indexedOf, ?_⟩
  have fixed : [v] = sortedSet [v] :=
    (List.pairwise_singleton _ v).eq_of_mem_iff (sortedSet_sorted _)
      fun _ => mem_sortedSet.symm
  unfold isValidIndexedAttestation
  simp only [sameIndices, ← fixed, ne_eq, not_true_eq_false, or_false, List.cons_ne_self,
    ↓reduceIte, beforePq, ↓reduceDIte, List.mapM_toArray, List.mapM_cons,
    List.mapM_nil, validatorOk, liftAccessor, liftSsz, indexedData, dataEq, domained, rooted,
    indexedSignature, Except.mapError, bind, Except.bind, pure, Except.pure,
    Functor.map, Except.map]
  exact congrArg Except.ok (aggregated ▸ verified)

open EthLib.Consensus.Store in
/-- A store passes the checks of an attestation from the wire, from the facts they read. -/
private theorem validate_of_facts {store : Store preset}
    {attestation : Attestation preset fork} {target voted : ForkedBeaconBlock preset}
    -- The current slot of the store is `current`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- The target epoch is the current epoch or the one before it.
    (recent : attestation.data.target.epoch = computeEpochAtSlot preset current ∨
      attestation.data.target.epoch = saturatingSub (computeEpochAtSlot preset current) 1)
    -- The target epoch is the epoch of the vote's slot.
    (epoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot)
    -- The store holds the target block `target`.
    (targetKnown : store.blocks[attestation.data.target.root]? = some target)
    -- The store holds the voted block `voted`.
    (votedKnown : store.blocks[attestation.data.beaconBlockRoot]? = some voted)
    -- The voted block is at or before the vote's slot.
    (notFuture : voted.slot ≤ attestation.data.slot)
    -- From Gloas, the store accepts the payload status that the vote names.
    (payload : .glamsterdam ≤ fork →
      store.validatePayloadVote attestation voted = .ok ())
    -- The voted block's checkpoint at the target epoch is the target root.
    (checkpoint : store.getCheckpointBlock fork attestation.data.beaconBlockRoot
      attestation.data.target.epoch = .ok attestation.data.target.root)
    -- The vote's slot is before the current slot.
    (past : attestation.data.slot < current) :
    -- The store passes the checks of an attestation that no block carries.
    store.validateOnAttestation config attestation false = .ok () := by
  have slotBound : attestation.data.slot.toNat + 1 < 2 ^ 64 := by
    have := current.toNat_lt
    have := UInt64.lt_iff_toNat_lt.mp past
    omega
  have dueOk := addChecked_of_lt (a := attestation.data.slot) (b := 1)
    (by simpa using slotBound)
  have dueBound : ¬ current < attestation.data.slot + 1 := by
    rw [UInt64.lt_iff_toNat_lt, toNat_add_of_lt (by simpa using slotBound)]
    have := UInt64.lt_iff_toNat_lt.mp past
    simp only [UInt64.toNat_one]
    omega
  have recentOk : store.validateTargetEpochAgainstCurrentTime config attestation = .ok () := by
    simp [validateTargetEpochAgainstCurrentTime, getCurrentStoreEpoch, currentOk, recent,
      bind, Except.bind, pure, Except.pure]
  have targetOk := block_ok_iff.mpr targetKnown
  have votedOk := block_ok_iff.mpr votedKnown
  have notEarlier := UInt64.not_lt.mpr notFuture
  unfold validateOnAttestation
  by_cases gloas : .glamsterdam ≤ fork <;>
    simp [gloas, recentOk, targetOk, votedOk, notEarlier, payload,
      ← epoch, checkpoint, dueOk, currentOk, dueBound, bind, Except.bind, pure, Except.pure,
      Except.mapError, discard, Functor.mapConst, Except.map]

private theorem lookaheadState_slot_le {checks : SignatureChecks}
    {base state : BeaconState preset fork}
    {first current : Slot} (baseLe : base.slot ≤ current) (firstLe : first ≤ current)
    (ok : lookaheadState config checks base first = .ok state) : state.slot ≤ current := by
  rcases lookaheadState_eq_ok_iff.mp ok with ⟨-, ran⟩ | ⟨-, rfl⟩
  · exact (processSlots_slot ran).2 ▸ firstLe
  · exact baseLe

/-- With a head, and states that go through the empty slots, a member on duty votes and counts. -/
private theorem vote_accepted (electra : .pectra ≤ fork) (gloas : fork < .glamsterdam)
    -- Preconditions and conclusion for this step.
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- Hypothesis for this step.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Hypothesis for this step.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Hypothesis for this step.
    (tied : ∃ bodyRoot, SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot ∧
      anchorState.latestBlockHeader =
        { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
          parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    -- Hypothesis for this step.
    (nonzero : ∀ (root : Root) (block : ForkedBeaconBlock preset),
      store.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0)
    -- Hypothesis for this step.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Hypothesis for this step.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    -- Hypothesis for this step.
    (window : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Hypothesis for this step.
    (positive : 0 < preset.SLOTS_PER_EPOCH)
    -- Hypothesis for this step.
    (covered : preset.SLOTS_PER_EPOCH ≤ preset.SLOTS_PER_HISTORICAL_ROOT)
    -- Hypothesis for this step.
    (fitsRoots : current.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- Hypothesis for this step.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Hypothesis for this step.
    (counts : ∀ (state : BeaconState preset fork) epoch,
      getCommitteeCountPerSlotChecked config state epoch =
        .ok (getCommitteeCountPerSlot config state epoch) ∧
      getCommitteeCountPerSlot config state epoch ≤ maxCommitteesPerSlot preset fork)
    -- Hypothesis for this step.
    (advance : ∀ (root : Root) (state : BeaconState preset fork) (slot : Slot),
      store.blockStates[root]? = some ⟨fork, state⟩ → state.slot < slot → slot ≤ current →
        ∃ after, processSlots config .bls state slot = .ok after)
    -- Hypothesis for this step.
    {head : ForkChoiceNode} (headOk : store.getHead config fork = .ok head) :
    -- Conclusion for this step.
    ∃ (headBlock : ForkedBeaconBlock preset) (headState state : BeaconState preset fork),
      store.blocks[head.root]? = some headBlock ∧
      -- Conclusion for this step.
      store.blockState fork head.root = .ok headState ∧
      -- Conclusion for this step.
      lookaheadState config .bls headState current = .ok state ∧
      -- Conclusion for this step.
      ∀ (v : ValidatorIndex) (committee : Array ValidatorIndex) (index : CommitteeIndex)
        (validator : Validator) (key : Signatures.SecretKey),
        getCommitteeAssignment config state (computeEpochAtSlot preset current) v =
          .ok (some { committee, committeeIndex := index, slot := current }) →
        committee.size ≤ maxAttesters preset fork →
        getValidator state v = .ok validator →
        ∃ data, getAttestationData state head.root headBlock.slot index head.payloadStatus =
            .ok data ∧
          -- Conclusion for this step.
          ((∀ domain root,
            getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
            computeSigningRoot data domain = .ok root →
              ∃ signature joint, Signatures.sign key (bytesOfVector root) = .ok signature ∧
                Signatures.aggregate #[signature] = .ok joint ∧
                joint ≠ Signatures.G2_POINT_AT_INFINITY ∧
                Signatures.fastAggregateVerify #[validator.pubkey]
                  (bytesOfVector root) joint = true) →
          ∀ (prover : XMSSProver) (xmssKey : Since .pq fork Bytes32)
            (leaf : Since .pq fork UInt64),
          ∃ single attestation,
            constructSingleAttestation config state prover data index v (fun _ => key) xmssKey
              leaf = .ok single ∧
            constructAggregateOfSingleAttestations config state data index [single] =
              .ok attestation ∧ attestation.data = data ∧
            ∀ (time : UInt64) (next : Store preset) (later : Slot),
              store.onTick config time = .ok next → next.getCurrentSlot config = .ok later →
              current < later →
              (computeEpochAtSlot preset later).toNat ≤
                (computeEpochAtSlot preset current).toNat + 1 →
              ∃ after, next.onAttestation config .bls attestation .wire = .ok after) := by
  have beforePq : fork < .pq := Nat.lt_trans gloas (by decide)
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
  refine ⟨headBlock, headState, state, blockFound, headStateOk, stateOk, ?_⟩
  intro v committee index validator key assigned fits validatorOk
  obtain ⟨-, below, committeeOk, member⟩ := getCommitteeAssignment_sound assigned
  -- The vote data exists: before Gloas its index has no failing case.
  obtain ⟨data, dataOk⟩ := (exists_getAttestationData_eq_ok_iff (state := state)
    (headRoot := head.root) (headSlot := headBlock.slot) (committeeIndex := index)
    (payloadStatus := head.payloadStatus) positive covered (by rw [stateSlot]; exact fitsRoots)).mpr
      (fun bad => absurd gloas (Nat.not_lt_of_le bad.1))
  obtain ⟨indexOk, rootOk, slotEq, rootEq, -, epochEq⟩ := getAttestationData_eq_ok_iff.mp dataOk
  have epochNow : data.target.epoch = computeEpochAtSlot preset current := by
    rw [epochEq, getCurrentEpoch, stateSlot]
  have inSlot : data.slot = current := slotEq.trans stateSlot
  refine ⟨data, dataOk, fun apart prover xmssKey leaf => ?_⟩
  obtain ⟨single, attestation, made, built, sameData, indexed, indexedOk, validOk⟩ :=
    vote_built electra beforePq (inSlot ▸ committeeOk) member fits
      (UInt64.lt_of_lt_of_le below (counts state _).2) validatorOk apart prover xmssKey leaf
  refine ⟨single, attestation, made, built, sameData, ?_⟩
  intro time next later ticked laterOk after near
  subst sameData
  -- The vote passes the checks in the state of the duty.
  have passed := check_of_constructed electra built (epochNow ▸ (counts state _).1)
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
    unfold Store.getCheckpointBlock
    rw [startOk]
    simp only [Except.mapError, bind, Except.bind]
    change (·.root) <$> store.getAncestor fork ⟨head.root, .pending⟩ start = _
    have firstEq : start = state.slot / preset.SLOTS_PER_EPOCH * preset.SLOTS_PER_EPOCH := by
      have := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset) state.slot
      rw [← getCurrentEpoch, ← epochEq, startOk, Except.ok.injEq] at this
      exact this
    have headLe : headBlock.slot ≤ state.slot := stateSlot ▸ blocksLe _ _ blockFound
    rcases getEpochBoundaryBlockRoot_eq_ok_iff.mp rootOk with ⟨onBoundary, targetEq⟩ | ⟨-, read⟩
    · have eq : start = state.slot := firstEq.trans (div_mul_eq_self_iff.mpr onBoundary)
      rw [eq, Store.getAncestor_of_le (node := ⟨head.root, .pending⟩) blockFound headLe]
      simp [targetEq]
    · refine walk_of_read reached anchorLe nonzero tied headFound stateOk ?_ ?_
      · unfold getBlockRoot at read
        rw [← epochEq, startOk] at read
        exact read
      · rw [firstEq]
        exact le_computeStartSlotAtEpoch_of_isStartSlotAtEpoch
          (by rw [← anchorSlot]; exact boundary)
          (stateSlot ▸ UInt64.le_trans (reachable.anchorSlot_le_of_blockState headFound)
            (statesLe _ _ headFound))
          (computeStartSlotAtEpoch_computeEpochAtSlot state.slot)
  -- The state of the target exists, and the state of the duty follows it.
  obtain ⟨_, targetBlock, _, targetKnown, _, _⟩ := Store.isAncestor_of_getCheckpointBlock walk
  obtain ⟨targetValue, rfl⟩ := reachable.block_of_fork targetKnown
  obtain ⟨base, baseFound, -, -⟩ := reachable.blockStatesFromParents targetKnown
  obtain ⟨targetState, targetOk⟩ := lookahead _ _ _ baseFound startLe
  have kept := target_runs_to_duty reached anchorLe walk startOk startLe baseFound headFound
    targetOk stateOk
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
      (other := targetState) (attestation := attestation) kept.run (RunKept.refl _)
      kept.signing (SigningContextKept.refl _) final fixed dutyRing targetRing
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
  have validated : next.validateOnAttestation config attestation false = .ok () := by
    refine validate_of_facts laterOk recent ?_ (blocksKept targetKnown)
      (voted := headBlock) ?_ ?_ (fun late => absurd gloas (Nat.not_lt_of_le late)) ?_ ?_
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
# The empty slots succeed on the states of a store

The states that a store holds are the ends of chains of blocks from its anchor state.

So the bounds of a chain hold at each of them, and the slots up to the current slot succeed.
-/

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

/-! ## The viable nodes -/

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
    -- Preconditions and conclusion for this step.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (sound : Invariant anchorState)
    -- Hypothesis for this step.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Hypothesis for this step.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {epoch : Epoch}
    -- Hypothesis for this step.
    (epochOk : store.getCurrentStoreEpoch config = .ok epoch)
    -- Hypothesis for this step.
    (room : epoch.toNat + 2 < 2 ^ 64) {node : ForkChoiceNode}
    -- Hypothesis for this step.
    {block : ForkedBeaconBlock preset} (found : store.blocks[node.root]? = some block)
    -- Hypothesis for this step.
    (finalOk : ∃ checkpoint,
      store.getCheckpointBlock fork node.root store.finalizedCheckpoint.epoch = .ok checkpoint) :
    -- Conclusion for this step.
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
    -- Preconditions and conclusion for this step.
    (forward : Store.ForwardReachable config anchorState anchorBlock store)
    (sound : Invariant anchorState)
    -- Hypothesis for this step.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- Hypothesis for this step.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Hypothesis for this step.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Hypothesis for this step.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- Hypothesis for this step.
    (seeds : (2 ^ 64 - 1) / (config.SLOT_DURATION_MS.toNat * preset.SLOTS_PER_EPOCH.toNat) +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- Hypothesis for this step.
    (history : 2 ≤ preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Hypothesis for this step.
    (justifiedHeld : ∃ block, store.blocks[store.justifiedCheckpoint.root]? = some block) :
    -- Conclusion for this step.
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

/-! ## The chain of a held state -/

/-- The chain of blocks from the anchor state to a held state. -/
private theorem chain_of_held {limits : BlockLimits}
    -- Preconditions and conclusion for this step.
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- Hypothesis for this step.
    (slots : 0 < config.SLOT_DURATION_MS) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Hypothesis for this step.
    (consensus : fork.consensus = fork) {current : Slot}
    -- Hypothesis for this step.
    (currentOk : store.getCurrentSlot config = .ok current)
    -- Hypothesis for this step.
    (early : ∀ next ∈ config.nextConsensusFork fork,
      current.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Hypothesis for this step.
    (pq : current.toNat / preset.SLOTS_PER_EPOCH.toNat < config.PQ_FORK_EPOCH.toNat)
    -- Hypothesis for this step.
    (bounded : ∀ (root : Root) (block : BeaconBlock preset fork),
      store.blocks[root]? = some ⟨fork, block⟩ → block ≠ anchorBlock →
        BlockBounded limits block.body)
    -- Hypothesis for this step.
    (signers : ∀ (root : Root) (state : BeaconState preset fork),
      store.blockStates[root]? = some ⟨fork, state⟩ →
        SignersAtEnds config .bls ⟨fork, state⟩ (current.toNat - state.slot.toNat))
    {root : Root} {state : BeaconState preset fork}
    -- Hypothesis for this step.
    (held : store.blockStates[root]? = some ⟨fork, state⟩) :
    -- Conclusion for this step.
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
    -- Preconditions and conclusion for this step.
    {state : BeaconState preset fork}
    -- Hypothesis for this step.
    {last : Slot} (early : ∀ next ∈ config.nextConsensusFork fork,
      last.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Hypothesis for this step.
    {steps : Nat} (le : state.slot.toNat + steps ≤ last.toNat)
    {reached : ForkedBeaconState preset}
    -- Hypothesis for this step.
    (computed : advanceSlotsAcross config checks steps ⟨fork, state⟩ = .ok reached) :
    -- Conclusion for this step.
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

/-- The one consensus fork before Altair is Phase 0. -/
private theorem phase0_of_lt_altair : ∀ fork : Fork, fork.consensus = fork → fork < .altair →
    fork = .phase0 := by
  intro fork
  cases fork <;> decide

/-! ## The answer on mainnet -/

variable {fork : Fork} {anchorState : BeaconState Preset.mainnet fork}
  {anchorBlock : BeaconBlock Preset.mainnet fork} {store : Store Preset.mainnet}

/-- Each held state goes through the empty slots, and the store has a head. -/
private theorem slots_and_head
    -- The fork is a consensus fork before Gloas.
    (before : fork < .glamsterdam) (consensus : fork.consensus = fork)
    -- The handlers build the store from the anchor with real signature checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor block starts an epoch, is not after its state, and its parent is not held.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- Hypothesis for this step.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- Hypothesis for this step.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The anchor state keeps the facts of a chain, with the mainnet start, step and budget.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- The current slot is before the next fork, and within 6500 epochs of the first epoch.
    {current : Slot} (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- Hypothesis for this step.
    (early : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- Hypothesis for this step.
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
    -- Hypothesis for this step.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, justified⟩) :
    -- Each held state goes through the empty slots to each later slot up to the current one.
    (∀ (root : Root) (state : BeaconState Preset.mainnet fork) (slot : Slot),
      store.blockStates[root]? = some ⟨fork, state⟩ → state.slot < slot → slot ≤ current →
        ∃ after, processSlots Config.mainnet .bls state slot = .ok after) ∧
      -- The store has a head.
      ∃ head, store.getHead Config.mainnet fork = .ok head := by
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
          effectiveBalanceSum after ≤ 2 ^ 57 := by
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
      (fun steps below next nextOk gloas => absurd gloas (by
        -- The states on the way stay at the fork, which is before Gloas.
        rw [fork_of_advanceSlotsAcross notDue (by dsimp only at below; omega) nextOk]
        exact Nat.not_le_of_lt before))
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
      refine ⟨value, rfl, budgeted ((chainConditions_mainnet started).spend spentLe) kept ?_⟩
      rw [(processSlots_slot slotsOk).2]
      exact slotWithin
  obtain ⟨current', currentOk', -, statesLe⟩ := forward.slots_le_current slots anchorSlot
  obtain rfl : current = current' := Except.ok.inj (currentOk.symm.trans currentOk')
  have epochOk : store.getCurrentStoreEpoch Config.mainnet =
      .ok (computeEpochAtSlot Preset.mainnet current) := by
    simp [Store.getCurrentStoreEpoch, currentOk, bind, Except.bind, pure, Except.pure]
  -- The justified state is a held state, or such a state after empty slots.
  obtain ⟨base, start, baseHeld, startOk, fromBase⟩ :=
    reached.checkpointStatesFromBlocks (Store.checkpointState_ok_iff.mp justifiedHeld)
  have light : effectiveBalanceSum justified ≤ 2 ^ 57 := by
    rcases fromBase with ⟨-, rfl⟩ | ⟨later, _, rfl, slotsOk⟩
    · obtain ⟨count, spent, chain, spentLe⟩ := chains _ _ baseHeld
      have baseWithin := (Nat.div_le_div_right (c := Preset.mainnet.SLOTS_PER_EPOCH.toNat)
        (UInt64.le_iff_toNat_le.mp (statesLe _ _ baseHeld))).trans within
      exact budgeted ((chainConditions_mainnet started).spend spentLe)
        (ChainHolds.of_chainReaches (chainConditions_mainnet started) (Nat.le_refl _)
          (blockStep_covers_mainnet startEpoch) (by decide) (by decide) (by decide) holds chain
          spentLe baseWithin) baseWithin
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
  obtain ⟨head, found⟩ := Store.getHead_exists before forward anchorSlot unknown (by decide)
    Config.proposerScoreFits_mainnet tree justifiedHeld
    ((Store.headWeightAtMost_of_effectiveBalanceSum_le store light _
      fun _ member => .inl member).trans (by decide))
  refine ⟨fun root state slot held later le => ?_, head, found⟩
  obtain ⟨after, computed, -⟩ := advance root state slot held later le
  exact ⟨after, computed⟩

end Store

section Main

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz Cryptography Cryptography.Bls
  Cryptography.Xmss

variable {fork : Fork} {store : Store Preset.mainnet}
  {anchorState : BeaconState Preset.mainnet fork} {anchorBlock : BeaconBlock Preset.mainnet fork}

/-- On mainnet from Electra before Gloas, a validator on duty can always vote.

The head, attestation data, signature, and vote exist, and the node accepts the vote. -/
theorem Store.ForwardReachableWith.validator_can_vote_mainnet
    -- The fork is Electra or Fulu.
    (electra : .pectra ≤ fork) (before : fork < .glamsterdam) (consensus : fork.consensus = fork)
    -- The handlers build the store from the anchor with real signature checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor block starts an epoch, is at the slot of its state, and its parent is not held.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Hypothesis for this step.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- Hypothesis for this step.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    -- The anchor state keeps the facts of a chain, with the mainnet start, step and budget.
    {startEpoch blocks : Nat} (started : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    -- The current slot is before the next fork, and within 6500 epochs of the first epoch.
    {current : Slot} (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- Hypothesis for this step.
    (early : ∀ next ∈ Config.mainnet.nextConsensusFork fork,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat)
    -- Hypothesis for this step.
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
    -- Hypothesis for this step.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨fork, justified⟩)
    -- The anchor state records the header of the anchor block.
    (tied : ∃ bodyRoot, SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot ∧
      anchorState.latestBlockHeader =
        { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
          parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    -- No held block has a zero state root.
    (nonzero : ∀ (root : Root) (block : ForkedBeaconBlock Preset.mainnet),
      store.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0) :
    -- Conclusion for this step.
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
        -- The committee fits an attestation, and the registry holds the key of the validator.
        committee.size ≤ maxAttesters Preset.mainnet fork →
        getValidator state v = .ok validator →
        -- Then the data of its vote exists.
        ∃ data, getAttestationData state head.root headBlock.slot index head.payloadStatus =
            .ok data ∧
          -- The key signs the data, and its signature verifies under the key of the registry.
          ((∀ domain root,
            getDomain Config.mainnet state DOMAIN_BEACON_ATTESTER (some data.target.epoch) =
              .ok domain →
            computeSigningRoot data domain = .ok root →
              ∃ signature joint, Signatures.sign key (bytesOfVector root) = .ok signature ∧
                Signatures.aggregate #[signature] = .ok joint ∧
                joint ≠ Signatures.G2_POINT_AT_INFINITY ∧
                Signatures.fastAggregateVerify #[validator.pubkey]
                  (bytesOfVector root) joint = true) →
          ∀ (prover : XMSSProver) (xmssKey : Since .pq fork Bytes32)
            (leaf : Since .pq fork UInt64),
          -- It signs and builds its vote in that state, as the guide says.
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
  obtain ⟨advance, head, headOk⟩ := slots_and_head before consensus reached
    (UInt64.le_of_eq anchorSlot) boundary unknown started holds currentOk early within bounded
    (fun root state held => (states root state held).1)
    (fun root state held => (states root state held).2.1)
    (fun root state held => (states root state held).2.2) justifiedHeld
  have slotNat : current.toNat < (startEpoch + 6501) * 32 := by
    have length : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
    rw [length] at within
    omega
  obtain ⟨headBlock, headState, state, rest⟩ := vote_accepted electra before reached anchorSlot
    boundary tied nonzero (by decide) currentOk early (by decide) (by decide)
    (by
      have roots : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
      omega) (by decide)
    (fun state epoch => ⟨getCommitteeCountPerSlotChecked_of_within
      (BeaconState.registryWithinLimit_of_lt before state) epoch, UInt64.le_iff_toNat_le.mpr
        (toNat_getCommitteeCountPerSlot_le Config.committeeCountsValid_mainnet state epoch (by
          simp only [maxCommitteesPerSlot]
          split <;> decide))⟩) advance headOk
  exact ⟨head, headBlock, headState, state, headOk, rest⟩

end Main

end EthLib.Consensus
