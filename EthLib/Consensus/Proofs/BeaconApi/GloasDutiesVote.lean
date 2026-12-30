module

public import EthLib.Consensus.Proofs.BeaconApi.GloasVoteData
public import EthLib.Consensus.Proofs.HonestAggregation
public import EthLib.Consensus.Proofs.HonestValidator
import EthLib.Consensus.Proofs.BeaconApi.DebugReachable
import EthLib.Consensus.Proofs.CommitteeReads
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestHeads
import EthLib.Consensus.Proofs.ForkChoice.HeadTotality
import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Consensus.Proofs.HonestAttestations
import EthLib.Consensus.Proofs.HonestSlotAggregate
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.SigningContextKept
import EthLib.Consensus.Proofs.Transition.Totality.ChainRun

/-!
# Proofs: Gloas attesters and payload committee members can vote

From Gloas before PQ, any payload committee member signs and its store counts its message.

On mainnet at Gloas, any attester on duty signs and aggregates its vote, which its store counts.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz EthLib.Cryptography.Bls

section Vote

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}


/-- A vote that names one committee of a state, with one bit per member, passes the check there. -/
private theorem check_of_constructed {state : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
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

/-- The state of the target of an honest vote runs on to the state that the voter reads. -/
private theorem target_runs_to_duty {store : Store preset}
    -- The store is forward-reachable from the anchor.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- The anchor block is not after its state.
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
    -- The store is forward-reachable from the anchor.
    (reached : store.ForwardReachableWith config checks anchorState anchorBlock)
    -- The anchor block is not after its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- No held block has a zero state root.
    (nonzero : ∀ (root : Root) (block : ForkedBeaconBlock preset),
      store.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0)
    -- The anchor state records the header of the anchor block, with a zero state root.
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
    -- Resulting state and validity guarantee.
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
private theorem vote_built {state : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- Hypothesis `beforePq` of the helper step.
    (beforePq : fork < .pq) {data : AttestationData} {index : CommitteeIndex}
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
    -- The signature of the data is not the point at infinity.
    (apart : ∀ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
      computeSigningRoot data domain = .ok root →
        ∃ signature joint, Signatures.sign key (bytesOfVector root) = .ok signature ∧
          Signatures.aggregate #[signature] = .ok joint ∧
          joint ≠ Signatures.G2_POINT_AT_INFINITY ∧
          Signatures.fastAggregateVerify #[validator.pubkey] (bytesOfVector root)
            joint = true)
    (prover : Cryptography.Xmss.XMSSProver) (xmssKey : Since .pq fork Bytes32)
    (leaf : Since .pq fork UInt64) :
    -- It signs and builds its vote in that state, as the honest validator guide says.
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
private theorem vote_accepted
    -- The fork is from Electra and before PQ.
    (electra : .pectra ≤ fork) (beforePq : fork < .pq)
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- The anchor block is at the slot of its state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block starts an epoch.
    (boundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- The anchor state records the header of the anchor block, with a zero state root.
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
    -- Hypothesis `valid` of the helper step.
    (valid : config.CommitteeCountsValid preset) (maxPos : 0 < maxCommitteesPerSlot preset fork)
    -- Hypothesis `registry` of the helper step.
    (registry : ∀ (root : Root) (base state : BeaconState preset fork),
      store.blockStates[root]? = some ⟨fork, base⟩ →
        lookaheadState config .bls base current = .ok state → state.RegistryWithinLimit)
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
      -- Take any validator whose committee attests in the current slot.
      ∀ (v : ValidatorIndex) (committee : Array ValidatorIndex) (index : CommitteeIndex)
        (validator : Validator) (key : Signatures.SecretKey),
        getCommitteeAssignment config state (computeEpochAtSlot preset current) v =
          .ok (some { committee, committeeIndex := index, slot := current }) →
        committee.size ≤ maxAttesters preset fork →
        getValidator state v = .ok validator →
        ∃ data, getAttestationData state head.root headBlock.slot index head.payloadStatus =
            .ok data ∧
          -- The signature of the data by the key is not the point at infinity.
          ((∀ domain root,
            getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain →
            computeSigningRoot data domain = .ok root →
              ∃ signature joint, Signatures.sign key (bytesOfVector root) = .ok signature ∧
                Signatures.aggregate #[signature] = .ok joint ∧
                joint ≠ Signatures.G2_POINT_AT_INFINITY ∧
                Signatures.fastAggregateVerify #[validator.pubkey]
                  (bytesOfVector root) joint = true) →
          ∀ (prover : Cryptography.Xmss.XMSSProver) (xmssKey : Since .pq fork Bytes32)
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
  have counted := getCommitteeCountPerSlotChecked_of_within (config := config)
    (registry _ _ _ headFound stateOk) (computeEpochAtSlot preset current)
  refine ⟨headBlock, headState, state, blockFound, headStateOk, stateOk, ?_⟩
  intro v committee index validator key assigned fits validatorOk
  obtain ⟨-, below, committeeOk, member⟩ := getCommitteeAssignment_sound assigned
  -- The vote data exists: before Gloas its index has no failing case.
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
      (UInt64.lt_of_lt_of_le below (UInt64.le_iff_toNat_le.mpr
        (toNat_getCommitteeCountPerSlot_le valid state _ maxPos))) validatorOk apart prover
      xmssKey leaf
  refine ⟨single, attestation, made, built, sameData, ?_⟩
  intro time next later ticked laterOk after near
  subst sameData
  -- The vote passes the checks in the state of the duty.
  have passed := check_of_constructed electra built (epochNow ▸ counted)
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
  -- From Gloas the index of the vote says whether the store has the payload of the head.
  have payload : .glamsterdam ≤ fork →
      next.validatePayloadVote attestation headBlock = .ok () := by
    intro gloas
    have kept : next.isPayloadVerified head.root = store.isPayloadVerified head.root := by
      unfold Store.isPayloadVerified
      rw [Store.onTick_payloads ticked]
    rw [Store.validatePayloadVote_ok_iff, rootEq, kept, inSlot]
    have ne := Store.getHead_ne_pending gloas headOk
    by_cases same : headBlock.slot = current
    · have zero := eq_zero_of_attestationDataIndex_of_eq electra indexOk
        (same.trans stateSlot.symm)
      exact ⟨.inl zero, fun _ => zero, fun one => absurd (zero.symm.trans one) (by decide)⟩
    · have other : headBlock.slot ≠ state.slot := fun eq => same (eq.trans stateSlot)
      cases status : head.payloadStatus with
      | pending => exact absurd status ne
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
    refine validate_of_facts laterOk recent ?_ (blocksKept targetKnown)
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


/-- A member of the payload committee of a held block of the slot votes, and its store counts it. -/
theorem Store.ForwardReachableWith.ptc_message_accepted
    -- The fork is from Gloas and before PQ.
    (gloas : .glamsterdam ≤ fork) (beforePq : fork < .pq)
    -- The store is forward-reachable from the anchor with BLS checks.
    (reached : store.ForwardReachableWith config .bls anchorState anchorBlock)
    -- The store reads its current slot `current`.
    {current : Slot} (currentOk : store.getCurrentSlot config = .ok current)
    {root : Root} {state : BeaconState preset fork}
    -- The store holds `state` for `root` at the current slot.
    (held : store.blockStates[root]? = some ⟨fork, state⟩) (atSlot : state.slot = current)
    {ptc : PayloadTimelinessCommittee preset fork}
    -- Reading the payload timeliness committee at `current` returns `ptc`.
    (seated : getPtc config state gloas current = .ok ptc)
    -- Validator `v` is a member of `ptc`.
    {v : ValidatorIndex} (member : v ∈ ptc.toList)
    -- Validator `v` has registry entry `validator` in `state`.
    {validator : Validator} (found : getValidator state v = .ok validator)
    -- The payload-present and blob-availability flags of the message.
    {key : Signatures.SecretKey} (payloadPresent blobDataAvailable : Bool)
    -- The key signs the PTC domain signing root and verifies under the validator pubkey.
    (signs : ∀ domain message,
      getDomain config state DOMAIN_PTC_ATTESTER (some (computeEpochAtSlot preset current)) =
        .ok domain →
      computeSigningRoot (PayloadAttestationData.mk root current payloadPresent
        blobDataAvailable) domain = .ok message →
      ∃ signature, Signatures.sign key (bytesOfVector message) = .ok signature ∧
        Signatures.fastAggregateVerify #[validator.pubkey] (bytesOfVector message) signature =
          true)
    -- The unsigned message is for validator `v`.
    (unsigned : PayloadAttestationMessage fork) (who : unsigned.validatorIndex = v)
    -- The message data names `root`, `current`, and the chosen payload flags.
    (what : unsigned.data = ⟨root, current, payloadPresent, blobDataAvailable⟩) :
    -- Signing succeeds and `onPayloadAttestationMessage` accepts the signed message.
    ∃ signature, getPayloadAttestationMessageSignature config state unsigned key =
        .ok signature ∧
      ∃ after, store.onPayloadAttestationMessage config .bls gloas
        { unsigned with signature := fun _ => signature } false = .ok after := by
  obtain ⟨index, data, _, _⟩ := unsigned
  dsimp only at who what
  subst who what
  have reachable := reached.reachable
  obtain ⟨domain, domained⟩ := getDomain_total config state DOMAIN_PTC_ATTESTER
    (some (computeEpochAtSlot preset current))
  obtain ⟨message, rooted⟩ := computeSigningRoot_total
    (PayloadAttestationData.mk root current payloadPresent blobDataAvailable)
    (SszType.sized_of_countsBounded (by decide) _) domain
  obtain ⟨signature, signed, verified⟩ := signs domain message domained rooted
  refine ⟨signature, ?_, ?_⟩
  · change signAtEpoch config state DOMAIN_PTC_ATTESTER (computeEpochAtSlot preset current)
      (PayloadAttestationData.mk root current payloadPresent blobDataAvailable) key = _
    rw [signAtEpoch, domained, mapError_ok_bind, rooted, mapError_ok_bind, signed]
    rfl
  -- The seat gives a first position.
  obtain ⟨place, inside, seat⟩ := List.getElem_of_mem member
  have position : (⟨place, by simpa using inside⟩ : Fin (ptcSize preset fork).toNat) ∈
      ptcPositions ptc index := by
    simp [ptcPositions, ← seat]
  obtain ⟨first, rest, positions⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem position)
  have stateOk : store.forkedBlockState root = .ok ⟨fork, state⟩ :=
    Store.forkedBlockState_ok_iff.mpr held
  -- The signature is valid for the validator alone.
  have valid : store.validatePtcMessage config .bls state
      ({ validatorIndex := index, data := ⟨root, current, payloadPresent, blobDataAvailable⟩
         signature := fun _ => signature, xmssSignature := ‹_› } :
        PayloadAttestationMessage fork) first.pos = .ok () := by
    unfold Store.validatePtcMessage isValidIndexedPayloadAttestation
    simp only [currentOk, beforePq, ↓reduceDIte, List.mergeSort_singleton, ne_eq,
      not_true_eq_false, or_false, List.cons_ne_self, ↓reduceIte, List.mapM_toArray,
      List.mapM_cons, List.mapM_nil, found, liftAccessor, liftSsz, domained, rooted,
      Except.mapError, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    have verified : SignatureChecks.bls.fastAggregateVerify #[validator.pubkey]
      (bytesOfVector message) signature = true := verified
    simp [verified]
  -- The store holds votes for the block, with one entry for each position.
  have recorded : ∃ after, store.recordPtcVotes
      ⟨root, current, payloadPresent, blobDataAvailable⟩ (ptcPositions ptc index) =
        .ok after := by
    cases failed : store.recordPtcVotes ⟨root, current, payloadPresent, blobDataAvailable⟩
        (ptcPositions ptc index) with
    | ok after => exact ⟨after, rfl⟩
    | error error =>
      exfalso
      obtain ⟨block, known⟩ := reachable.known_of_blockState held
      have contained : store.blocks.contains root := by
        rw [Std.TreeMap.contains_iff_mem, Std.TreeMap.mem_iff_isSome_getElem?, known]
        rfl
      obtain ⟨one, oneOk⟩ := Option.isSome_iff_exists.mp
        (reachable.payloadTimelinessVote_isSome contained gloas)
      obtain ⟨two, twoOk⟩ := Option.isSome_iff_exists.mp
        (reachable.payloadDataAvailabilityVote_isSome contained gloas)
      have same := Store.recordPtcVotes_error_of_votesSized gloas reachable.votesSized failed
      subst same
      -- With votes for the block, no step fails for missing votes.
      unfold Store.recordPtcVotes Store.ptcVotes at failed
      simp only [oneOk, twoOk, bind, Except.bind, pure, Except.pure] at failed
      have within : ∀ votes : Array (Option Bool), votes.size = (ptcSize preset fork).toNat →
          ∀ place ∈ (ptcPositions ptc index).map (·.val), place < votes.size := by
        intro votes size place mem
        obtain ⟨seatOf, -, rfl⟩ := List.mem_map.mp mem
        rw [size]
        exact seatOf.isLt
      cases first : setPtcVotes root one payloadPresent
          ((ptcPositions ptc index).map (·.val)) with
      | error fault =>
        obtain ⟨_, set⟩ := (setPtcVotes_exists_ok_iff (root := root)
          (value := payloadPresent) (votes := one)).mpr (
            within _ (reachable.votesSized gloas _ _ (.inl oneOk)))
        rw [first] at set
        cases set
      | ok timely =>
        cases second : setPtcVotes root two blobDataAvailable
            ((ptcPositions ptc index).map (·.val)) with
        | error fault =>
          obtain ⟨_, set⟩ := (setPtcVotes_exists_ok_iff (root := root)
            (value := blobDataAvailable) (votes := two)).mpr (
            within _ (reachable.votesSized gloas _ _ (.inr twoOk)))
          rw [second] at set
          cases set
        | ok available =>
          rw [first] at failed
          simp only [second] at failed
          cases failed
  obtain ⟨after, recorded⟩ := recorded
  refine ⟨after, ?_⟩
  unfold Store.onPayloadAttestationMessage
  simp only [stateOk, atSlot, gloas, seated, positions, valid, beforePq, bind, Except.bind, ne_eq,
    not_true_eq_false, ↓reduceIte, ↓reduceDIte, Except.mapError, List.head?_cons, Option.elim,
    pure, Except.pure]
  rw [← positions]
  exact recorded


end Vote

section Mainnet

open EthLib EthLib.Consensus Base Uint64 Serialization.Ssz EthLib.Cryptography.Bls

variable {anchorState : BeaconState Preset.mainnet .glamsterdam}
  {anchorBlock : BeaconBlock Preset.mainnet .glamsterdam} {store : Store Preset.mainnet}

/-- On mainnet at Gloas, a reachable store has a head and every attester on duty can vote. -/
theorem Store.ForwardReachableWith.gloas_attester_can_vote_mainnet
    -- The handlers build the store from the anchor with the BLS checks.
    (reached : store.ForwardReachableWith Config.mainnet .bls anchorState anchorBlock)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block starts an epoch.
    (boundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- The anchor state records the header of the anchor block, before its state root is filled.
    (tied : ∃ bodyRoot, SszType.hashTreeRoot anchorBlock.body = .ok bodyRoot ∧
      anchorState.latestBlockHeader =
        { slot := anchorBlock.slot, proposerIndex := anchorBlock.proposerIndex,
          parentRoot := anchorBlock.parentRoot, stateRoot := Vector.replicate 32 0, bodyRoot })
    -- No held block has a zero state root.
    (nonzero : ∀ (root : Root) (block : ForkedBeaconBlock Preset.mainnet),
      store.blocks[root]? = some block → block.stateRoot ≠ Vector.replicate 32 0)
    -- The store does not hold the parent of the anchor block.
    (unknown : store.blocks[anchorBlock.parentRoot]? = none)
    {startEpoch blocks : Nat}
    -- The first epoch of the chain is at most 2^40.
    (started : startEpoch ≤ 2 ^ 40)
    -- The anchor state keeps the facts of a chain under the mainnet bounds.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.mainnet (2 ^ 57)
      startEpoch blocks anchorState)
    {current : Slot}
    -- The current slot of the store is `current`.
    (currentOk : store.getCurrentSlot Config.mainnet = .ok current)
    -- The current epoch is at most 6500 epochs after the first epoch.
    (within : current.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    -- Each held block after the anchor fits within the mainnet block limits.
    (bounded : ∀ (root : Root) (block : BeaconBlock Preset.mainnet .glamsterdam),
      store.blocks[root]? = some ⟨.glamsterdam, block⟩ → block ≠ anchorBlock →
        BlockBounded BlockLimits.mainnet block.body)
    -- Chains from the anchor to held states spend at most the mainnet allowance.
    (allowance : ∀ (root : Root) (state : BeaconState Preset.mainnet .glamsterdam),
      store.blockStates[root]? = some ⟨.glamsterdam, state⟩ → ∀ count spent,
        ChainReaches Config.mainnet .bls BlockLimits.mainnet ⟨.glamsterdam, anchorState⟩ count spent
          ⟨.glamsterdam, state⟩ → spent ≤ BlockStep.mainnet.allowance)
    -- On empty slots after a held state, signers hold at most the active balance.
    (signers : ∀ (root : Root) (state : BeaconState Preset.mainnet .glamsterdam),
      store.blockStates[root]? = some ⟨.glamsterdam, state⟩ →
        SignersAtEnds Config.mainnet .bls ⟨.glamsterdam, state⟩ (current.toNat - state.slot.toNat))
    -- On those empty slots, random draws of epoch transitions terminate.
    (draws : ∀ (root : Root) (state : BeaconState Preset.mainnet .glamsterdam),
      store.blockStates[root]? = some ⟨.glamsterdam, state⟩ →
        DrawsEnd Config.mainnet .bls ⟨.glamsterdam, state⟩ (current.toNat - state.slot.toNat))
    -- On those empty slots, each state from Gloas on the way is sized.
    (sized : ∀ (root : Root) (state : BeaconState Preset.mainnet .glamsterdam),
      store.blockStates[root]? = some ⟨.glamsterdam, state⟩ →
        StatesSized Config.mainnet .bls ⟨.glamsterdam, state⟩ (current.toNat - state.slot.toNat))
    {justified : BeaconState Preset.mainnet .glamsterdam}
    -- The store holds the justified checkpoint state at Gloas.
    (justifiedHeld :
      store.checkpointState store.justifiedCheckpoint = .ok ⟨.glamsterdam, justified⟩)
    -- Each equivocator active in the state of a held block has a place in the justified state.
    (registered : ActiveEquivocatorsRegistered store justified) :
    -- The store has a head and every attester on duty can sign, aggregate, and get counted.
    ∃ (head : ForkChoiceNode) (headBlock : ForkedBeaconBlock Preset.mainnet)
      (headState state : BeaconState Preset.mainnet .glamsterdam),
      store.getHead Config.mainnet .glamsterdam = .ok head ∧
      store.blocks[head.root]? = some headBlock ∧
      store.blockState .glamsterdam head.root = .ok headState ∧
      lookaheadState Config.mainnet .bls headState current = .ok state ∧
      ∀ (v : ValidatorIndex) (committee : Array ValidatorIndex) (index : CommitteeIndex)
        (validator : Validator) (key : Signatures.SecretKey),
        getCommitteeAssignment Config.mainnet state (computeEpochAtSlot Preset.mainnet current) v =
          .ok (some { committee, committeeIndex := index, slot := current }) →
        committee.size ≤ maxAttesters Preset.mainnet .glamsterdam →
        getValidator state v = .ok validator →
        ∃ data, getAttestationData state head.root headBlock.slot index head.payloadStatus =
            .ok data ∧
          ((∀ domain root,
            getDomain Config.mainnet state DOMAIN_BEACON_ATTESTER (some data.target.epoch) =
              .ok domain →
            computeSigningRoot data domain = .ok root →
              ∃ signature joint, Signatures.sign key (bytesOfVector root) = .ok signature ∧
                Signatures.aggregate #[signature] = .ok joint ∧
                joint ≠ Signatures.G2_POINT_AT_INFINITY ∧
                Signatures.fastAggregateVerify #[validator.pubkey]
                  (bytesOfVector root) joint = true) →
          ∀ (prover : Cryptography.Xmss.XMSSProver) (xmssKey : Since .pq .glamsterdam Bytes32)
            (leaf : Since .pq .glamsterdam UInt64),
          ∃ single attestation,
            constructSingleAttestation Config.mainnet state prover data index v (fun _ => key)
              xmssKey leaf = .ok single ∧
            constructAggregateOfSingleAttestations Config.mainnet state data index [single] =
              .ok attestation ∧ attestation.data = data ∧
            ∀ (time : UInt64) (next : Store Preset.mainnet) (later : Slot),
              store.onTick Config.mainnet time = .ok next →
              next.getCurrentSlot Config.mainnet = .ok later →
              current < later →
              (computeEpochAtSlot Preset.mainnet later).toNat ≤
                (computeEpochAtSlot Preset.mainnet current).toNat + 1 →
              ∃ after, next.onAttestation Config.mainnet .bls attestation .wire = .ok after) := by
  have early : ∀ next ∈ Config.mainnet.nextConsensusFork .glamsterdam,
      current.toNat < next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat := by
    intro next scheduled
    have far : next.2.toNat * Preset.mainnet.SLOTS_PER_EPOCH.toNat = (2 ^ 64 - 1) * 32 := by
      cases scheduled
      decide
    have := current.toNat_lt
    omega
  obtain ⟨advance, ⟨head, headOk⟩, -, -⟩ :=
    reached.gloas_vote_data_mainnet (UInt64.le_of_eq anchorSlot) boundary unknown started holds
      currentOk within bounded allowance signers draws sized justifiedHeld registered
  obtain ⟨heldWithin, -, -, -⟩ :=
    reached.heldStates_fit_and_advance_mainnet rfl (UInt64.le_of_eq anchorSlot) started holds
      currentOk early within bounded allowance signers draws sized justifiedHeld
  have slotNat : current.toNat < (startEpoch + 6501) * 32 := by
    have length : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
    rw [length] at within
    omega
  obtain ⟨headBlock, headState, state, blockFound, rest⟩ := vote_accepted (by decide)
    (by decide) reached anchorSlot boundary tied nonzero (by decide) currentOk early (by decide)
    (by decide)
    (by
      have roots : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
      omega) (by decide) Config.committeeCountsValid_mainnet (by decide)
    (fun root base state held aheadOk => by
      unfold lookaheadState at aheadOk
      split at aheadOk
      · rename_i later
        obtain ⟨after, computed⟩ := advance root base current held later (UInt64.le_refl _)
        simp only [computed, Except.mapError, Except.ok.injEq] at aheadOk
        subst aheadOk
        have chain0 : ∃ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet
            ⟨.glamsterdam, anchorState⟩ count spent ⟨.glamsterdam, base⟩ := by
          obtain ⟨current', currentOk', -, statesLe⟩ :=
            reached.forwardReachable.slots_le_current (by decide) (UInt64.le_of_eq anchorSlot)
          obtain rfl := Except.ok.inj (currentOk.symm.trans currentOk')
          refine reached.reachable.blockState_induction reached.blockStatesFromParents
            (fun _ st => ∃ count spent, ChainReaches Config.mainnet .bls BlockLimits.mainnet
              ⟨.glamsterdam, anchorState⟩ count spent ⟨.glamsterdam, st⟩)
            (fun _ _ => ⟨0, 0, .start⟩) ?_ held
          intro r b ps st ch eng sg fnd sHeld oth alw msg pHeld tr ⟨c, sp, pr⟩
          subst alw; subst msg
          obtain ⟨lt1, atS⟩ := stateTransition_slot tr
          have sLe := UInt64.le_iff_toNat_le.mp (statesLe _ _ sHeld)
          rw [atS] at sLe
          have ah := UInt64.lt_iff_toNat_lt.mp lt1
          refine ⟨_, _, .block (engine := eng) (validateResult := true) pr
            (bounded _ _ fnd oth)
            (fun steps below => signers _ _ pHeld steps (by dsimp only at below ⊢; omega))
            (.of_before early (by dsimp only; omega)) ?_⟩
          rw [stateTransitionAcross_of_before rfl fun next scheduled =>
            sLe.trans_lt (early next scheduled)]
          exact tr
        obtain ⟨c, sp, pr⟩ := chain0
        have spLe := allowance root base held c sp pr
        obtain ⟨after2, comp2, kept⟩ :=
          processSlotsAcross_exists_ok_of_chain_mainnet started holds
          pr spLe later within (signers root base held) (draws root base held) 
            (sized root base held)
          (fun h => absurd h (by dsimp only; decide))
        rw [processSlotsAcross_of_before early] at comp2
        rw [computed] at comp2
        cases comp2
        have afterWithin : after.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
            startEpoch + 6500 := by
          rw [(processSlots_slot computed).2]
          exact within
        rw [← getCurrentEpoch_toNat] at afterWithin
        exact kept.bounded.size_le.trans
          (kept.run ((chainConditions_mainnet started).spend spLe) afterWithin).load.1
      · cases aheadOk
        exact heldWithin root base held)
    advance headOk
  exact ⟨head, headBlock, headState, state, headOk, blockFound, rest⟩

end Mainnet

end EthLib.Consensus
