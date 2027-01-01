module

public import EthLib.Consensus.Proofs.ForkChoice.VoteDelivery
import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.ForkChoice.HonestVotes
import EthLib.Consensus.Proofs.ForkChoice.PqHandlers

/-!
# Delayed replay of carried block attestations

An up-to-date honest peer accepts a carried vote exactly when it holds the voted block.

Each counted non-equivocating signer retains at least that vote's rank from then on.
-/

@[expose] public section

namespace EthLib.Consensus


open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.Models.Network

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {duties : Assignment preset} {genesis : UInt64}
  {honest : Set ValidatorIndex} {run : Execution
    (honestForkChoice config checks sources anchorState anchorBlock duties genesis) honest}
  {sender receiver : ValidatorIndex} {observed arrival : ℕ} {root : Root}
  {vote : Attestation preset fork} {anchor : Store preset}

-- Each new block comes after a finalized boundary with a block already in the store.
private theorem slotFloor
    (initial : getForkchoiceStore config anchorState anchorBlock = .ok (run.start sender))
    {block : ForkedBeaconBlock preset}
    (held : ((run.world observed).state sender).blocks[root]? = some block) :
    anchorBlock.slot ≤ block.slot := by
  induction observed using Nat.strong_induction_on generalizing root block with
  | ind observed earlier =>
    rcases run.exists_validated_of_blocks held with old | ⟨event, lt, signed, _, -, rfl, -, ok⟩
    · obtain ⟨key, -, blocks, -⟩ := getForkchoiceStore_maps initial
      rw [blocks, getElem?_insert_root] at old
      split at old
      · cases old
        exact UInt64.le_refl _
      · simp at old
    obtain ⟨-, ⟨boundary, start, later⟩, read⟩ := Store.validateOnBlock_checks ok
    obtain ⟨_, _, computed, known, le, -⟩ := Store.isAncestor_of_getCheckpointBlock read
    obtain rfl := Except.ok.inj (computed.symm.trans start)
    exact UInt64.le_trans (earlier event lt known) (UInt64.le_trans le (UInt64.le_of_lt later))

private theorem validatePeer {localStore peer : Store preset}
    {voted : ForkedBeaconBlock preset} {slot current : Slot}
    -- The first store passes the checks for a carried vote.
    (valid : localStore.validateOnAttestation config vote true = .ok ())
    -- It knows the voted block.
    (left : localStore.blocks[vote.data.beaconBlockRoot]? = some voted)
    -- The peer holds the same block.
    (right : peer.blocks[vote.data.beaconBlockRoot]? = some voted)
    -- The peer reads the target on its chain.
    (checkpoint : peer.getCheckpointBlock fork vote.data.beaconBlockRoot vote.data.target.epoch =
      .ok vote.data.target.root)
    -- The first clock reads this slot.
    (clock : localStore.getCurrentSlot config = .ok slot)
    -- The peer clock reads this slot or a later one.
    (now : peer.getCurrentSlot config = .ok current) (later : slot ≤ current)
    -- From Gloas a verified payload carries over to the peer.
    (verified : .glamsterdam ≤ fork → localStore.isPayloadVerified vote.data.beaconBlockRoot =
      true → peer.isPayloadVerified vote.data.beaconBlockRoot = true) :
    -- The peer passes the checks without a bound on the age of the vote.
    peer.validateOnAttestation config vote true = .ok () := by
  obtain ⟨⟨_, known, le⟩, epoch, read, -⟩ := Store.validateOnAttestation_ok valid
  obtain rfl := Option.some.inj (known.symm.trans left)
  obtain ⟨_, _, -, target, -⟩ := Store.isAncestor_of_getCheckpointBlock read
  obtain ⟨_, _, -, other, -⟩ := Store.isAncestor_of_getCheckpointBlock checkpoint
  by_cases gloas : .glamsterdam ≤ fork <;>
    simp [Store.validateOnAttestation, ← epoch, Store.block_ok_iff.mpr left,
      Store.block_ok_iff.mpr right, Store.block_ok_iff.mpr target, Store.block_ok_iff.mpr other,
      UInt64.not_lt.mpr le, read, checkpoint, clock, now, gloas, bind_ok_iff,
      discard, Functor.mapConst, Except.map] at valid ⊢
  case' pos =>
    obtain ⟨⟨_, payload⟩, valid⟩ := valid
    obtain ⟨range, same, full⟩ := Store.validatePayloadVote_ok_iff.mp payload
    refine ⟨⟨(), Store.validatePayloadVote_ok_iff.mpr
      ⟨range, same, fun one => verified gloas (full one)⟩⟩, ?_⟩
  all_goals
    obtain ⟨due, added, passed⟩ := valid
    refine ⟨due, added, ?_⟩
    split at passed
    · simp [throw, throwThe, MonadExceptOf.throw] at passed
    · rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_trans (UInt64.not_lt.mp ‹_›) later))]
      rfl

private theorem retained {signed : SignedBeaconBlock preset fork}
    -- Honest validators start at the anchor.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Their stores initially agree.
    (start : ∀ node ∈ honest, run.start node = anchor) (receiverHonest : receiver ∈ honest)
    -- The receiver sees a block that carries the vote.
    (delivered : .block signed ∈ (run.world arrival).view receiver)
    -- The vote is one of its attestations.
    (carried : vote ∈ signed.message.body.attestations.data)
    -- The carried operation succeeds without changing the store.
    (ok : ((run.world arrival).state receiver).onAttestation config checks vote
      (.block fun _ => root) = .ok ((run.world arrival).state receiver)) :
    -- Read the signers in the target state.
    let peer := (run.world arrival).state receiver
    ∃ target ids, peer.checkpointState vote.data.target = .ok target ∧
      getAttestingIndices config target.state vote = .ok ids ∧ ids ≠ [] ∧
      -- Each counted signer has a record of at least this rank from now on.
      ∀ validator ∈ ids, (validator ∈ peer.equivocatingIndices ∧ validator ∉ honest) ∨
        ∀ event ≥ arrival, ∃ latest : LatestMessage fork,
          ((run.world event).state receiver).latestMessages[validator]? =
            some { fork, value := latest } ∧
          (LatestMessage.ofAttestation vote).rank ≤ latest.rank ∧
          (validator ∈ honest → latest = LatestMessage.ofAttestation vote ∨
            vote.data.target.epoch < getLatestMessageEpoch preset latest) := by
  intro peer
  have reached := run.reachable_of_start ((start receiver receiverHonest) ▸
    Store.ReachableAt.anchor anchored) arrival
  obtain ⟨loaded, target, ids, passed, -, savedHere, found, -, indices, nonempty, early, updated⟩ :=
    Store.onAttestation_steps ok
  obtain ⟨-, epoch, -, _, clock, -⟩ := Store.validateOnAttestation_ok passed
  have duration := Store.slotDuration_pos clock
  have readHere : peer.checkpointState vote.data.target = .ok target := by
    rw [show peer = _ from updated]
    exact found
  refine ⟨target, ids, readHere, indices, nonempty, ?_⟩
  have proof := signed.message.body.proof
  obtain ⟨_, indexed, cached, made, recorded⟩ := Store.onAttestation_voted proof
    (fun _ _ held => by
      obtain ⟨_, rfl⟩ := reached.latestMessage_of_fork held
      rfl) ok
  obtain rfl := Except.ok.inj ((Store.checkpointState_ok_iff.mpr cached).symm.trans readHere)
  obtain ⟨_, built, listed, data, -⟩ := getIndexedAttestation_of_getAttestingIndices proof indices
  obtain rfl := Except.ok.inj (made.symm.trans built)
  have listEq : indexed.attestingIndices.data.toList = ids := by rw [listed, List.toList_toArray]
  have reads : ReadsAttestation config checks peer vote indexed := by
    refine ⟨loaded, _, savedHere, found, ?_, fun _ => ⟨by rw [listEq, indices], listEq ▸ nonempty,
      data⟩⟩
    intro before
    obtain ⟨_, formed, valid, -⟩ := early before
    have absent : proof = .absent before := funext fun pq => absurd pq (Nat.not_le.mpr before)
    rw [absent] at made
    obtain rfl := Except.ok.inj (made.symm.trans formed)
    exact ⟨made, valid⟩
  intro validator member
  by_cases excluded : validator ∈ peer.equivocatingIndices
  · refine .inl ⟨excluded,
      run.equivocatingIndices_honest duration ?_ arrival receiverHonest _ excluded⟩
    intro node honestNode
    simp [start node honestNode, Store.getForkchoiceStore_equivocatingIndices anchored]
  have voter : validator ∈ indexed.attestingIndices.data.toList := listEq ▸ member
  obtain ⟨firstVote, firstHeld, floor⟩ := recorded validator voter excluded
  right
  intro event afterArrival
  obtain ⟨latest, held, increased⟩ := run.latestMessages_rank afterArrival firstHeld
  have rank := UInt64.le_trans floor increased
  refine ⟨latest, held, rank, fun honestVoter => ?_⟩
  -- At equal target epochs, the two signed statements of an honest validator must agree.
  obtain ⟨other, message, known, eq, attested, origin⟩ :=
    run.exists_signed_origin_of_latestMessages anchored start receiverHonest held
  obtain rfl : latest = LatestMessage.ofAttestation other := eq_of_heq (Forked.mk.inj eq).2
  by_cases same : vote.data.target.epoch = other.data.target.epoch
  · have dataEq := Execution.data_eq_of_signed_of_target_epoch duration
      (run.view_subset_sent arrival receiver delivered) (run.view_subset_sent event receiver known)
      (.inl ⟨vote, carried, peer, indexed, reached, reads,
        by simpa [indexedStatements, data] using voter⟩) attested honestVoter same
    exact .inl (by simp only [LatestMessage.ofAttestation, dataEq])
  right
  by_cases gloas : .glamsterdam ≤ fork
  · rw [LatestMessage.ofAttestation_rank_of_gloas gloas,
      LatestMessage.ofAttestation_rank_of_gloas gloas] at rank
    rw [getLatestMessageEpoch_of_gloas gloas, epoch]
    rw [epoch, origin.targetEpoch] at same
    exact UInt64.lt_of_le_of_ne (UInt64.le_iff_toNat_le.mpr
      (epoch_le_of_slot_le _ _ (UInt64.le_iff_toNat_le.mp rank))) same
  · have early := Nat.lt_of_not_le gloas
    rw [LatestMessage.ofAttestation_rank_of_lt early,
      LatestMessage.ofAttestation_rank_of_lt early] at rank
    rw [getLatestMessageEpoch_of_lt early]
    exact UInt64.lt_of_le_of_ne rank same

/-- Delayed replay of a carried attestation and retention of its signers' votes. -/
theorem Execution.onAttestation_carried_delayed {stabilization delay : ℕ}
    {signed : SignedBeaconBlock preset fork}
    {after : Store preset}
    -- Honest stores start from one anchor.
    (initial : ∀ node ∈ honest,
      getForkchoiceStore config anchorState anchorBlock = .ok (run.start node))
    -- Both observers are honest.
    (senderHonest : sender ∈ honest) (receiverHonest : receiver ∈ honest)
    -- The network bounds delivery after stabilization.
    (sync : run.PartiallySynchronous stabilization delay)
    -- The attestation occurs in the signed block.
    (carried : vote ∈ signed.message.body.attestations.data) :
    -- Compare the two stores at their respective events.
    let world := run.world
    let origin := (world observed).state sender
    let peer := (world arrival).state receiver
    let source : AttestationSource fork := .block fun _ => root
    -- One delay has elapsed since both observation and stabilization.
    max (world observed).time stabilization + delay ≤ (world arrival).time →
    -- The receiver is up to date and holds the carrier that the sender saw.
    UpToDate config checks sources (world arrival).time ((world arrival).view receiver) peer →
    .block signed ∈ (world observed).view sender →
    peer.blockAt fork root = .ok signed.message →
    -- The first call succeeds and blocks agree wherever both stores have an entry.
    origin.onAttestation config checks vote source = .ok after →
    (∀ (key : Root) left right, origin.block key = .ok left →
      peer.block key = .ok right → left = right) →
    -- The voted root determines whether the replay succeeds.
    let replay := peer.onAttestation config checks vote source
    let present := peer.blocks.contains vote.data.beaconBlockRoot = true
    ((∃ post, replay = .ok post) ↔ present) ∧
    -- Success leaves the peer unchanged with the same target state and nonempty signer list.
    (present → replay = .ok peer ∧
      ∃ target ids, after.checkpointState vote.data.target = .ok target ∧
        peer.checkpointState vote.data.target = .ok target ∧
        getAttestingIndices config target.state vote = .ok ids ∧ ids ≠ [] ∧
        -- Only a dishonest signer may be excluded as an equivocator.
        ∀ validator ∈ ids, (validator ∈ peer.equivocatingIndices ∧ validator ∉ honest) ∨
          ∀ event ≥ arrival, ∃ latest : LatestMessage fork,
            ((world event).state receiver).latestMessages[validator]? =
              some { fork, value := latest } ∧
            (LatestMessage.ofAttestation vote).rank ≤ latest.rank ∧
            (validator ∈ honest → latest = LatestMessage.ofAttestation vote ∨
              vote.data.target.epoch < getLatestMessageEpoch preset latest)) := by
  dsimp only
  intro late ready seen imported accepted shared
  rw [Store.blockAt_ok_iff] at imported
  simp only [Store.block_ok_iff] at shared
  let peer := (run.world arrival).state receiver
  by_cases present : ((run.world arrival).state receiver).blocks.contains vote.data.beaconBlockRoot
  swap
  · simp only [present, Bool.false_eq_true, iff_false, false_implies, and_true]
    rintro ⟨post, ok⟩
    obtain ⟨_, _, _, passed, -⟩ := Store.onAttestation_steps ok
    obtain ⟨_, held, -⟩ := (Store.validateOnAttestation_ok passed).1
    simp [Std.TreeMap.contains_eq_isSome_getElem?, held] at present
  have anchored := initial sender senderHonest
  have start : ∀ node ∈ honest, run.start node = run.start sender := fun node member =>
    Except.ok.inj ((initial node member).symm.trans anchored)
  have forward := run.forwardReachable
    (fun node member => .anchor (initial node member)) arrival receiver receiverHonest
  have reached := forward.reachable
  have localReach := run.reachable_of_start (.anchor anchored) observed
  have positiveDelay := sync.1
  have ordered : observed ≤ arrival := (run.monotone_time.reflect_lt
    (show (run.world observed).time < (run.world arrival).time by omega)).le
  have deliver := sync.2.2 observed arrival ordered sender senderHonest receiver receiverHonest
  have delivered := deliver _ seen late
  obtain ⟨stored, target, ids, valid, -, saved, foundAtSource, committees, indices, nonempty,
    early, updated⟩ := Store.onAttestation_steps accepted
  obtain ⟨⟨voted, known, -⟩, -, read, _, clock, -⟩ := Store.validateOnAttestation_ok valid
  obtain ⟨_, now⟩ := forward.exists_getCurrentSlot (Store.slotDuration_pos clock)
  have later := run.currentSlot_le_of_time_le start senderHonest receiverHonest
    (by omega) ready clock now
  obtain ⟨block, held⟩ : ∃ block, peer.blocks[vote.data.beaconBlockRoot]? = some block := by
    simpa only [Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] using present
  obtain rfl := shared _ _ _ known held
  -- A successful walk bounds its query slot even if there is no block at that slot.
  obtain ⟨boundary, _, first, found, le, -⟩ := Store.isAncestor_of_getCheckpointBlock read
  have checkpoint := Store.getCheckpointBlock_of_same_blocks reached shared first
    (UInt64.le_trans (slotFloor anchored found) le) ⟨_, held⟩ read
  obtain ⟨_, _, -, targetHeld, -⟩ := Store.isAncestor_of_getCheckpointBlock checkpoint
  have shuffled : peer.validateBlockShuffling vote (.block fun _ => root) = .ok () := by
    apply (Store.validateBlockShuffling_eq_ok_iff peer).mpr
    by_cases pq : .pq ≤ fork
    swap
    · exact .inr (.inl (Nat.lt_of_not_le pq))
    obtain ⟨dependent, carrier, target⟩ := Store.onAttestation_blockShuffling pq accepted
    have move {key : Root} {tip : ForkedBeaconBlock preset} (tipHeld : peer.blocks[key]? = some tip)
        (walk : ((run.world observed).state sender).getShufflingDependentRoot fork key
          vote.data.target.epoch = .ok dependent) :
        peer.getShufflingDependentRoot fork key vote.data.target.epoch = .ok dependent := by
      simp only [Store.getShufflingDependentRoot, bind_ok_iff] at walk ⊢
      obtain ⟨query, computed, node, ancestor, eq⟩ := walk
      obtain ⟨_, last, bound⟩ := Store.getAncestor_le ancestor
      exact ⟨query, computed, node, Store.getAncestor_of_same_blocks reached shared
        (UInt64.le_trans (slotFloor anchored last) bound) ⟨_, tipHeld⟩ ancestor, eq⟩
    exact .inr (.inr ⟨pq, fun _ => root, dependent, rfl, move imported carrier,
      move targetHeld target⟩)
  have passed : peer.validateOnAttestation config vote true = .ok () := by
    apply validatePeer valid known held checkpoint clock now later
    intro gloas verified
    -- Trace the payload to an earlier envelope. Its block persists up to observation.
    rcases run.exists_envelope_of_verified gloas verified with old |
      ⟨event, before, envelope, _, mem, key, -, handled⟩
    · obtain ⟨_, -, -, -, fields⟩ := getForkchoiceStore_fields anchored
      simp [Store.isPayloadVerified, fields.2.1] at old
    obtain ⟨state, lookup, data, checked, -⟩ := Store.onExecutionPayloadEnvelope_ok handled
    obtain ⟨_, atFork⟩ := reached.block_of_fork held
    obtain ⟨other, stored, -⟩ := reached.blockStatesFromParents (atFork ▸ held)
    rw [← key] at stored ⊢
    obtain rfl := run.blockStates_eq anchored rfl (start receiver receiverHonest)
      (fun key left right earlier => shared key left right (run.blocks_of_le before.le earlier))
      lookup stored
    have ok := Store.onExecutionPayloadEnvelope_of_ok stored data checked
    have arrived := deliver _ (run.monotone_view sender before.le mem) late
    have payload := Store.onExecutionPayloadEnvelope_verified ok
    simpa only [ready.2 _ (.envelope arrived ok)] using payload
  -- Compute the target from the same block state, even when the receiver has a cache hit.
  obtain ⟨_, startSlot, base, computed, advanced⟩ := Store.forkedBlockStateAtEpoch_ok_iff.mp
    (run.targetState_fixedChecks anchored start senderHonest saved foundAtSource)
  obtain ⟨_, rfl⟩ := localReach.blockState_of_fork base
  obtain ⟨_, sameFork⟩ := reached.block_of_fork targetHeld
  obtain ⟨other, baseHere, -⟩ := reached.blockStatesFromParents (sameFork ▸ targetHeld)
  obtain rfl := run.blockStates_eq anchored rfl (start receiver receiverHonest) shared base baseHere
  have computedHere := Store.forkedBlockStateAtEpoch_ok_iff.mpr
    ⟨_, startSlot, baseHere, computed, advanced⟩
  obtain ⟨loaded, state, savedHere, found⟩ := Store.exists_storeTargetCheckpointState
    (target := vote.data.target) computedHere
  have same := run.targetState_fixedChecks anchored start receiverHonest savedHere found
  obtain rfl := Except.ok.inj (computedHere.symm.trans same)
  have replay : peer.onAttestation config checks vote (.block fun _ => root) =
      .ok (loaded.updateLatestMessages ids vote) := by
    by_cases before : fork < .pq
    · obtain ⟨indexed, made, signature, listed⟩ := early before
      simp [Store.onAttestation, AttestationSource.isFromBlock, before, passed, shuffled, savedHere,
        found, committees, made, signature, listed, bind, Except.bind, Except.mapError, pure,
        Except.pure, peer]
    · simp [Store.onAttestation, AttestationSource.isFromBlock, before, passed, shuffled, savedHere,
        found, committees, indices, nonempty, bind, Except.bind, Except.mapError, pure, Except.pure,
        peer]
  have hasRoot : peer.blocks.contains root = true := by
    simp [peer, Std.TreeMap.contains_eq_isSome_getElem?, imported]
  have fixed := ready.2 _
    (.blockAttestation delivered (reached.root imported) hasRoot carried replay)
  rw [fixed] at replay
  refine ⟨⟨fun _ => present, fun _ => ⟨_, replay⟩⟩, fun _ => ⟨replay, ?_⟩⟩
  obtain ⟨_, ids, lookup, rest⟩ := retained anchored start receiverHonest delivered carried replay
  rw [← fixed] at lookup
  obtain rfl := Except.ok.inj (found.symm.trans lookup)
  exact ⟨target, ids, updated.symm ▸ foundAtSource, fixed ▸ found, rest⟩

end EthLib.Consensus
