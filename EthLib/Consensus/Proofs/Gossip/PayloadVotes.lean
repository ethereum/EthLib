module

public import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
public import EthLib.Consensus.Proofs.Gossip.Message
import EthLib.Consensus.Proofs.ForkChoice.PayloadVotes
import EthLib.Consensus.Proofs.ForkChoice.StoreReads
import EthLib.Consensus.Proofs.Gossip.Payload
import EthLib.Consensus.Proofs.PayloadTimeliness
import EthLib.Cryptography.Proofs.Bls.Security.PopRefinement

/-!
# Votes from accepted payload attestation messages

A wire message sets both votes at every position of its validator in the named block's committee.

The store clock and the state of that block must both be at the slot of the message.

[EIP-7732, Fork-Choice changes][epbs] sets both thresholds at half the committee size.

[epbs]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Cryptography.Bls Networking.Gossip

variable {preset : Preset} {fork : Fork} {config : Config} {gloas : .glamsterdam ≤ fork}
  {store : Store preset fork} {anchorState state : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {seen : Seen} {m : PayloadAttestationMessage}
  {time : UInt64}

/-- The wire check uses the gossip signature as a one-key aggregate. -/
private theorem validatePtcMessage_of_signature
    -- The validator of the message and the bound for the one signer.
    {validator : Validator} (bound : 0 < preset.PTC_SIZE.toNat)
    -- The voted state holds the key of the validator.
    (found : state.validators.data[m.validatorIndex.toNat]? = some validator)
    -- Gossip verified the signature with that key in the domain of the committee.
    (signed : isValidSignatureAtSlot config .bls state DOMAIN_PTC_ATTESTER m.data.slot
      m.data validator.pubkey m.signature = .ok true)
    -- The clock of the receiver is in the voted slot.
    (current : store.getCurrentSlot config = .ok m.data.slot) :
    -- The wire check passes.
    store.validatePtcMessage config .bls state m bound = .ok () := by
  unfold isValidSignatureAtSlot isValidSignatureAtEpoch at signed
  obtain ⟨domain, domained, signed⟩ := bind_ok_iff.mp signed
  obtain ⟨root, rooted, verified⟩ := bind_ok_iff.mp signed
  -- Both checks use the same signing root, even for a validator with several positions.
  have valid : isValidIndexedPayloadAttestation config .bls state
      { attestingIndices := ⟨#[m.validatorIndex], by simpa using Nat.succ_le_of_lt bound⟩
        data := m.data, signature := m.signature } = .ok true := by
    refine isValidIndexedPayloadAttestation_eq_ok_true_iff.mpr
      ⟨by simp, by simp, ?_, domain, root, mapError_ok_iff.mp domained,
        mapError_ok_iff.mp rooted, ?_⟩
    · simpa using (Array.getElem?_eq_some_iff.mp found).choose
    · simp only [pure, Except.pure, Except.ok.injEq, SignatureChecks.bls] at verified
      simp only [List.filterMap_cons, found, Option.map_some,
        List.filterMap_nil, List.toArray, SignatureChecks.bls]
      -- Fast aggregate verification with one key is ordinary verification (BLS draft-04, §3.3.4).
      rw [← Security.byteFastAggregateVerify_hashPoint]
      simpa [Security.byteFastAggregateVerify_singleton, Security.byteVerify_hashPoint]
        using verified
  simp only [Store.validatePtcMessage, current, bind, Except.bind, ne_eq, not_true_eq_false,
    ite_false, valid, Except.mapError, pure, Except.pure]
  rfl

/-- A vote that gossip accepts at the block state's slot writes both bits on the wire. -/
theorem Store.Reachable.onPayloadAttestationMessage_of_accept
    -- The store comes from the fork choice handlers.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Gossip accepts the message with BLS checks.
    (accepted : validatePayloadAttestationMessage config .bls seen store gloas m time =
      .ok .accept)
    -- The receiver delivers the vote in its exact slot.
    (current : store.getCurrentSlot config = .ok m.data.slot)
    -- The named state has that slot too, even if the vote names the anchor.
    (aligned : ∀ s, store.blockStates[m.data.beaconBlockRoot]? = some s →
      m.data.slot = s.slot) :
    -- The receiver holds the state at the voted root.
    ∃ s ptc after, store.blockStates[m.data.beaconBlockRoot]? = some s ∧
      -- The state gives the committee of the voted slot.
      getPtc config s gloas m.data.slot = .ok ptc ∧
      -- The sender holds at least one position.
      ptcPositions ptc m.validatorIndex ≠ [] ∧
      -- The wire handler succeeds.
      store.onPayloadAttestationMessage config .bls gloas m false = .ok after ∧
      -- The result records the vote at all those positions.
      store.recordPtcVotes gloas m.data (ptcPositions ptc m.validatorIndex) = .ok after := by
  obtain ⟨_, s, _, ptc, -, -, held, found, seats, member, signed⟩ :=
    exists_mem_ptc_of_validatePayloadAttestationMessage_eq_accept accepted
  obtain ⟨i, inside, seat⟩ := List.getElem_of_mem member
  have position : (⟨i, by simpa using inside⟩ : Fin preset.PTC_SIZE.toNat) ∈
      ptcPositions ptc m.validatorIndex := by simp [ptcPositions, ← seat]
  -- Reachability supplies both vote maps for this block.
  obtain ⟨after, recorded⟩ :=
    reachable.recordPtcVotes_ok held gloas (ptcPositions ptc m.validatorIndex)
  refine ⟨s, ptc, after, held, seats, List.ne_nil_of_mem position, ?_, recorded⟩
  obtain ⟨first, rest, positions⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem position)
  have valid := validatePtcMessage_of_signature first.pos found signed current
  have same := aligned s held
  rw [positions] at recorded
  rw [same] at seats
  simp [Store.onPayloadAttestationMessage, Store.blockState_ok_iff.mpr held, same, seats,
    positions, valid, recorded, bind, Except.bind, Except.mapError, pure, Except.pure]

/-! ## Accepted messages in order -/

/-- The votes that pass BLS gossip at one receiver, with the seen keys before and after. -/
inductive AcceptedPayloadVotes (config : Config) (store : Store preset fork)
    (gloas : .glamsterdam ≤ fork) : Seen → List PayloadAttestationMessage → Seen → Prop
  | nil {seen : Seen} : AcceptedPayloadVotes config store gloas seen [] seen
  | cons {seen finalSeen : Seen} {time : UInt64} {m : PayloadAttestationMessage}
      {rest : List PayloadAttestationMessage}
      (accepted : validatePayloadAttestationMessage config .bls seen store gloas m time =
        .ok .accept)
      (tail : AcceptedPayloadVotes config store gloas (seen.recordPayloadAttestationMessage m)
        rest finalSeen) :
      AcceptedPayloadVotes config store gloas seen (m :: rest) finalSeen

variable {messages : List PayloadAttestationMessage} {finalSeen : Seen}

namespace AcceptedPayloadVotes

/-- A batch starts with a successful gossip dispatch and continues with the keys it returned. -/
theorem cons_iff
    -- The dispatch parameters for the other gossip topics.
    (setup : Cryptography.Kzg.TrustedSetup) (blockHashOf : BlockHashOf preset fork)
    (statuses : PayloadStatuses) :
    -- The first message and the rest form an accepted batch.
    AcceptedPayloadVotes config store gloas seen (m :: messages) finalSeen ↔
      -- At some arrival time the dispatcher accepts the first message.
      ∃ time next, validateGossipMessage config .bls setup blockHashOf seen store statuses time
          (.payloadAttestationMessage gloas m) = .ok (.accept, next) ∧
        -- The rest pass with that record of seen keys.
        AcceptedPayloadVotes config store gloas next messages finalSeen := by
  constructor
  · intro batch
    cases batch with
    | cons ok tail => exact ⟨_, _, validateGossipMessage_of_accept ok rfl, tail⟩
  · rintro ⟨time, next, sent, tail⟩
    have ok := validateGossipMessage_outcome sent
    have same := validateGossipMessage_of_accept (after := seen.recordPayloadAttestationMessage m)
      ok rfl
    cases sent.symm.trans same
    exact .cons ok tail

/-- Every accepted key is new on entry and present on exit. -/
private theorem key (batch : AcceptedPayloadVotes config store gloas seen messages finalSeen)
    (member : m ∈ messages) :
    config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset m.data.slot ∧
      (m.data.slot, m.validatorIndex) ∉ seen.payloadAttestationValidators ∧
      (m.data.slot, m.validatorIndex) ∈ finalSeen.payloadAttestationValidators := by
  have keeps : ∀ {a b : Seen} {ms}, AcceptedPayloadVotes config store gloas a ms b →
      a.payloadAttestationValidators ⊆ b.payloadAttestationValidators := by
    intro a b ms votes
    induction votes with
    | nil => exact List.Subset.refl _
    | cons _ _ ih => exact fun _ h => ih (List.mem_cons_of_mem _ h)
  induction batch with
  | nil => contradiction
  | cons accepted tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · unfold validatePayloadAttestationMessage at accepted
      obtain ⟨forkOk, accepted⟩ := ValidationResult.andThenM_eq_ok_accept.mp accepted
      obtain ⟨fresh, -⟩ := ValidationResult.andThenM_eq_ok_accept.mp accepted
      exact ⟨by simpa using forkOk, by simpa using fresh, keeps tail (List.mem_cons_self)⟩
    · obtain ⟨forkOk, fresh, recorded⟩ := ih later
      exact ⟨forkOk, fun h => fresh (List.mem_cons_of_mem _ h), recorded⟩

/-- Gossip ignores a later vote with the same slot and validator, even for another root. -/
theorem ignore_duplicate
    -- The receiver has accepted this batch.
    (batch : AcceptedPayloadVotes config store gloas seen messages finalSeen)
    -- The earlier vote belongs to the batch.
    (member : m ∈ messages)
    -- The later vote has the same slot.
    {other : PayloadAttestationMessage} (slot : other.data.slot = m.data.slot)
    -- It comes from the same validator.
    (signer : other.validatorIndex = m.validatorIndex)
    -- The next dispatch may use a different store and time.
    (next : Store preset fork) (time : UInt64) (setup : Cryptography.Kzg.TrustedSetup)
    (blockHashOf : BlockHashOf preset fork) (statuses : PayloadStatuses) :
    -- It ignores the vote and keeps the record unchanged.
    validateGossipMessage config .bls setup blockHashOf finalSeen next statuses time
        (.payloadAttestationMessage gloas other) =
      .ok (.ignore "already seen payload attestation from this validator", finalSeen) := by
  obtain ⟨forkOk, -, recorded⟩ := batch.key member
  apply validateGossipMessage_of_not_accept _ rfl
  exact validatePayloadAttestationMessage_of_seen (by rw [slot]; exact forkOk)
    (by rw [slot, signer]; exact recorded)

/-- The first accepted message from a validator for this root, if any. -/
def voteFor (messages : List PayloadAttestationMessage) (root : Root) (index : ValidatorIndex) :
    Option PayloadAttestationData :=
  (messages.find? fun m => m.data.beaconBlockRoot == root && m.validatorIndex == index).map
    (·.data)

/-- The rest of the batch cannot overwrite a vote of its first signer in the same slot. -/
private theorem voteFor_eq_none
    -- The receiver already recorded the first vote.
    (tail : AcceptedPayloadVotes config store gloas (seen.recordPayloadAttestationMessage m)
      messages finalSeen)
    -- The other votes are in the slot of that vote.
    (slots : ∀ other ∈ messages, other.data.slot = m.data.slot) :
    -- No further vote of this validator can contribute.
    voteFor messages m.data.beaconBlockRoot m.validatorIndex = none := by
  unfold voteFor
  suffices messages.find? (fun other => other.data.beaconBlockRoot == m.data.beaconBlockRoot &&
      other.validatorIndex == m.validatorIndex) = none by rw [this]; rfl
  apply List.find?_eq_none.mpr
  intro other member hit
  have signer := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2
  exact (tail.key member).2.1 (by rw [slots other member, signer]; exact List.mem_cons_self)

/-- Only the vote maps change during delivery, and gossip does not read them. -/
private theorem of_onlyPtcVotes {next : Store preset fork}
    (batch : AcceptedPayloadVotes config store gloas seen messages finalSeen)
    (only : Store.OnlyPtcVotes store next) :
    AcceptedPayloadVotes config next gloas seen messages finalSeen := by
  obtain ⟨_, _, rfl⟩ := only
  induction batch with
  | nil => exact .nil
  | cons ok _ ih => exact .cons ok ih

/-- The delivery result compares the two vote maps before and after the wire calls. -/
structure Recorded (config : Config) (gloas : .glamsterdam ≤ fork)
    (messages : List PayloadAttestationMessage) (before after : Store preset fork) : Prop where
  /-- The rest of the store stays the same. -/
  only : Store.OnlyPtcVotes before after
  /-- Both maps keep their entries at roots outside the batch. -/
  other : ∀ root, (∀ m ∈ messages, m.data.beaconBlockRoot ≠ root) →
    (after.payloadTimelinessVote gloas)[root]? = (before.payloadTimelinessVote gloas)[root]? ∧
    (after.payloadDataAvailabilityVote gloas)[root]? =
      (before.payloadDataAvailabilityVote gloas)[root]?
  /-- Each sender has at least one seat and both its bits survive at every seat it holds. -/
  voted : ∀ m ∈ messages, ∃ s ptc t a,
    before.blockStates[m.data.beaconBlockRoot]? = some s ∧
    getPtc config s gloas m.data.slot = .ok ptc ∧
    ptcPositions ptc m.validatorIndex ≠ [] ∧
    (after.payloadTimelinessVote gloas)[m.data.beaconBlockRoot]? = some t ∧
    (after.payloadDataAvailabilityVote gloas)[m.data.beaconBlockRoot]? = some a ∧
    ∀ i ∈ ptcPositions ptc m.validatorIndex,
      t[i] = some m.data.payloadPresent ∧ a[i] = some m.data.blobDataAvailable
  /-- Each position takes its member's two bits for this root or keeps its prior votes. -/
  seats : ∀ {root s ptc t a}, before.blockStates[root]? = some s →
    getPtc config s gloas s.slot = .ok ptc →
    (before.payloadTimelinessVote gloas)[root]? = some t →
    (before.payloadDataAvailabilityVote gloas)[root]? = some a →
    ∃ t' a', (after.payloadTimelinessVote gloas)[root]? = some t' ∧
      (after.payloadDataAvailabilityVote gloas)[root]? = some a' ∧
      ∀ i : Fin preset.PTC_SIZE.toNat, (t'[i], a'[i]) =
        match voteFor messages root ptc[i] with
        | some data => (some data.payloadPresent, some data.blobDataAvailable)
        | none => (t[i], a[i])

/-- Prepending a wire write to the rest of the batch determines the votes at every position. -/
private theorem Recorded.cons
    -- The state and committee of the first vote, followed by the two resulting stores.
    {ptc : PayloadTimelinessCommittee preset} {next after : Store preset fork}
    -- The store holds the state of the first vote's block.
    (held : store.blockStates[m.data.beaconBlockRoot]? = some state)
    -- The message is for the slot of that state.
    (same : m.data.slot = state.slot)
    -- Read the committee at that slot.
    (read : getPtc config state gloas state.slot = .ok ptc)
    -- The first sender holds a seat.
    (member : ptcPositions ptc m.validatorIndex ≠ [])
    -- The first vote writes all its positions.
    (write : store.recordPtcVotes gloas m.data (ptcPositions ptc m.validatorIndex) = .ok next)
    -- The rest of the batch does not vote again for this member at this root.
    (fresh : voteFor messages m.data.beaconBlockRoot m.validatorIndex = none)
    -- The rest has the stated effect.
    (tail : Recorded config gloas messages next after) :
    -- The combined effect follows the first vote of each member.
    Recorded config gloas (m :: messages) store after := by
  have only := (Store.recordPtcVotes_onlyPtcVotes write).trans tail.only
  unfold Store.recordPtcVotes at write
  simp only [bind_ok_iff, Store.ptcVotes_eq_ok_iff, pure, Except.pure, Except.ok.injEq] at write
  obtain ⟨tv, ht, av, ha, rfl⟩ := write
  -- Read the rest of the batch starting from the vectors that the first vote wrote.
  obtain ⟨t', a', ft, fa, effect⟩ := tail.seats
    (t := setPtcVotes tv (ptcPositions ptc m.validatorIndex) m.data.payloadPresent)
    (a := setPtcVotes av (ptcPositions ptc m.validatorIndex) m.data.blobDataAvailable)
    held read (by simp) (by simp)
  have survives : ∀ i ∈ ptcPositions ptc m.validatorIndex,
      t'[i] = some m.data.payloadPresent ∧ a'[i] = some m.data.blobDataAvailable := by
    intro i mem
    have result := effect i
    rw [mem_ptcPositions.mp mem, fresh, setPtcVotes_get_of_mem mem,
      setPtcVotes_get_of_mem mem] at result
    exact Prod.mk.inj result
  refine ⟨only, ?_, ?_, ?_⟩
  · intro root absent
    obtain ⟨ne, rest⟩ := List.forall_mem_cons.mp absent
    obtain ⟨timely, available⟩ := tail.other root rest
    exact ⟨by simpa [getElem?_insert_root, ne] using timely,
      by simpa [getElem?_insert_root, ne] using available⟩
  · intro vote present
    rcases List.mem_cons.mp present with rfl | later
    · exact ⟨_, _, _, _, held, same ▸ read, member, ft, fa, survives⟩
    · exact tail.voted vote later
  intro root s seats t a known committee timely available
  by_cases named : m.data.beaconBlockRoot = root
  · -- At this root the state and committee are the ones that the first vote used.
    subst root
    cases held.symm.trans known
    cases read.symm.trans committee
    cases ht.symm.trans timely
    cases ha.symm.trans available
    refine ⟨t', a', ft, fa, fun i => ?_⟩
    by_cases mine : ptc[i] = m.validatorIndex
    · -- Gossip rules out a second write by this validator, even if it has several seats.
      obtain ⟨yes, data⟩ := survives i (mem_ptcPositions.mpr mine)
      rw [mine, yes, data]
      simp [voteFor]
    · -- At another member's position, only the rest of the batch can change a vote.
      have outside := mt mem_ptcPositions.mp mine
      rw [effect i, setPtcVotes_get_of_not_mem outside, setPtcVotes_get_of_not_mem outside]
      unfold voteFor
      rw [List.find?_cons_of_neg (by simpa using Ne.symm mine)]
  · -- A write for another root preserves both input vectors.
    obtain ⟨t', a', ft, fa, effect⟩ := tail.seats known committee
      (by simpa [getElem?_insert_root, named] using timely)
      (by simpa [getElem?_insert_root, named] using available)
    exact ⟨t', a', ft, fa, fun i => by simpa [voteFor, named] using effect i⟩

/-- Delivering the accepted votes in order succeeds and records exactly their seat votes. -/
theorem foldlM_onPayloadAttestationMessage
    -- The batch contains the votes that passed BLS gossip in order.
    (batch : AcceptedPayloadVotes config store gloas seen messages finalSeen)
    -- The handlers built the receiver's store.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- Delivery is in each message's slot, independently of the gossip clock tolerance.
    (current : ∀ m ∈ messages, store.getCurrentSlot config = .ok m.data.slot)
    -- Each named block state has the voted slot, including the anchor if named.
    (aligned : ∀ m ∈ messages, ∀ s, store.blockStates[m.data.beaconBlockRoot]? = some s →
      m.data.slot = s.slot) :
    -- The fold of wire calls succeeds.
    ∃ after, messages.foldlM (fun s m => s.onPayloadAttestationMessage config .bls gloas m false)
        store = .ok after ∧
      -- Only the votes at the senders' positions change.
      Recorded config gloas messages store after := by
  induction messages generalizing store seen with
  | nil =>
    refine ⟨store, rfl, .refl _, fun _ _ => ⟨rfl, rfl⟩, by simp, ?_⟩
    exact fun _ _ t a => ⟨_, _, t, a, fun _ => rfl⟩
  | cons m rest ih =>
    cases batch with
    | cons accepted tail =>
      obtain ⟨now, later⟩ := List.forall_mem_cons.mp current
      obtain ⟨slot, slots⟩ := List.forall_mem_cons.mp aligned
      obtain ⟨s, ptc, next, held, read, member, step, write⟩ :=
        reachable.onPayloadAttestationMessage_of_accept accepted now slot
      have fresh := tail.voteFor_eq_none fun other member =>
        Except.ok.inj ((later other member).symm.trans now)
      -- The next check reads the same clock, blocks and keys.
      have only := Store.onPayloadAttestationMessage_onlyPtcVotes step
      obtain ⟨after, run, result⟩ := ih (tail.of_onlyPtcVotes only)
        (.payloadAttestation reachable step)
        (by rw [(Store.onPayloadAttestationMessage_sameClock step).getCurrentSlot]; exact later)
        (by rw [only.frame.2.2]; exact slots)
      rw [slot s held] at read
      refine ⟨after, ?_,
        Recorded.cons held (slot s held) read member write fresh result⟩
      rw [List.foldlM_cons, step]
      exact run

/-- Count the committee positions whose accepted message reports a positive bit. -/
def positiveSeats (messages : List PayloadAttestationMessage) (root : Root)
    (ptc : PayloadTimelinessCommittee preset) (bit : PayloadAttestationData → Bool) : Nat :=
  ptc.toList.countP fun index => (voteFor messages root index).map bit == some true

/-- With empty votes and a verified payload, each decision counts its own positive positions. -/
theorem Recorded.majorities
    -- Delivery produced this store for the batch.
    {after : Store preset fork} (result : Recorded config gloas messages store after)
    -- The block root and the committee of its slot.
    {root : Root} {ptc : PayloadTimelinessCommittee preset}
    -- The receiver holds the state of the block.
    (held : store.blockStates[root]? = some state)
    -- The block state supplies the committee.
    (read : getPtc config state gloas state.slot = .ok ptc)
    -- The timeliness votes start empty.
    (timely : (store.payloadTimelinessVote gloas)[root]? = some (Vector.replicate _ none))
    -- The data availability votes also start empty.
    (available : (store.payloadDataAvailabilityVote gloas)[root]? = some (Vector.replicate _ none))
    -- The receiver has verified the payload.
    (verified : store.isPayloadVerified gloas root = true) :
    -- Timeliness requires more than half the positions to report the payload present.
    after.payloadTimeliness gloas root true =
        .ok (decide (ptcThreshold preset < positiveSeats messages root ptc (·.payloadPresent))) ∧
      -- The same strict threshold applies separately to blob data.
      after.payloadDataAvailability gloas root true =
        .ok (decide (ptcThreshold preset <
          positiveSeats messages root ptc (·.blobDataAvailable))) := by
  obtain ⟨t, a, ft, fa, effect⟩ := result.seats held read timely available
  have kept : after.isPayloadVerified gloas root = true := by
    obtain ⟨_, _, rfl⟩ := result.only
    exact verified
  -- Mapping over the committee keeps repeated indices and leaves an absent vote empty.
  have votes : t = ptc.map (fun v => (voteFor messages root v).map (·.payloadPresent)) ∧
      a = ptc.map (fun v => (voteFor messages root v).map (·.blobDataAvailable)) := by
    constructor <;> apply Vector.ext <;> intro i hi <;>
      have h := effect ⟨i, hi⟩ <;>
      simp only [Vector.getElem_map, Vector.getElem_replicate, Fin.getElem_fin] at h ⊢ <;>
      cases hvote : voteFor messages root ptc[i] <;>
      simp only [hvote, Option.map, Prod.mk.injEq] at h ⊢ <;> tauto
  rw [Store.payloadTimeliness_of_verified ft kept,
    Store.payloadDataAvailability_of_verified fa kept, votes.1, votes.2]
  simp [ptcMajority, positiveSeats, Vector.toList_map, List.countP_map, Function.comp_def]

end AcceptedPayloadVotes

end EthLib.Consensus
