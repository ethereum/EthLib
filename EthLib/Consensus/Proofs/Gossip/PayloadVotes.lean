module

public import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
public import EthLib.Consensus.Proofs.Gossip.Message
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.PayloadVotes
import EthLib.Consensus.Proofs.ForkChoice.StoreReads
import EthLib.Consensus.Proofs.Gossip.Payload
import EthLib.Consensus.Proofs.PayloadTimeliness
import EthLib.Cryptography.Proofs.Bls.Security.PopRefinement

/-!
# Payload votes from gossip in any arrival order

A wire message sets both votes at every position of its validator in the named block's committee.

The store clock must be at the slot of the message, and the anchor block at the slot of its state.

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

/-- A signature that gossip verifies passes the wire check as a one-key aggregate. -/
theorem Store.validatePtcMessage_of_isValidSignatureAtSlot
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
  -- Gossip and the wire check sign the same root, even for a validator with several positions.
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

/-- The wire handler takes a vote that gossip accepts in its slot and writes both bits. -/
theorem Store.Reachable.onPayloadAttestationMessage_of_accept
    -- The store comes from the fork choice handlers.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Gossip accepts the message with BLS checks.
    (accepted : validatePayloadAttestationMessage config .bls seen store gloas m time =
      .ok .accept)
    -- The store clock is in the slot of the vote.
    (current : store.getCurrentSlot config = .ok m.data.slot) :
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
  obtain ⟨_, s, _, ptc, known, atSlot, held, found, seats, member, signed⟩ :=
    exists_mem_ptc_of_validatePayloadAttestationMessage_eq_accept accepted
  obtain ⟨i, inside, seat⟩ := List.getElem_of_mem member
  have position : (⟨i, by simpa using inside⟩ : Fin preset.PTC_SIZE.toNat) ∈
      ptcPositions ptc m.validatorIndex := by simp [ptcPositions, ← seat]
  -- Reachability supplies both vote maps for this block.
  obtain ⟨after, recorded⟩ :=
    reachable.recordPtcVotes_ok held gloas (ptcPositions ptc m.validatorIndex)
  refine ⟨s, ptc, after, held, seats, List.ne_nil_of_mem position, ?_, recorded⟩
  obtain ⟨first, rest, positions⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem position)
  have valid := Store.validatePtcMessage_of_isValidSignatureAtSlot first.pos found signed current
  -- Gossip checked the block's slot, and a reachable store keeps each state at its block's slot.
  have same : m.data.slot = s.slot := by
    rw [reachable.blockState_slot_eq anchorSlot known held, atSlot]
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

/-- The key of every accepted message is absent from the record on entry. -/
private theorem fresh_of_mem
    (batch : AcceptedPayloadVotes config store gloas seen messages finalSeen)
    (member : m ∈ messages) :
    (m.data.slot, m.validatorIndex) ∉ seen.payloadAttestationValidators := by
  induction batch with
  | nil => contradiction
  | cons accepted tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · unfold validatePayloadAttestationMessage at accepted
      obtain ⟨-, accepted⟩ := ValidationResult.andThenM_eq_ok_accept.mp accepted
      obtain ⟨fresh, -⟩ := ValidationResult.andThenM_eq_ok_accept.mp accepted
      simpa using fresh
    · exact fun h => ih later (List.mem_cons_of_mem _ h)

/-- The data of the first message in the list from a validator for this root, if any. -/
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
  exact tail.fresh_of_mem member (by rw [slots other member, signer]; exact List.mem_cons_self)

/-- Only the vote maps change during delivery, and gossip does not read them. -/
private theorem of_onlyPtcVotes {next : Store preset fork}
    (batch : AcceptedPayloadVotes config store gloas seen messages finalSeen)
    (only : Store.OnlyPtcVotes store next) :
    AcceptedPayloadVotes config next gloas seen messages finalSeen := by
  obtain ⟨_, _, rfl⟩ := only
  induction batch with
  | nil => exact .nil
  | cons ok _ ih => exact .cons ok ih

/-- How the two vote maps after delivery relate to those before. -/
structure Recorded (config : Config) (gloas : .glamsterdam ≤ fork)
    (messages : List PayloadAttestationMessage) (before after : Store preset fork) : Prop where
  /-- The rest of the store stays the same. -/
  only : Store.OnlyPtcVotes before after
  /-- Both maps keep their entries at roots outside the batch. -/
  other : ∀ root, (∀ m ∈ messages, m.data.beaconBlockRoot ≠ root) →
    (after.payloadTimelinessVote gloas)[root]? = (before.payloadTimelinessVote gloas)[root]? ∧
    (after.payloadDataAvailabilityVote gloas)[root]? =
      (before.payloadDataAvailabilityVote gloas)[root]?
  /-- Each sender holds a position, and both its bits are set at every position it holds. -/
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
    -- The committee of the first vote, followed by the two resulting stores.
    {ptc : PayloadTimelinessCommittee preset} {next after : Store preset fork}
    -- The store holds the state of the first vote's block.
    (held : store.blockStates[m.data.beaconBlockRoot]? = some state)
    -- The message is for the slot of that state.
    (same : m.data.slot = state.slot)
    -- The state supplies the committee of that slot.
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
    · -- The rest of the batch has no second vote by this validator, even with several positions.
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
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The store clock is in the slot of each message, so the batch has one slot.
    (current : ∀ m ∈ messages, store.getCurrentSlot config = .ok m.data.slot) :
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
      obtain ⟨s, ptc, next, held, read, member, step, write⟩ :=
        reachable.onPayloadAttestationMessage_of_accept anchorSlot accepted now
      have fresh := tail.voteFor_eq_none fun other member =>
        Except.ok.inj ((later other member).symm.trans now)
      -- The next check reads the same clock, blocks and keys.
      have only := Store.onPayloadAttestationMessage_onlyPtcVotes step
      obtain ⟨after, run, result⟩ := ih (tail.of_onlyPtcVotes only)
        (.payloadAttestation reachable step)
        (by rw [(Store.onPayloadAttestationMessage_sameClock step).getCurrentSlot]; exact later)
      -- Gossip checked the block's slot, which is also the slot of the named state.
      obtain ⟨_, _, _, _, known, atSlot, held', -⟩ :=
        exists_mem_ptc_of_validatePayloadAttestationMessage_eq_accept accepted
      cases held.symm.trans held'
      have same : m.data.slot = s.slot := by
        rw [reachable.blockState_slot_eq anchorSlot known held, atSlot]
      rw [same] at read
      refine ⟨after, ?_, Recorded.cons held same read member write fresh result⟩
      rw [List.foldlM_cons, step]
      exact run

/-- Count the committee positions whose first vote in the list for this root reports a value. -/
def votedPositions (messages : List PayloadAttestationMessage) (root : Root)
    (ptc : PayloadTimelinessCommittee preset) (bit : PayloadAttestationData → Bool)
    (value : Bool) : Nat :=
  ptc.toList.countP fun index => (voteFor messages root index).map bit == some value

/-- With empty votes and a verified payload, each decision counts its own positions. -/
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
    (verified : store.isPayloadVerified gloas root = true)
    -- The value that the decisions ask about.
    (value : Bool) :
    -- Timeliness requires more than half the positions to report this payload presence.
    after.payloadTimeliness gloas root value =
        .ok (decide (ptcThreshold preset <
          votedPositions messages root ptc (·.payloadPresent) value)) ∧
      -- The same strict threshold applies separately to blob data.
      after.payloadDataAvailability gloas root value =
        .ok (decide (ptcThreshold preset <
          votedPositions messages root ptc (·.blobDataAvailable) value)) := by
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
  simp [ptcMajority, votedPositions, Vector.toList_map, List.countP_map, Function.comp_def]

end AcceptedPayloadVotes

/-! ## Which vote wins each key -/

namespace PayloadVoteReceiver

open AcceptedPayloadVotes

variable (r : PayloadVoteReceiver preset gloas) (initial : Seen)
  (raw : List PayloadAttestationMessage)

/-- Dispatch gives a batch for the wire, in order, drawn from the initial candidates. -/
theorem dispatch_accepted :
    let result := r.dispatch initial raw
    AcceptedPayloadVotes r.config r.store gloas initial result.1 result.2 ∧
      result.1.Sublist (raw.filter (r.passes initial)) := by
  induction raw generalizing initial with
  | nil => exact ⟨.nil, .slnil⟩
  | cons m rest ih =>
    simp only [dispatch_cons, List.filter_cons]
    split
    · rename_i passed
      have ok : validatePayloadAttestationMessage r.config .bls initial r.store gloas m
          r.time = .ok .accept :=
        Base.toOption_eq_some (of_decide_eq_true passed)
      obtain ⟨batch, sub⟩ := ih (initial.recordPayloadAttestationMessage m)
      refine ⟨.cons ok batch, .cons_cons _ (sub.trans ?_)⟩
      -- A new key can only remove candidates.
      have eq : rest.filter (r.passes (initial.recordPayloadAttestationMessage m)) =
          (rest.filter (r.passes initial)).filter fun other =>
            decide ((other.data.slot, other.validatorIndex) ≠ (m.data.slot, m.validatorIndex)) := by
        rw [List.filter_filter]
        exact List.filter_congr fun other _ => by rw [passes_record, Bool.and_comm]
      rw [eq]
      exact List.filter_sublist
    · exact ih initial

/-- Every initial candidate has the exact slot that the wire handler requires. -/
def Current : Prop :=
  ∀ m ∈ raw, r.passes initial m → r.store.getCurrentSlot r.config = .ok m.data.slot

/-- Candidates of one member, including those for other blocks. -/
def candidates (index : ValidatorIndex) : List PayloadAttestationMessage :=
  raw.filter fun m => r.passes initial m && m.validatorIndex == index

/-- The first candidate wins even if it votes for another root. -/
theorem voteFor_dispatch (current : r.Current initial raw) (root : Root)
    (index : ValidatorIndex) :
    voteFor (r.dispatch initial raw).1 root index =
      (((r.candidates initial raw index).head?).filter fun m =>
        m.data.beaconBlockRoot == root).map (·.data) := by
  induction raw generalizing initial with
  | nil => rfl
  | cons m rest ih =>
    have later : r.Current initial rest := fun x mem => current x (.tail _ mem)
    rw [dispatch_cons]
    by_cases pass : r.passes initial m = true
    · rw [ite_eq_left pass]
      have tail : r.Current (initial.recordPayloadAttestationMessage m) rest := by
        intro x mem hx
        rw [passes_record] at hx
        exact later x mem (Bool.and_eq_true_iff.mp hx).2
      -- At a single slot the new key suppresses exactly the candidates of this member.
      have left : r.candidates (initial.recordPayloadAttestationMessage m) rest index =
          if m.validatorIndex = index then [] else r.candidates initial rest index := by
        unfold candidates
        split
        · rename_i same
          apply List.filter_eq_nil_iff.mpr
          intro x mem hx
          simp only [passes_record, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
          have slot := Except.ok.inj ((later x mem hx.1.2).symm.trans
            (current m (.head _) pass))
          exact hx.1.1 (Prod.ext slot (hx.2.trans same.symm))
        · rename_i ne
          apply List.filter_congr
          intro x _
          by_cases same : x.validatorIndex = index
          · simp [passes_record, same, Ne.symm ne]
          · simp only [beq_eq_false_iff_ne.mpr same, Bool.and_false]
      have next := ih _ tail
      rw [left] at next
      by_cases same : m.validatorIndex = index
      · rw [ite_eq_left same] at next
        by_cases target : m.data.beaconBlockRoot = root
        · simp [voteFor, candidates, pass, same, target]
        · simpa [voteFor, candidates, pass, same, target, Option.filter] using next
      · rw [ite_eq_right same] at next
        simpa [voteFor, candidates, same] using next
    · simpa [pass, candidates] using ih initial later

/-! ## Support across arrival orders -/

variable (root : Root) (ptc : PayloadTimelinessCommittee preset)
  (bit : PayloadAttestationData → Bool) (value : Bool)

/-- A vote supports the queried value only at the block it names. -/
def supports (m : PayloadAttestationMessage) : Bool :=
  m.data.beaconBlockRoot == root && bit m.data == value

/-- Count positions with at least one candidate and no competing candidate. -/
def minimumSupport : Nat :=
  ptc.toList.countP fun index =>
    let votes := r.candidates initial raw index
    !votes.isEmpty && votes.all (supports root bit value)

/-- Count positions with at least one candidate for the queried root and value. -/
def maximumSupport : Nat :=
  ptc.toList.countP fun index =>
    (r.candidates initial raw index).any (supports root bit value)

/-- Count the winners by position, so a repeated member contributes all its positions together. -/
private theorem votedPositions_dispatch (current : r.Current initial raw) :
    votedPositions (r.dispatch initial raw).1 root ptc bit value =
      ptc.toList.countP fun index =>
        (r.candidates initial raw index).head?.any (supports root bit value) := by
  apply List.countP_congr
  intro index _
  rw [voteFor_dispatch r initial raw current]
  cases (r.candidates initial raw index).head? with
  | none => simp
  | some m =>
    by_cases same : m.data.beaconBlockRoot = root <;> simp [Option.filter, supports, same]

private theorem current_perm {order : List PayloadAttestationMessage}
    (current : r.Current initial raw) (perm : order.Perm raw) : r.Current initial order :=
  fun m mem => current m (perm.mem_iff.mp mem)

/-- Every order gives support between the forced and possible counts. -/
theorem support_bounds
    -- The wire clock agrees with all candidates.
    (current : r.Current initial raw)
    -- The order preserves all arrivals, including repetitions.
    {order : List PayloadAttestationMessage} (perm : order.Perm raw) :
    -- Only the messages accepted in this order count.
    let count := votedPositions (r.dispatch initial order).1 root ptc bit value
    -- All positions without a competing candidate contribute if they have a candidate.
    r.minimumSupport initial raw root ptc bit value ≤ count ∧
      -- Only positions with a supporting candidate can contribute.
      count ≤ r.maximumSupport initial raw root ptc bit value := by
  dsimp only
  rw [votedPositions_dispatch r initial order root ptc bit value
    (r.current_perm initial raw current perm)]
  have same (i : ValidatorIndex) :
      (r.candidates initial order i).Perm (r.candidates initial raw i) := perm.filter _
  constructor
  · apply List.countP_mono_left
    intro i _ forced
    obtain ⟨nonempty, all⟩ := Bool.and_eq_true_iff.mp forced
    cases h : r.candidates initial order i with
    | nil =>
      have empty := (same i).symm
      rw [h, List.perm_nil] at empty
      simp [empty] at nonempty
    | cons m rest =>
      exact List.all_eq_true.mp all m ((same i).mem_iff.mp (by rw [h]; exact .head _))
  · apply List.countP_mono_left
    intro i _ won
    cases h : r.candidates initial order i with
    | nil => simp [h] at won
    | cons m rest =>
      rw [h] at won
      exact List.any_eq_true.mpr ⟨m, (same i).mem_iff.mp (by rw [h]; exact .head _), won⟩

/-- Bring one class of arrivals to the front without dropping any message. -/
private def prefer {α : Type} (p : α → Bool) (xs : List α) : List α :=
  xs.filter p ++ xs.filter (fun x => !p x)

/-- Putting a member's preferred reports first selects one exactly when there is one. -/
private theorem prefer_any {α : Type} (p : α → Bool) (xs : List α) :
    (prefer p xs).head?.any p = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases yes : p x
    · simp [prefer, yes]
    · unfold prefer at *
      cases h : xs.filter p <;> simp [h, yes] at ih ⊢
      · simpa using h
      · exact ih

/-- Putting competing reports first leaves just the members forced to support the value. -/
private theorem prefer_against {α : Type} (p : α → Bool) (xs : List α) :
    (prefer (fun x => !p x) xs).head?.any p = (!xs.isEmpty && xs.all p) := by
  have other := prefer_any (fun x => !p x) xs
  have same := List.filter_append_perm (fun x => !p x) xs
  change (prefer (fun x => !p x) xs).Perm xs at same
  cases h : prefer (fun x => !p x) xs with
  | nil =>
    rw [h] at same
    rw [List.perm_nil.mp same.symm]
    rfl
  | cons x rest =>
    have nonempty : xs ≠ [] := by
      intro empty
      rw [empty] at h
      contradiction
    rw [h] at other
    simpa [List.isEmpty_eq_false_iff.mpr nonempty, List.not_any_eq_all_not] using
      congrArg Bool.not other

/-- Putting a class first in the raw list does the same in every member's candidate list. -/
private theorem candidates_prefer (p : PayloadAttestationMessage → Bool) (i : ValidatorIndex) :
    r.candidates initial (prefer p raw) i = prefer p (r.candidates initial raw i) := by
  simp only [prefer, candidates, List.filter_append, List.filter_filter, Bool.and_comm]

/-- Each bound is attained by an order of the full raw list, separately for each bit and value. -/
theorem support_attained
    -- The wire clock agrees with all candidates.
    (current : r.Current initial raw) :
    -- Some arrival order gives exactly the minimum support.
    (∃ order, List.Perm order raw ∧
      votedPositions (r.dispatch initial order).1 root ptc bit value =
        r.minimumSupport initial raw root ptc bit value) ∧
    -- Some arrival order gives exactly the maximum support.
    (∃ order, List.Perm order raw ∧
      votedPositions (r.dispatch initial order).1 root ptc bit value =
        r.maximumSupport initial raw root ptc bit value) := by
  let p := supports root bit value
  have perm (q : PayloadAttestationMessage → Bool) : (prefer q raw).Perm raw :=
    List.filter_append_perm q raw
  constructor
  · refine ⟨_, perm (fun x => !p x), ?_⟩
    rw [votedPositions_dispatch r initial _ root ptc bit value
      (r.current_perm initial raw current (perm _))]
    simp only [minimumSupport, candidates_prefer, p, prefer_against]
  · refine ⟨_, perm p, ?_⟩
    rw [votedPositions_dispatch r initial _ root ptc bit value
      (r.current_perm initial raw current (perm _))]
    simp only [maximumSupport, candidates_prefer, p, prefer_any]

/-! ## Decisions after delivery -/

/-- Deliver exactly the accepted messages through the wire handler, in dispatch order. -/
def deliver : Except ForkChoiceError (Store preset fork) :=
  (r.dispatch initial raw).1.foldlM
    (fun s m => s.onPayloadAttestationMessage r.config .bls gloas m false) r.store

/-- A reachable receiver with a verified payload and no votes yet for its block. -/
structure Ready : Prop where
  /-- The anchor block and its state share a slot. -/
  reachable : ∃ s b, Store.Reachable r.config s b r.store ∧ b.slot = s.slot
  /-- Each vote that passes on the starting record is for the current slot. -/
  current : r.Current initial raw
  /-- The target block's state supplies the committee. -/
  committee : ∃ s, r.store.blockStates[root]? = some s ∧
    getPtc r.config s gloas s.slot = .ok ptc
  /-- The receiver has verified the target payload. -/
  verified : r.store.isPayloadVerified gloas root = true
  /-- No position has reported timeliness. -/
  timely : (r.store.payloadTimelinessVote gloas)[root]? = some (Vector.replicate _ none)
  /-- No position has reported data availability. -/
  available : (r.store.payloadDataAvailabilityVote gloas)[root]? = some (Vector.replicate _ none)

/-- Every arrival order gives a successful wire run and the two strict majority tests. -/
theorem deliver_majorities
    -- The receiver starts with empty votes for a verified payload.
    (ready : r.Ready initial raw root ptc)
    -- Deliver the same raw messages in any order.
    {order : List PayloadAttestationMessage} (perm : order.Perm raw) :
    -- Both counts use the same accepted subsequence.
    let accepted := (r.dispatch initial order).1
    -- Delivery succeeds.
    ∃ after, r.deliver initial order = .ok after ∧
      -- Each position has its sender's votes for this block, if any.
      Recorded r.config gloas accepted r.store after ∧
      -- The timeliness decision counts the payload presence bit.
      after.payloadTimeliness gloas root value =
        .ok (decide (ptcThreshold preset <
          votedPositions accepted root ptc (·.payloadPresent) value)) ∧
      -- The availability decision counts the blob data bit.
      after.payloadDataAvailability gloas root value =
        .ok (decide (ptcThreshold preset <
          votedPositions accepted root ptc (·.blobDataAvailable) value)) := by
  obtain ⟨s, b, reachable, anchor⟩ := ready.reachable
  obtain ⟨state, held, read⟩ := ready.committee
  obtain ⟨batch, sub⟩ := r.dispatch_accepted initial order
  have current := r.current_perm initial raw ready.current perm
  obtain ⟨after, run, result⟩ :=
    batch.foldlM_onPayloadAttestationMessage reachable anchor fun m mem => by
      obtain ⟨arrived, pass⟩ := List.mem_filter.mp (sub.subset mem)
      exact current m arrived pass
  exact ⟨after, run, result,
    result.majorities held read ready.timely ready.available ready.verified value⟩

/-- A strict majority in every order is equivalent to a strict majority at the minimum. -/
private theorem all_orders_iff
    -- The wire clock agrees with all candidates.
    (current : r.Current initial raw)
    -- The decision reads the store after delivery.
    (answer : Store preset fork → Except ForkChoiceError Bool)
    -- It tests the strict majority for this bit.
    (read : ∀ order, List.Perm order raw →
      (r.deliver initial order >>= answer) =
        .ok (decide (ptcThreshold preset <
          votedPositions (r.dispatch initial order).1 root ptc bit value))) :
    -- The decision succeeds in every order exactly when forced positions form a majority.
    (∀ order, List.Perm order raw → (r.deliver initial order >>= answer) = .ok true) ↔
      ptcThreshold preset < r.minimumSupport initial raw root ptc bit value := by
  constructor
  · intro every
    obtain ⟨order, perm, least⟩ := (r.support_attained initial raw root ptc bit value current).1
    have won := every order perm
    rw [read order perm, least] at won
    exact of_decide_eq_true (Except.ok.inj won)
  · intro majority order perm
    rw [read order perm, decide_eq_true (Nat.lt_of_lt_of_le majority
      (r.support_bounds initial raw root ptc bit value current perm).1)]

/-- Each bit has a strict majority in every order exactly when its forced positions suffice. -/
theorem majorities_iff
    -- The receiver starts with empty votes for a verified payload.
    (ready : r.Ready initial raw root ptc) :
    -- Test the queried payload presence in every order.
    ((∀ order, List.Perm order raw →
      (r.deliver initial order >>= fun s => s.payloadTimeliness gloas root value) = .ok true) ↔
      -- The minimum count must exceed half the committee.
      ptcThreshold preset < r.minimumSupport initial raw root ptc (·.payloadPresent) value) ∧
    -- Test the queried data availability in every order.
    ((∀ order, List.Perm order raw →
      (r.deliver initial order >>= fun s =>
        s.payloadDataAvailability gloas root value) = .ok true) ↔
      -- The minimum count must exceed half the committee.
      ptcThreshold preset < r.minimumSupport initial raw root ptc (·.blobDataAvailable) value) := by
  constructor
  · apply r.all_orders_iff initial raw root ptc _ value ready.current
    intro order perm
    obtain ⟨after, run, _, timely, _⟩ := r.deliver_majorities initial raw root ptc value ready perm
    rw [run]
    exact timely
  · apply r.all_orders_iff initial raw root ptc _ value ready.current
    intro order perm
    obtain ⟨after, run, _, _, available⟩ :=
      r.deliver_majorities initial raw root ptc value ready perm
    rw [run]
    exact available

end PayloadVoteReceiver

end EthLib.Consensus
