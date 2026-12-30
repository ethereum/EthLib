module

public import EthLib.Base.Except
public import EthLib.Consensus.Gossip.Message
public import EthLib.Consensus.Proofs.Gossip.Sidecar
import EthLib.Base.Proofs.List
import EthLib.Consensus.Proofs.Gossip.Payload
import Mathlib.Data.List.Induction

/-!
# Proofs: the dispatch of a gossip message to the rules of its topic

The outcome of the dispatch is the outcome of the validator of the topic.

A message that is ignored or rejected leaves the messages seen as they were.

A valid message adds its keys, and those keys can always be computed.

So the dispatch fails only when the validator of the topic fails.

After a run of votes on payloads, the checks ignore a later vote with the key of an accepted one.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Networking.Gossip Cryptography.Kzg

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {setup : TrustedSetup} {blockHashOf : BlockHashOf preset fork} {seen : Seen} {store : Store preset
      fork} {statuses : PayloadStatuses}
  {currentTimeMs : UInt64} {message : GossipMessage preset fork}

/-- The outcome of the dispatch is the outcome of the validator of the topic. -/
theorem validateGossipMessage_outcome {outcome : ValidationResult} {after : Seen}
    (dispatched : validateGossipMessage config checks setup blockHashOf seen store statuses
        currentTimeMs
      message = .ok (outcome, after)) :
    message.validate config checks setup blockHashOf seen store statuses currentTimeMs = .ok outcome
        := by
  unfold validateGossipMessage at dispatched
  cases h : message.validate config checks setup blockHashOf seen store statuses currentTimeMs with
  | error e => simp [h, bind, Except.bind] at dispatched
  | ok o =>
    simp only [h, bind, Except.bind] at dispatched
    split at dispatched
    · cases r : message.recordSeen config checks store seen <;>
        simp_all [pure, Except.pure]
    · simp_all [pure, Except.pure]

/-- A message that its topic ignores or rejects leaves the messages seen as they were. -/
theorem validateGossipMessage_of_not_accept {outcome : ValidationResult}
    -- The rules of the topic give the outcome `outcome`.
    (validated : message.validate config checks setup blockHashOf seen store statuses currentTimeMs
        =
      .ok outcome)
    -- The outcome is not an acceptance.
    (notAccepted : outcome.isAccept = false) :
    -- The dispatch gives that outcome, and the messages seen stay `seen`.
    validateGossipMessage config checks setup blockHashOf seen store statuses currentTimeMs message
        =
      .ok (outcome, seen) := by
  simp [validateGossipMessage, validated, notAccepted, bind, Except.bind, pure, Except.pure]

/-- A message that its topic accepts adds its keys to the messages seen. -/
theorem validateGossipMessage_of_accept {after : Seen}
    -- The rules of the topic accept the message.
    (validated : message.validate config checks setup blockHashOf seen store statuses currentTimeMs
        =
      .ok .accept)
    -- Adding the keys of the message to `seen` gives `after`.
    (recorded : message.recordSeen config checks store seen = .ok after) :
    -- The dispatch accepts the message, and the messages seen become `after`.
    validateGossipMessage config checks setup blockHashOf seen store statuses currentTimeMs message
        =
      .ok (.accept, after) := by
  simp [validateGossipMessage, validated, recorded, ValidationResult.isAccept, bind, Except.bind,
    pure, Except.pure]

/-- A chain of checks that accepts runs its next checks, and they accept. -/
private theorem next_of_andThenM {ε : Type} {first : ValidationResult}
    {next : Unit → Except ε ValidationResult}
    (accepted : first.andThenM next = .ok .accept) : next () = .ok .accept :=
  (ValidationResult.andThenM_eq_ok_accept.mp accepted).2

/-- The keys of a message that its topic accepts can always be recorded.

Before Electra an accepted attestation has an attester, since its checks find one.

The root of the data of an accepted aggregate was computed by its checks. -/
theorem GossipMessage.recordSeen_of_accept
    (validated : message.validate config checks setup blockHashOf seen store statuses currentTimeMs
        =
      .ok .accept) :
    ∃ after, message.recordSeen config checks store seen = .ok after := by
  cases message with
  | beaconAttestation early attestation subnetId =>
    simp only [GossipMessage.validate, validateBeaconAttestation] at validated
    have h1 := next_of_andThenM validated
    obtain ⟨time, -, hA⟩ := bind_ok_iff.mp h1
    obtain ⟨state, head, h2⟩ := bind_ok_iff.mp (next_of_andThenM (next_of_andThenM hA))
    obtain ⟨subnet, -, hS⟩ := bind_ok_iff.mp (next_of_andThenM h2)
    obtain ⟨committee, committeeOf, h5⟩ :=
      bind_ok_iff.mp (next_of_andThenM (next_of_andThenM hS))
    have h6 := next_of_andThenM h5
    cases attesterOf : firstAttester committee attestation.aggregationBits.bits with
    | none => rw [attesterOf] at h6; cases h6
    | some attester =>
      refine ⟨seen.recordAttestation attestation.data.target.epoch attester, ?_⟩
      simp only [GossipMessage.recordSeen, beaconAttestationAttester, head, bind, Except.bind]
      cases h : getBeaconCommittee state attestation.data.slot attestation.data.index with
      | error e => rw [h] at committeeOf; cases committeeOf
      | ok c =>
        rw [h] at committeeOf
        cases committeeOf
        simp only [Except.mapError, attesterOf]
        rfl
  | aggregateAndProof signed =>
    simp only [GossipMessage.recordSeen]
    cases rootOf : Serialization.Ssz.SszType.hashTreeRoot signed.message.aggregate.data with
    | ok root => exact ⟨seen.recordAggregateAndProof signed root, rfl⟩
    | error e =>
      exfalso
      have inCommittee : ∀ index, validateAggregateInCommittee config checks seen store statuses
          signed index currentTimeMs ≠ .ok .accept := by
        intro index accepted
        simp only [validateAggregateInCommittee] at accepted
        obtain ⟨root, hashed, -⟩ := bind_ok_iff.mp accepted
        rw [rootOf] at hashed
        cases hashed
      simp only [GossipMessage.validate, validateAggregateAndProof] at validated
      split at validated
      · have checked := next_of_andThenM validated
        split at checked
        · exact inCommittee _ checked
        · cases checked
      · exact inCommittee _ validated
  | _ => exact ⟨_, rfl⟩

/-- The dispatch fails only when the validator of the topic fails, with the same error. -/
theorem validateGossipMessage_eq_error {e : ForkChoiceError}
    (failed : validateGossipMessage config checks setup blockHashOf seen store statuses
        currentTimeMs
      message = .error e) :
    message.validate config checks setup blockHashOf seen store statuses currentTimeMs = .error e :=
        by
  unfold validateGossipMessage at failed
  cases validated : message.validate config checks setup blockHashOf seen store statuses
      currentTimeMs with
  | error e' => simp_all [bind, Except.bind]
  | ok outcome =>
    exfalso
    simp only [validated, bind, Except.bind] at failed
    split at failed
    · rename_i accepted
      have isAccept : outcome = .accept := by cases outcome <;> simp_all [ValidationResult.isAccept]
      subst isAccept
      obtain ⟨after, recorded⟩ := GossipMessage.recordSeen_of_accept validated
      simp [recorded, pure, Except.pure] at failed
    · simp [pure, Except.pure] at failed

/-! ## Votes on payloads across a run -/

/-- An arrival of a vote: the store, the time in ms and the vote. -/
private abbrev PayloadVoteEvent (preset : Preset) (fork : Fork) :=
  Store preset fork × UInt64 × PayloadAttestationMessage

/-- The vote of an arrival passes the checks of its topic on a record of messages seen. -/
private def payloadVotePasses (config : Config) (checks : SignatureChecks)
    (gloas : .glamsterdam ≤ fork) (seen : Seen) (event : PayloadVoteEvent preset fork) : Bool :=
  decide ((validatePayloadAttestationMessage config checks seen event.1 gloas event.2.2
    event.2.1).toOption = some .accept)

/-- The messages seen after the dispatch of an arrival, kept as they were on an error. -/
private def advancePayloadVote (config : Config) (checks : SignatureChecks)
    (setup : TrustedSetup) (blockHashOf : BlockHashOf preset fork)
    (statuses : PayloadStatuses) (gloas : .glamsterdam ≤ fork)
    (seen : Seen) (event : PayloadVoteEvent preset fork) : Seen :=
  ((validateGossipMessage config checks setup blockHashOf seen event.1 statuses event.2.1
    (.payloadAttestationMessage gloas event.2.2)).toOption.map Prod.snd).getD seen

/-- The record of messages seen with the keys of votes in front of its keys of votes. -/
private def prependPayloadVoteKeys (seen : Seen) (keys : List (Slot × ValidatorIndex)) : Seen :=
  { seen with payloadAttestationValidators := keys ++ seen.payloadAttestationValidators }

/-- A dispatch records the key of the vote exactly when its topic accepts it. -/
private theorem advancePayloadVote_eq {gloas : .glamsterdam ≤ fork}
    (event : PayloadVoteEvent preset fork) :
    advancePayloadVote config checks setup blockHashOf statuses gloas seen event =
      if payloadVotePasses config checks gloas seen event then
        seen.recordPayloadAttestationMessage event.2.2
      else seen := by
  unfold advancePayloadVote payloadVotePasses
  -- An error of the checks is an error of the dispatch, which keeps the record.
  cases validated : validatePayloadAttestationMessage config checks seen event.1 gloas event.2.2
      event.2.1 with
  | error e =>
    simp [validateGossipMessage, GossipMessage.validate, validated, bind, Except.bind,
      Except.toOption]
  | ok outcome =>
    -- An accepted vote records its key; any other outcome keeps the record.
    by_cases accepted : outcome = .accept
    · subst accepted
      rw [validateGossipMessage_of_accept (message := .payloadAttestationMessage gloas event.2.2)
        (after := seen.recordPayloadAttestationMessage event.2.2) validated rfl]
      rfl
    · have notAccepted : outcome.isAccept = false := by
        cases outcome <;> simp_all [ValidationResult.isAccept]
      rw [validateGossipMessage_of_not_accept
        (message := .payloadAttestationMessage gloas event.2.2) validated notAccepted]
      simp [Except.toOption, accepted]

/-- A vote that passes its checks on some record is from Gloas on. -/
private theorem gloasSlot_of_payloadVotePasses {gloas : .glamsterdam ≤ fork}
    {event : PayloadVoteEvent preset fork}
    (passes : payloadVotePasses config checks gloas seen event = true) :
    config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset event.2.2.data.slot := by
  by_cases early : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset event.2.2.data.slot
  · exact early
  -- Before Gloas the first check rejects the vote.
  simp [payloadVotePasses, validatePayloadAttestationMessage, early, rejectUnless,
    ValidationResult.andThenM, pure, Except.pure, Except.toOption] at passes

/-- Keys in front of the record turn away their votes and leave the other votes as they were. -/
private theorem payloadVotePasses_prepend {gloas : .glamsterdam ≤ fork}
    (keys : List (Slot × ValidatorIndex)) (event : PayloadVoteEvent preset fork) :
    payloadVotePasses config checks gloas (prependPayloadVoteKeys seen keys) event =
      ((event.2.2.data.slot, event.2.2.validatorIndex) ∉ keys &&
        payloadVotePasses config checks gloas seen event) := by
  by_cases mem : (event.2.2.data.slot, event.2.2.validatorIndex) ∈ keys
  -- A vote with a prepended key that passed would be from Gloas on, so it is ignored instead.
  · simp only [mem, not_true_eq_false, decide_false, Bool.false_and]
    cases passes : payloadVotePasses config checks gloas (prependPayloadVoteKeys seen keys) event
    · rfl
    · have known : (event.2.2.data.slot, event.2.2.validatorIndex) ∈
          (prependPayloadVoteKeys seen keys).payloadAttestationValidators :=
        List.mem_append.mpr (.inl mem)
      simp [payloadVotePasses, validatePayloadAttestationMessage_of_seen
        (gloasSlot_of_payloadVotePasses passes) known, Except.toOption] at passes
  -- Any other vote reads the record at a key that the prepended keys do not hold.
  · simp only [mem, not_false_eq_true, decide_true, Bool.true_and]
    unfold payloadVotePasses
    rw [validatePayloadAttestationMessage_congr_seen (other := seen)
      (by simp [prependPayloadVoteKeys, mem])]

/-- Folding the dispatch prepends the keys of the votes that it accepts, once each. -/
private theorem foldl_advancePayloadVote {gloas : .glamsterdam ≤ fork}
    (events : List (PayloadVoteEvent preset fork)) :
    events.foldl (advancePayloadVote config checks setup blockHashOf statuses gloas) seen =
      prependPayloadVoteKeys seen
        ((events.filter (payloadVotePasses config checks gloas seen)).map
          fun event => (event.2.2.data.slot, event.2.2.validatorIndex)).eraseDups.reverse := by
  induction events using List.reverseRecOn with
  | nil => rfl
  | append_singleton events event ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, advancePayloadVote_eq,
      payloadVotePasses_prepend, List.filter_append, List.map_append]
    simp only [List.mem_reverse, List.mem_eraseDups]
    cases passes : payloadVotePasses config checks gloas seen event with
    | false => simp [passes]
    -- A passing vote whose key passed earlier is ignored; a new key goes in front.
    | true =>
      simp only [List.filter_cons_of_pos passes, List.filter_nil, List.map_cons, List.map_nil,
        eraseDups_append_singleton]
      by_cases mem : (event.2.2.data.slot, event.2.2.validatorIndex) ∈
          (events.filter (payloadVotePasses config checks gloas seen)).map
            fun event => (event.2.2.data.slot, event.2.2.validatorIndex)
      · simp [mem]
      · simp [mem, prependPayloadVoteKeys, Seen.recordPayloadAttestationMessage]

/-- Running votes through gossip records the keys of the accepted votes, once each, newest first.

A vote is accepted when it passes on the starting record and no earlier accepted one has its key. -/
theorem foldl_validateGossipMessage_payloadAttestationMessage
    -- The fork is at least Gloas.
    {gloas : .glamsterdam ≤ fork}
    -- Let `initial` be the starting record of messages seen.
    (initial : Seen)
    -- Let `events` be the arrivals of votes in order: each with its store and its time in ms.
    (events : List (Store preset fork × UInt64 × PayloadAttestationMessage)) :
    -- The keys of the votes that pass their checks on `initial`, in arrival order.
    let keys := (events.filter fun event =>
      decide ((validatePayloadAttestationMessage config checks initial event.1 gloas
        event.2.2 event.2.1).toOption = some .accept)).map fun event =>
          (event.2.2.data.slot, event.2.2.validatorIndex)
    -- Dispatching the votes in turn puts those keys before the record, once each, newest first.
    events.foldl (fun seen event =>
      ((validateGossipMessage config checks setup blockHashOf seen event.1 statuses event.2.1
        (.payloadAttestationMessage gloas event.2.2)).toOption.map Prod.snd).getD seen)
      initial =
      { initial with payloadAttestationValidators :=
        keys.eraseDups.reverse ++ initial.payloadAttestationValidators } :=
  foldl_advancePayloadVote (seen := initial) events

/-- After a run of votes, the checks ignore a vote with the key of an accepted one.

They give any other vote the outcome that they give it on the starting record. -/
theorem validatePayloadAttestationMessage_after_run
    -- The fork is at least Gloas.
    {gloas : .glamsterdam ≤ fork}
    -- Let `initial` be the starting record of messages seen.
    (initial : Seen)
    -- Let `events` be the arrivals of votes in order: each with its store and its time in ms.
    (events : List (Store preset fork × UInt64 × PayloadAttestationMessage))
    -- Let `vote` be a later vote, checked on `store` at the time `time` in ms.
    (store : Store preset fork) (time : UInt64) (vote : PayloadAttestationMessage) :
    -- The record of messages seen after dispatching the votes in turn.
    let finalSeen := events.foldl (fun seen event =>
      ((validateGossipMessage config checks setup blockHashOf seen event.1 statuses event.2.1
        (.payloadAttestationMessage gloas event.2.2)).toOption.map Prod.snd).getD seen) initial
    -- The keys of the votes that pass their checks on `initial`, in arrival order.
    let keys := (events.filter fun event =>
      decide ((validatePayloadAttestationMessage config checks initial event.1 gloas
        event.2.2 event.2.1).toOption = some .accept)).map fun event =>
          (event.2.2.data.slot, event.2.2.validatorIndex)
    -- The later vote is ignored as a duplicate if its key is among them.
    validatePayloadAttestationMessage config checks finalSeen store gloas vote time =
      if (vote.data.slot, vote.validatorIndex) ∈ keys then
        .ok (.ignore "already seen payload attestation from this validator")
      -- Otherwise its checks give the outcome that they give on `initial`.
      else validatePayloadAttestationMessage config checks initial store gloas vote time := by
  intro finalSeen keys
  have run : finalSeen = prependPayloadVoteKeys initial keys.eraseDups.reverse :=
    foldl_advancePayloadVote (seen := initial) events
  rw [run]
  split
  -- A key among those of the accepted votes is in the record, so the vote is ignored.
  · rename_i mem
    obtain ⟨event, inFilter, sameKey⟩ := List.mem_map.mp mem
    have passes : payloadVotePasses config checks gloas initial event = true :=
      (List.mem_filter.mp inFilter).2
    have gloasSlot := gloasSlot_of_payloadVotePasses passes
    rw [show event.2.2.data.slot = vote.data.slot from congrArg Prod.fst sameKey] at gloasSlot
    exact validatePayloadAttestationMessage_of_seen gloasSlot
      (List.mem_append.mpr (.inl (by simpa [List.mem_eraseDups] using mem)))
  -- Any other key is absent from the prepended keys, so the record reads as the starting one.
  · rename_i fresh
    exact validatePayloadAttestationMessage_congr_seen
      (by simp [prependPayloadVoteKeys, List.mem_eraseDups, fresh])

/-! ## Payload votes at one receiver -/

/-- The fixed inputs to BLS gossip dispatch during delivery of a list of payload votes. -/
structure PayloadVoteReceiver (preset : Preset) {fork : Fork} (gloas : .glamsterdam ≤ fork) where
  config : Config
  store : Store preset fork
  time : UInt64
  setup : TrustedSetup
  blockHashOf : BlockHashOf preset fork
  statuses : PayloadStatuses

namespace PayloadVoteReceiver

variable {gloas : .glamsterdam ≤ fork} (r : PayloadVoteReceiver preset gloas)

/-- A candidate passes the topic checks on the given record of seen keys. -/
def passes (seen : Seen) (m : PayloadAttestationMessage) : Bool :=
  decide ((validatePayloadAttestationMessage r.config .bls seen r.store gloas m
    r.time).toOption = some .accept)

/-- Recording one vote removes exactly its key from the candidates. -/
theorem passes_record (seen : Seen) (m other : PayloadAttestationMessage) :
    r.passes (seen.recordPayloadAttestationMessage m) other =
      (decide ((other.data.slot, other.validatorIndex) ≠ (m.data.slot, m.validatorIndex)) &&
        r.passes seen other) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [Bool.and_eq_true, decide_eq_true_eq, List.mem_singleton] using!
    Bool.eq_iff_iff.mp <|
      payloadVotePasses_prepend (config := r.config) (checks := .bls) (gloas := gloas)
        (seen := seen) [(m.data.slot, m.validatorIndex)] (r.store, r.time, other)

/-- Dispatch every arrival and return the accepted subsequence and final record of seen keys.

On a store error the record stays unchanged. -/
def dispatch (seen : Seen) : List PayloadAttestationMessage → List PayloadAttestationMessage × Seen
  | [] => ([], seen)
  | m :: rest =>
    match validateGossipMessage r.config .bls r.setup r.blockHashOf seen r.store r.statuses
        r.time (.payloadAttestationMessage gloas m) with
    | .error _ => dispatch seen rest
    | .ok (outcome, next) =>
      let tail := dispatch next rest
      if outcome.isAccept then (m :: tail.1, tail.2) else tail

/-- A passing message enters the list and records its key before the next dispatch. -/
theorem dispatch_cons (seen : Seen) (m : PayloadAttestationMessage)
    (rest : List PayloadAttestationMessage) :
    r.dispatch seen (m :: rest) =
      if r.passes seen m then
        let tail := r.dispatch (seen.recordPayloadAttestationMessage m) rest
        (m :: tail.1, tail.2)
      else r.dispatch seen rest := by
  rw [dispatch]
  cases checked : validatePayloadAttestationMessage r.config .bls seen r.store gloas m r.time with
  | error e =>
    simp [passes, validateGossipMessage, GossipMessage.validate, checked, bind, Except.bind,
      Except.toOption]
  | ok outcome =>
    cases outcome <;>
      simp [passes, validateGossipMessage, GossipMessage.validate, GossipMessage.recordSeen,
        checked, ValidationResult.isAccept, bind, Except.bind, pure, Except.pure, Except.toOption]

end PayloadVoteReceiver

end EthLib.Consensus
