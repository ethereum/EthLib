module

public import EthLib.Base.Except
public import EthLib.Consensus.Gossip.Message
public import EthLib.Consensus.Proofs.Gossip.Sidecar
import EthLib.Consensus.Proofs.Gossip.Payload

/-!
# Proofs: the dispatch of a gossip message to the rules of its topic

The outcome of the dispatch is the outcome of the validator of the topic.

A message that is ignored or rejected leaves the messages seen as they were.

A valid message adds its keys, and those keys can always be computed.

So the dispatch fails only when the validator of the topic fails.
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
    obtain ⟨_, -, hH⟩ := bind_ok_iff.mp h1
    obtain ⟨subnet, -, hS⟩ := bind_ok_iff.mp (next_of_andThenM hH)
    obtain ⟨time, -, hA⟩ := bind_ok_iff.mp (next_of_andThenM hS)
    obtain ⟨state, head, h2⟩ := bind_ok_iff.mp (next_of_andThenM (next_of_andThenM hA))
    obtain ⟨committee, committeeOf, h5⟩ :=
      bind_ok_iff.mp (next_of_andThenM (next_of_andThenM h2))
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

/-! ## Replay protection across payload-attestation histories -/

private theorem eraseDups_snoc {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (x : α) :
    (xs ++ [x]).eraseDups =
      if x ∈ xs then xs.eraseDups else xs.eraseDups ++ [x] := by
  rw [List.eraseDups_append]
  by_cases h : x ∈ xs <;> simp [List.removeAll, h, List.eraseDups_cons]

private theorem list_by_prefix {α : Type} {P : List α → Prop} (xs : List α)
    (start : P []) (step : ∀ ys x, P ys → P (ys ++ [x])) : P xs := by
  suffices ∀ ys : List α, P ys.reverse by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact start
  | cons y ys ih =>
    rw [List.reverse_cons]
    exact step _ _ ih

private abbrev PayloadVoteEvent (preset : Preset) (fork : Fork) :=
  Store preset fork × UInt64 × PayloadAttestationMessage

private def payloadVoteKey (event : PayloadVoteEvent preset fork) : Slot × ValidatorIndex :=
  (event.2.2.data.slot, event.2.2.validatorIndex)

private def payloadVotePasses (config : Config) (checks : SignatureChecks)
    (gloas : .glamsterdam ≤ fork) (seen : Seen) (event : PayloadVoteEvent preset fork) : Bool :=
  decide ((validatePayloadAttestationMessage config checks seen event.1 gloas event.2.2
    event.2.1).toOption = some .accept)

private def advancePayloadVote (config : Config) (checks : SignatureChecks)
    (setup : TrustedSetup) (blockHashOf : BlockHashOf preset fork)
    (statuses : PayloadStatuses) (gloas : .glamsterdam ≤ fork)
    (seen : Seen) (event : PayloadVoteEvent preset fork) : Seen :=
  ((validateGossipMessage config checks setup blockHashOf seen event.1 statuses event.2.1
    (.payloadAttestationMessage gloas event.2.2)).toOption.map Prod.snd).getD seen

private def prependPayloadVoteKeys (seen : Seen) (keys : List (Slot × ValidatorIndex)) : Seen :=
  { seen with payloadAttestationValidators := keys ++ seen.payloadAttestationValidators }

private theorem advancePayloadVote_eq (config : Config) (checks : SignatureChecks)
    (setup : TrustedSetup) (blockHashOf : BlockHashOf preset fork) (statuses : PayloadStatuses)
    -- The fork is at least Gloas.
    (gloas : .glamsterdam ≤ fork)
    (seen : Seen) (event : PayloadVoteEvent preset fork) :
    -- Advancing the seen cache records the key iff the vote passes.
    advancePayloadVote config checks setup blockHashOf statuses gloas seen event =
      if payloadVotePasses config checks gloas seen event then
        prependPayloadVoteKeys seen [payloadVoteKey event]
      else seen := by
  unfold advancePayloadVote payloadVotePasses
  simp only [validateGossipMessage, GossipMessage.validate]
  cases validatePayloadAttestationMessage config checks seen event.1 gloas event.2.2 event.2.1 with
  | error => rfl
  | ok outcome => cases outcome <;> rfl

private theorem payloadVotePasses_prepend (config : Config) (checks : SignatureChecks)
    (gloas : .glamsterdam ≤ fork) (seen : Seen) (keys : List (Slot × ValidatorIndex))
    (event : PayloadVoteEvent preset fork) :
    payloadVotePasses config checks gloas (prependPayloadVoteKeys seen keys) event =
      if payloadVoteKey event ∈ keys then false
      else payloadVotePasses config checks gloas seen event := by
  by_cases mem : payloadVoteKey event ∈ keys
  · rw [ite_eq_left mem, payloadVotePasses]
    have known : (event.2.2.data.slot, event.2.2.validatorIndex) ∈
        (prependPayloadVoteKeys seen keys).payloadAttestationValidators :=
      List.mem_append.mpr (.inl mem)
    by_cases epoch : config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset event.2.2.data.slot
    · rw [validatePayloadAttestationMessage_of_seen epoch known]
      rfl
    · simp [validatePayloadAttestationMessage, epoch, rejectUnless, ValidationResult.andThenM,
        pure, Except.pure, Except.toOption]
  · rw [ite_eq_right mem]
    have same : (prependPayloadVoteKeys seen keys).payloadAttestationValidators.contains
        (event.2.2.data.slot, event.2.2.validatorIndex) =
        seen.payloadAttestationValidators.contains
          (event.2.2.data.slot, event.2.2.validatorIndex) := by
      unfold payloadVoteKey at mem
      simp [prependPayloadVoteKeys, List.contains_eq_mem, mem]
    unfold payloadVotePasses
    rw [validatePayloadAttestationMessage, validatePayloadAttestationMessage, same]

private theorem foldl_advancePayloadVote (config : Config) (checks : SignatureChecks)
    (setup : TrustedSetup) (blockHashOf : BlockHashOf preset fork) (statuses : PayloadStatuses)
    -- The fork is at least Gloas.
    (gloas : .glamsterdam ≤ fork)
    (seen : Seen) (events : List (PayloadVoteEvent preset fork)) :
    -- Folding `advancePayloadVote` prepends the deduplicated winning keys newest first.
    events.foldl (advancePayloadVote config checks setup blockHashOf statuses gloas) seen =
      prependPayloadVoteKeys seen
        ((events.filter (payloadVotePasses config checks gloas seen)).map
          payloadVoteKey).eraseDups.reverse := by
  induction events using list_by_prefix with
  | start => rfl
  | step events event ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, advancePayloadVote_eq,
      payloadVotePasses_prepend, List.filter_append, List.map_append]
    simp only [List.mem_reverse, List.mem_eraseDups]
    cases valid : payloadVotePasses config checks gloas seen event with
    | false =>
      simp [valid]
    | true =>
      simp only [List.filter_cons_of_pos valid, List.filter_nil, List.map_cons, List.map_nil,
        eraseDups_snoc]
      split <;> simp [prependPayloadVoteKeys]

private theorem validateGossipMessage_payloadVote_accept_iff (config : Config)
    (checks : SignatureChecks) (setup : TrustedSetup) (blockHashOf : BlockHashOf preset fork)
    (statuses : PayloadStatuses) (gloas : .glamsterdam ≤ fork)
    (seen : Seen) (event : PayloadVoteEvent preset fork) :
    (∃ after, validateGossipMessage config checks setup blockHashOf seen event.1 statuses event.2.1
      (.payloadAttestationMessage gloas event.2.2) = .ok (.accept, after)) ↔
      payloadVotePasses config checks gloas seen event = true := by
  unfold payloadVotePasses
  simp only [validateGossipMessage, GossipMessage.validate]
  cases validatePayloadAttestationMessage config checks seen event.1 gloas event.2.2 event.2.1 with
  | error => simp [bind, Except.bind, Except.toOption]
  | ok outcome =>
    cases outcome <;> simp [bind, Except.bind, pure, Except.pure, ValidationResult.isAccept,
      GossipMessage.recordSeen, Except.toOption]

/-- Running payload votes through gossip records the deduplicated winning keys newest first. -/
theorem foldl_validateGossipMessage_payloadAttestationMessage
    -- The fork is at least Gloas.
    (gloas : .glamsterdam ≤ fork)
    -- Let `initial` be the starting seen cache.
    (initial : Seen)
    -- Let `events` be a stream of payload-attestation gossip arrivals.
    (events : List (Store preset fork × UInt64 × PayloadAttestationMessage)) :
    -- The winning `(slot, validatorIndex)` keys in arrival order.
    let keys := (events.filter fun event =>
      decide ((validatePayloadAttestationMessage config checks initial event.1 gloas
        event.2.2 event.2.1).toOption = some .accept)).map fun event =>
          (event.2.2.data.slot, event.2.2.validatorIndex)
    -- Folding gossip dispatch over `events` prepends the deduplicated winning keys newest first.
    events.foldl (fun seen event =>
      ((validateGossipMessage config checks setup blockHashOf seen event.1 statuses event.2.1
        (.payloadAttestationMessage gloas event.2.2)).toOption.map Prod.snd).getD seen)
      initial =
      { initial with payloadAttestationValidators :=
        keys.eraseDups.reverse ++ initial.payloadAttestationValidators } :=
  foldl_advancePayloadVote config checks setup blockHashOf statuses gloas initial events

/-- After a payload-vote history, a later vote passes iff it passed initially and is fresh. -/
theorem validateGossipMessage_payloadAttestationMessage_after_history_iff
    -- The fork is at least Gloas.
    (gloas : .glamsterdam ≤ fork)
    -- Let `initial` be the starting seen cache.
    (initial : Seen)
    -- Let `events` be a stream of payload-attestation gossip arrivals.
    (events : List (Store preset fork × UInt64 × PayloadAttestationMessage))
    -- Let `store`, `time` and `vote` be a subsequent arrival.
    (store : Store preset fork) (time : UInt64) (vote : PayloadAttestationMessage) :
    -- The seen cache after processing `events`.
    let finalSeen := events.foldl (fun seen event =>
      ((validateGossipMessage config checks setup blockHashOf seen event.1 statuses event.2.1
        (.payloadAttestationMessage gloas event.2.2)).toOption.map Prod.snd).getD seen) initial
    -- The winning `(slot, validatorIndex)` keys in `events`.
    let keys := (events.filter fun event =>
      decide ((validatePayloadAttestationMessage config checks initial event.1 gloas
        event.2.2 event.2.1).toOption = some .accept)).map fun event =>
          (event.2.2.data.slot, event.2.2.validatorIndex)
    -- The later vote is accepted iff it would pass on `initial` and no earlier winner had its key.
    (∃ after, validateGossipMessage config checks setup blockHashOf finalSeen store statuses
      time (.payloadAttestationMessage gloas vote) = .ok (.accept, after)) ↔
      validatePayloadAttestationMessage config checks initial store gloas vote time =
        .ok .accept ∧ (vote.data.slot, vote.validatorIndex) ∉ keys := by
  intro finalSeen keys
  have run : finalSeen = prependPayloadVoteKeys initial keys.eraseDups.reverse :=
    foldl_advancePayloadVote config checks setup blockHashOf statuses gloas initial events
  rw [run, validateGossipMessage_payloadVote_accept_iff config checks setup blockHashOf statuses
    gloas _ (store, time, vote), payloadVotePasses_prepend]
  simp only [List.mem_reverse, List.mem_eraseDups]
  by_cases mem : (vote.data.slot, vote.validatorIndex) ∈ keys
  · simp [payloadVoteKey, mem]
  · simp only [payloadVoteKey, mem, ↓reduceIte, payloadVotePasses, decide_eq_true_eq]
    cases validatePayloadAttestationMessage config checks initial store gloas vote time <;>
      simp [Except.toOption]

end EthLib.Consensus
