module

public import EthLib.Consensus.Proofs.ForkChoice.HonestDuties

/-!
# Proofs: no honest store knows an honest validator as an equivocator

The model is that of the fast confirmation paper, [arXiv 2405.00549v4][fcr].

Its §3.1 assumes that an honest validator never commits a slashable offence.

The network model of this library derives that from the duty of the honest validator.

Hence no honest store lists an honest validator among its equivocators.

[fcr]: https://arxiv.org/abs/2405.00549v4
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Models Models.ForkChoice

variable {preset : Preset} {fork : Fork} {config : Config}

namespace Store

variable {store after : Store preset fork} {checks : SignatureChecks}
  {sources : BlockSources preset fork}

/-! ## The handlers that keep the equivocators -/

/-- Moving the checkpoints keeps the equivocators. -/
private theorem updateCheckpoints_equivocatingIndices (justified finalized : Checkpoint) :
    (store.updateCheckpoints justified finalized).equivocatingIndices =
      store.equivocatingIndices := by
  rw [updateCheckpoints_eq]

/-- Moving the unrealized checkpoints keeps the equivocators. -/
private theorem updateUnrealizedCheckpoints_equivocatingIndices {s : Store preset fork}
    (justified finalized : Checkpoint) :
    (s.updateUnrealizedCheckpoints justified finalized).equivocatingIndices =
      s.equivocatingIndices := by
  rw [updateUnrealizedCheckpoints_eq]

/-- Pulling up the tip keeps the equivocators. -/
private theorem computePulledUpTip_equivocatingIndices {root : Root}
    (pulled : store.computePulledUpTip config root = .ok after) :
    after.equivocatingIndices = store.equivocatingIndices := by
  unfold computePulledUpTip at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨state, -, pulledState, -, block, -, epoch, -, pulled⟩ := pulled
  split at pulled <;> simp only [pure, Except.pure, Except.ok.injEq] at pulled <;> subst pulled
  · rw [updateCheckpoints_equivocatingIndices, updateUnrealizedCheckpoints_equivocatingIndices]
  · rw [updateUnrealizedCheckpoints_equivocatingIndices]

/-- A tick within a slot keeps the equivocators. -/
private theorem onTickPerSlot_equivocatingIndices {timeMs : UInt64}
    (ticked : store.onTickPerSlot config timeMs = .ok after) :
    after.equivocatingIndices = store.equivocatingIndices := by
  unfold onTickPerSlot at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨previous, -, current, -, ticked⟩ := ticked
  split at ticked <;>
    · obtain ⟨_, _, ticked⟩ := ticked
      split at ticked <;> simp only [pure, Except.pure, Except.ok.injEq] at ticked <;>
        subst ticked <;> simp [updateCheckpoints_equivocatingIndices]

/-- The catch-up loop keeps the equivocators. -/
private theorem tickToSlot_equivocatingIndices {tickSlot : Slot} {start : Store preset fork}
    (caught : tickToSlot config start tickSlot = .ok after) :
    after.equivocatingIndices = start.equivocatingIndices := by
  induction start using tickToSlot.induct config tickSlot with
  | _ start ih =>
    rw [tickToSlot.eq_1] at caught
    simp only [bind_ok_iff] at caught
    obtain ⟨current, -, caught⟩ := caught
    split at caught
    · simp only [bind_ok_iff] at caught
      obtain ⟨next, -, nextTimeMs, -, ticked, tick, caught⟩ := caught
      split at caught
      · exact (ih ticked ‹_› caught).trans (onTickPerSlot_equivocatingIndices tick)
      · cases caught
    · simp only [pure, Except.pure, Except.ok.injEq] at caught
      subst caught
      rfl

/-- Recording the timeliness of a block keeps the equivocators. -/
private theorem recordBlockTimeliness_equivocatingIndices {s s' : Store preset fork} {root : Root}
    (recorded : s.recordBlockTimeliness config root = .ok s') :
    s'.equivocatingIndices = s.equivocatingIndices := by
  obtain ⟨_, _, _, _, -, -, -, -, _, -, rfl⟩ := recordBlockTimeliness_eq_ok_iff.mp recorded
  rfl

/-- Updating the boost keeps the equivocators. -/
private theorem updateProposerBoostRoot_equivocatingIndices {s s' : Store preset fork}
    {head root : Root} (updated : s.updateProposerBoostRoot config head root = .ok s') :
    s'.equivocatingIndices = s.equivocatingIndices := by
  obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := updateProposerBoostRoot_eq_ok_iff.mp updated
  split <;> rfl

/-- Storing the state of a target keeps the equivocators. -/
private theorem storeTargetCheckpointState_equivocatingIndices {s s' : Store preset fork}
    {target : Checkpoint}
    (stored : s.storeTargetCheckpointState config checks target = .ok s') :
    s'.equivocatingIndices = s.equivocatingIndices := by
  rcases storeTargetCheckpointState_eq_ok_iff.mp stored with ⟨-, rfl⟩ | ⟨_, -, -, rfl⟩ <;> rfl

/-- A tick keeps the equivocators. -/
theorem onTick_equivocatingIndices {timeMs : UInt64}
    (ticked : store.onTick config timeMs = .ok after) :
    after.equivocatingIndices = store.equivocatingIndices := by
  unfold onTick at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨tickSlot, -, caught, caughtUp, ticked⟩ := ticked
  exact (onTickPerSlot_equivocatingIndices ticked).trans (tickToSlot_equivocatingIndices caughtUp)

/-- A block, without its votes, keeps the equivocators. -/
theorem onBlock_equivocatingIndices {signed : SignedBeaconBlock preset fork}
    (added : store.onBlock config checks sources signed = .ok after) :
    after.equivocatingIndices = store.equivocatingIndices := by
  rcases onBlock_cases added with rfl | ⟨_, -, -, -, ⟨run⟩⟩
  · rfl
  rw [computePulledUpTip_equivocatingIndices run.pulledOk, updateCheckpoints_equivocatingIndices,
    updateProposerBoostRoot_equivocatingIndices run.boostedOk,
    recordBlockTimeliness_equivocatingIndices run.recordedOk, run.votedEq]

/-- An attestation keeps the equivocators. -/
theorem onAttestation_equivocatingIndices {attestation : Attestation preset fork}
    {isFromBlock : Bool}
    (attested : store.onAttestation config checks attestation isFromBlock = .ok after) :
    after.equivocatingIndices = store.equivocatingIndices := by
  unfold onAttestation at attested
  simp only [bind_ok_iff] at attested
  obtain ⟨_, _, stored, storing, _, _, _, _, _, _, valid, _, attested⟩ := attested
  have first := storeTargetCheckpointState_equivocatingIndices storing
  split at attested
  · simp only [pure, Except.pure, Except.ok.injEq] at attested
    subst attested
    exact first
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at attested

/-- From Gloas, a vote of the payload committee keeps the equivocators. -/
theorem onPayloadAttestationMessage_equivocatingIndices {gloas : .glamsterdam ≤ fork}
    {message : PayloadAttestationMessage} {isFromBlock : Bool}
    (voted : store.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) :
    after.equivocatingIndices = store.equivocatingIndices := by
  obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
  rfl

/-- From Gloas, an envelope keeps the equivocators. -/
theorem onExecutionPayloadEnvelope_equivocatingIndices {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork}
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    after.equivocatingIndices = store.equivocatingIndices := by
  obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
  rfl

/-- A store built from an anchor knows no equivocator. -/
theorem getForkchoiceStore_equivocatingIndices {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store) :
    store.equivocatingIndices = [] := by
  obtain ⟨anchorRoot, timeMs, stateRoot, blockRoot, time⟩ := reads_of_getForkchoiceStore made
  simp [getForkchoiceStore, stateRoot, blockRoot, time, Except.mapError, bind, Except.bind,
    pure, Except.pure] at made
  subst made
  rfl

end Store

namespace Models.Network

variable {checks : SignatureChecks} {sources : BlockSources preset fork}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {assignment : Assignment preset} {genesisTimeMs : UInt64}

/-- Two slots that start at one time are equal, when slots last a positive time. -/
private theorem slot_eq_of_computeTimeAtSlotMs (slots : 0 < config.SLOT_DURATION_MS)
    {genesis first second : UInt64} {start₁ start₂ : UInt64}
    (firstOk : computeTimeAtSlotMs config genesis first = .ok start₁)
    (secondOk : computeTimeAtSlotMs config genesis second = .ok start₂)
    (same : start₁.toNat = start₂.toNat) : first = second := by
  simp only [computeTimeAtSlotMs, bind_ok_iff] at firstOk secondOk
  obtain ⟨p₁, mul₁, add₁⟩ := firstOk
  obtain ⟨p₂, mul₂, add₂⟩ := secondOk
  obtain ⟨-, mul₁⟩ := mulChecked_ok_iff.mp mul₁
  obtain ⟨-, mul₂⟩ := mulChecked_ok_iff.mp mul₂
  obtain ⟨-, add₁⟩ := addChecked_ok_iff.mp add₁
  obtain ⟨-, add₂⟩ := addChecked_ok_iff.mp add₂
  have positive : 0 < config.SLOT_DURATION_MS.toNat := UInt64.lt_iff_toNat_lt.mp slots
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_mul_eq_mul_right positive
  omega

/-- The data of an honest vote is unique for a store, a slot and a committee. -/
private theorem HonestVoteData.eq {store : Store preset fork} {slot : Slot}
    {committeeIndex : CommitteeIndex} {first second : AttestationData}
    (isFirst : HonestVoteData config checks store slot committeeIndex first)
    (isSecond : HonestVoteData config checks store slot committeeIndex second) :
    first = second := by
  obtain ⟨head, block, headState, state, headOk, blockOk, headStateOk, stateOk, dataOk⟩ := isFirst
  obtain ⟨head', block', headState', state', headOk', blockOk', headStateOk', stateOk', dataOk'⟩ :=
    isSecond
  rw [headOk] at headOk'
  cases headOk'
  rw [blockOk] at blockOk'
  cases blockOk'
  rw [headStateOk] at headStateOk'
  cases headStateOk'
  rw [stateOk] at stateOk'
  cases stateOk'
  rw [dataOk] at dataOk'
  cases dataOk'
  rfl

/-- An honest validator may sign only one vote at a time, when slots last a positive time.

Each vote has that time as the attestation deadline of its slot, so both votes share a slot.

The assignment then fixes the committee, and the data is the honest vote of the store there. -/
theorem MaySign.eq (slots : 0 < config.SLOT_DURATION_MS) {v : ValidatorIndex} {time : ℕ}
    {view : Set (Message preset fork)} {store : Store preset fork} {first second : AttestationData}
    (signsFirst : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      time view store first)
    (signsSecond : MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
      time view store second) :
    first = second := by
  obtain ⟨index₁, assigned₁, ⟨start₁, due₁, startOk₁, dueOk₁, time₁⟩, -, -, data₁, -⟩ := signsFirst
  obtain ⟨index₂, assigned₂, ⟨start₂, due₂, startOk₂, dueOk₂, time₂⟩, -, -, data₂, -⟩ :=
    signsSecond
  rw [dueOk₁] at dueOk₂
  cases dueOk₂
  have slot : first.slot = second.slot :=
    slot_eq_of_computeTimeAtSlotMs slots startOk₁ startOk₂ (by omega)
  rw [slot, assigned₂] at assigned₁
  cases assigned₁
  exact HonestVoteData.eq (slot ▸ data₁) data₂

/-- During the pause, only a slashing carried by a held block can change the equivocators. -/
theorem Handles.equivocatingIndices_eq_or_carried
    -- The view and the stores before and after a move.
    {time : ℕ} {view : Set (Message preset fork)} {store after : Store preset fork}
    -- The store cannot process standalone slashings.
    (closed : ¬ StandaloneSlashingsOpen config store)
    -- The honest validator takes one move.
    (move : Handles config checks sources time view store after) :
    -- Either the list is unchanged,
    after.equivocatingIndices = store.equivocatingIndices ∨
      -- or the view contains a block that the store holds,
      ∃ signed, .block signed ∈ view ∧ ∃ root, SszType.hashTreeRoot signed.message = .ok root ∧
        store.blocks.contains root ∧
        -- and the move processes one of its attester slashings.
        ∃ slashing ∈ signed.message.body.attesterSlashings.data,
          store.onAttesterSlashing config checks slashing = .ok after := by
  cases move with
  | tick _ _ ok => exact .inl (Store.onTick_equivocatingIndices ok)
  | block _ ok => exact .inl (Store.onBlock_equivocatingIndices ok)
  | blockAttestation _ _ _ _ ok => exact .inl (Store.onAttestation_equivocatingIndices ok)
  | blockAttesterSlashing mem root held carried ok =>
    exact .inr ⟨_, mem, _, root, held, _, carried, ok⟩
  | attestation _ ok => exact .inl (Store.onAttestation_equivocatingIndices ok)
  | attesterSlashing allowed _ => exact (closed allowed.2).elim
  | payloadAttestation _ ok => exact .inl (Store.onPayloadAttestationMessage_equivocatingIndices ok)
  | envelope _ ok => exact .inl (Store.onExecutionPayloadEnvelope_equivocatingIndices ok)

/-- A move of a store adds an equivocator only from two votes in one message of the view. -/
theorem Handles.mem_equivocatingIndices {time : ℕ} {view : Set (Message preset fork)}
    -- The store before and after the move, and a validator index `i`.
    {store after : Store preset fork} {i : ValidatorIndex}
    -- The store moves to `after` at the time, with the view.
    (handles : Handles config checks sources time view store after)
    -- The store after the move lists `i` among its equivocators.
    (member : i ∈ after.equivocatingIndices) :
    -- Either the store before the move already lists `i`.
    i ∈ store.equivocatingIndices ∨
      -- Or a message of the view signs a first data for `i`.
      ∃ m ∈ view, ∃ first second, (i, first) ∈ statements config checks anchorState anchorBlock m ∧
        -- The same message signs a second data for `i`.
        (i, second) ∈ statements config checks anchorState anchorBlock m ∧
        -- The two data can be slashed together.
        isSlashableAttestationData first second = true := by
  cases handles with
  | tick _ _ ticked => exact .inl (Store.onTick_equivocatingIndices ticked ▸ member)
  | block _ added => exact .inl (Store.onBlock_equivocatingIndices added ▸ member)
  | blockAttestation _ _ _ _ attested =>
    exact .inl (Store.onAttestation_equivocatingIndices attested ▸ member)
  | blockAttesterSlashing mem _ _ carried slashed =>
    rcases (Store.mem_equivocatingIndices_of_onAttesterSlashing slashed).mp member with old |
      ⟨one, two⟩
    · exact .inl old
    · exact .inr ⟨_, mem, _, _,
        .inr ⟨_, carried, .inl ⟨one, rfl⟩⟩, .inr ⟨_, carried, .inr ⟨two, rfl⟩⟩,
        (Store.onAttesterSlashing_eq_ok_iff.mp slashed).1⟩
  | attestation _ attested =>
    exact .inl (Store.onAttestation_equivocatingIndices attested ▸ member)
  | attesterSlashing allowed slashed =>
    rcases (Store.mem_equivocatingIndices_of_onAttesterSlashing slashed).mp member with old |
      ⟨one, two⟩
    · exact .inl old
    · exact .inr ⟨_, allowed.1, _, _, .inl ⟨one, rfl⟩, .inr ⟨two, rfl⟩,
        (Store.onAttesterSlashing_eq_ok_iff.mp slashed).1⟩
  | payloadAttestation _ voted =>
    exact .inl (Store.onPayloadAttestationMessage_equivocatingIndices voted ▸ member)
  | envelope _ accepted =>
    exact .inl (Store.onExecutionPayloadEnvelope_equivocatingIndices accepted ▸ member)

variable {J : Set ValidatorIndex}
  (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J)

/-- A newly sent statement of an honest validator was sent before, or the validator may sign it. -/
private theorem Execution.sent_or_maySign (n : ℕ) {v : ValidatorIndex} (honest : v ∈ J)
    {m : Message preset fork} (sent : m ∈ (e.world (n + 1)).sent) {d : AttestationData}
    (signs : (v, d) ∈ statements config checks anchorState anchorBlock m) :
    (∃ m' ∈ (e.world n).sent, (v, d) ∈ statements config checks anchorState anchorBlock m') ∨
      MaySign config checks sources anchorState anchorBlock assignment genesisTimeMs v
        (e.world n).time ((e.world n).view v) ((e.world n).state v) d := by
  have allowed := e.allowed_world n
  rw [Execution.world_succ] at sent
  cases events : e.events n with
  | send sender message =>
    rw [events] at allowed sent
    rcases sent with rfl | before
    · by_cases same : sender = v
      · subst same
        rcases (allowed.2 honest).2 (sender, d) signs rfl with ⟨m', member, has⟩ | may
        · exact .inl ⟨m', e.view_subset_sent n sender member, has⟩
        · exact .inr may
      · exact .inl (allowed.1 (v, d) signs honest (Ne.symm same))
    · exact .inl ⟨m, before, signs⟩
  | _ =>
    rw [events] at sent
    exact .inl ⟨m, sent, signs⟩

/-- No two votes of an honest validator in sent messages can be slashed together.

Slots must last a positive time. -/
theorem Execution.isSlashableAttestationData_honest (slots : 0 < config.SLOT_DURATION_MS)
    (n : ℕ) {v : ValidatorIndex} (honest : v ∈ J) {m₁ m₂ : Message preset fork}
    (sent₁ : m₁ ∈ (e.world n).sent) (sent₂ : m₂ ∈ (e.world n).sent) {d₁ d₂ : AttestationData}
    (signs₁ : (v, d₁) ∈ statements config checks anchorState anchorBlock m₁)
    (signs₂ : (v, d₂) ∈ statements config checks anchorState anchorBlock m₂) :
    isSlashableAttestationData d₁ d₂ = false := by
  -- A vote of the validator in a sent message.
  let Sent : ℕ → AttestationData → Prop := fun n d =>
    ∃ m ∈ (e.world n).sent, (v, d) ∈ statements config checks anchorState anchorBlock m
  suffices all : ∀ n d₁ d₂, Sent n d₁ → Sent n d₂ → isSlashableAttestationData d₁ d₂ = false from
    all n d₁ d₂ ⟨m₁, sent₁, signs₁⟩ ⟨m₂, sent₂, signs₂⟩
  intro n
  induction n with
  | zero =>
    rintro d₁ - ⟨m, sent, -⟩ -
    simp [Execution.world_zero, World.initial] at sent
  | succ n ih =>
    rintro d₁ d₂ ⟨m₁, sent₁, signs₁⟩ ⟨m₂, sent₂, signs₂⟩
    -- A vote sent before is in a message of the view of the validator, which only grows.
    have inView : ∀ d, Sent n d → ∃ m ∈ (e.world n).view v,
        (v, d) ∈ statements config checks anchorState anchorBlock m :=
      fun d ⟨m, sent, signs⟩ => e.signed_mem_view n honest sent signs rfl
    -- A statement of an honest validator in a sent message first came from that validator itself.
    rcases e.sent_or_maySign n honest sent₁ signs₁ with old₁ | new₁ <;>
      rcases e.sent_or_maySign n honest sent₂ signs₂ with old₂ | new₂
    · exact ih d₁ d₂ old₁ old₂
    · -- Before a new vote, the validator checks it against each vote of its own in its view.
      obtain ⟨m, member, has⟩ := inView d₁ old₁
      exact (new₂.choose_spec.2.2.2.2.2 m member _ has rfl).1
    · obtain ⟨m, member, has⟩ := inView d₂ old₂
      exact (new₁.choose_spec.2.2.2.2.2 m member _ has rfl).2
    · -- Two votes the validator may sign at one time are equal, when slots last a positive time.
      rw [MaySign.eq slots new₁ new₂]
      exact isSlashableAttestationData_self d₂

/-- No honest store lists an honest validator among its known equivocators.

The honest stores must list no honest equivocator at the start, and slots must last a positive time.
-/
theorem Execution.equivocatingIndices_honest (slots : 0 < config.SLOT_DURATION_MS)
    (start : ∀ u ∈ J, ∀ v ∈ (e.start u).equivocatingIndices, v ∉ J) (n : ℕ) {u : ValidatorIndex}
    (receiver : u ∈ J) : ∀ v ∈ ((e.world n).state u).equivocatingIndices, v ∉ J := by
  induction n with
  | zero => exact start u receiver
  | succ n ih =>
    intro v member honest
    rcases e.state_succ n u with same | ⟨-, moved⟩
    · rw [same] at member
      exact ih v member honest
    · -- A store adds a validator to its equivocators only from an attester slashing it accepts.
      --
      -- That slashing holds two votes of the validator, which can be slashed together.
      --
      -- It comes as a message or inside a block, and in both cases from the view of the store.
      rcases Handles.mem_equivocatingIndices (anchorState := anchorState)
        (anchorBlock := anchorBlock) moved member with
        old | ⟨m, mem, first, second, one, two, slash⟩
      · exact ih v old honest
      · have sent := e.view_subset_sent n u mem
        rw [e.isSlashableAttestationData_honest slots n honest sent sent one two] at slash
        exact Bool.false_ne_true slash

end Models.Network

end EthLib.Consensus
