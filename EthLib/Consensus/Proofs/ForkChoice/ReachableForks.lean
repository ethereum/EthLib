module

public import EthLib.Consensus.Proofs.ForkChoice.Reachable
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.RootLinks

/-!
# Proofs: the stores that the handlers reach over every fork

A store is reachable over every fork when the handlers build it from an anchor.

Each handler runs at the fork of its object, and a tick at any time.

A block runs from the state of its parent across the upgrades on the way.

So does the state of the target of an attestation, up to the start of its epoch.

In such a store the blocks, states and payloads agree on their forks.

The state after a block is at the fork of the block.

A payload is at the fork of its block, from Gloas.

The state of a checkpoint is the state after its block, advanced to the start of its epoch.

The advance crosses the upgrades on the way, so it is at the fork of its block or a later one.

The maps of the payload committee hold only blocks from Gloas.

Each vote of that committee has one entry per member of the committee of its block.

Each block has the state after it.

So a store that every handler builds at one fork before Gloas holds none.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset}

namespace Store

/-- A store that the handlers build from an anchor, each handler at the fork of its object. -/
inductive Reachable (config : Config) {anchorFork : Fork}
    (anchorState : BeaconState preset anchorFork) (anchorBlock : BeaconBlock preset anchorFork) :
    Store preset → Prop where
  /-- The store built from the anchor. -/
  | anchor {store : Store preset} :
    getForkchoiceStore config anchorState anchorBlock = .ok store →
      Reachable config anchorState anchorBlock store
  /-- The store after a tick. -/
  | tick {store after : Store preset} {timeMs : UInt64} :
    Reachable config anchorState anchorBlock store → store.onTick config timeMs = .ok after →
      Reachable config anchorState anchorBlock after
  /-- The store after a signed block, at the fork of the block. -/
  | block {fork : Fork} {store after : Store preset} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork} :
    Reachable config anchorState anchorBlock store →
      store.onBlock config checks sources signed = .ok after →
      Reachable config anchorState anchorBlock after
  /-- The store after an attestation, at its fork, from the wire or from a block. -/
  | attestation {fork : Fork} {store after : Store preset} {checks : SignatureChecks}
      {attestation : Attestation preset fork} {source : AttestationSource fork} :
    Reachable config anchorState anchorBlock store →
      store.onAttestation config checks attestation source = .ok after →
      Reachable config anchorState anchorBlock after
  /-- The store after an attester slashing, at its fork. -/
  | attesterSlashing {fork : Fork} {store after : Store preset} {checks : SignatureChecks}
      {slashing : AttesterSlashing preset fork} :
    Reachable config anchorState anchorBlock store →
      store.onAttesterSlashing config checks slashing = .ok after →
      Reachable config anchorState anchorBlock after
  /-- From Gloas, the store after a vote of a member of the payload committee, at its fork. -/
  | payloadAttestation {fork : Fork} {store after : Store preset} {checks : SignatureChecks}
      {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage fork}
      {isFromBlock : Bool} :
    Reachable config anchorState anchorBlock store →
      store.onPayloadAttestationMessage config checks gloas message isFromBlock = .ok after →
      Reachable config anchorState anchorBlock after
  /-- From Gloas, the store after a signed envelope, at its fork. -/
  | envelope {fork : Fork} {store after : Store preset} {checks : SignatureChecks}
      {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
      {signed : SignedExecutionPayloadEnvelope preset fork} :
    Reachable config anchorState anchorBlock store →
      store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after →
      Reachable config anchorState anchorBlock after

variable {config : Config} {anchorFork : Fork} {anchorState : BeaconState preset anchorFork}
  {anchorBlock : BeaconBlock preset anchorFork} {store : Store preset}

/-! ## How each handler changes the maps beside the blocks -/

/-- Two stores with the same checkpoint states, payloads, deadlines and payload committee votes. -/
private abbrev SameMaps (a b : Store preset) : Prop :=
  b.checkpointStates = a.checkpointStates ∧ b.payloads = a.payloads ∧
    b.ptcTimeliness = a.ptcTimeliness ∧ b.payloadTimelinessVote = a.payloadTimelinessVote ∧
    b.payloadDataAvailabilityVote = a.payloadDataAvailabilityVote

private theorem SameMaps.refl (a : Store preset) : SameMaps a a := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem SameMaps.trans {a b c : Store preset} (ab : SameMaps a b) (bc : SameMaps b c) :
    SameMaps a c :=
  ⟨bc.1.trans ab.1, bc.2.1.trans ab.2.1, bc.2.2.1.trans ab.2.2.1, bc.2.2.2.1.trans ab.2.2.2.1,
    bc.2.2.2.2.trans ab.2.2.2.2⟩

/-- A root is a key of the deadlines or of a vote map of the payload committee. -/
private abbrev KeyIn (store : Store preset) (root : Root) : Prop :=
  (store.ptcTimeliness[root]?).isSome ∨ (store.payloadTimelinessVote[root]?).isSome ∨
    (store.payloadDataAvailabilityVote[root]?).isSome

private theorem SameMaps.keyIn {a b : Store preset} {root : Root} (same : SameMaps a b)
    (inB : KeyIn b root) : KeyIn a root := by
  obtain ⟨-, -, ptc, timely, available⟩ := same
  rwa [KeyIn, ptc, timely, available] at inB

/-- Each key of a vote map of the second store is a key of that map of the first store. -/
private abbrev NoNewVotes (a b : Store preset) : Prop :=
  (∀ r : Root, (b.payloadTimelinessVote[r]?).isSome → (a.payloadTimelinessVote[r]?).isSome) ∧
    ∀ r : Root, (b.payloadDataAvailabilityVote[r]?).isSome →
      (a.payloadDataAvailabilityVote[r]?).isSome

private theorem NoNewVotes.refl (a : Store preset) : NoNewVotes a a :=
  ⟨fun _ h => h, fun _ h => h⟩

private theorem NoNewVotes.trans {a b c : Store preset} (ab : NoNewVotes a b)
    (bc : NoNewVotes b c) : NoNewVotes a c :=
  ⟨fun r h => ab.1 r (bc.1 r h), fun r h => ab.2 r (bc.2 r h)⟩

/-- A key of a map of roots after an insertion is the inserted root or a key before it. -/
private theorem isSome_of_insert {α : Type} {m : Std.TreeMap Root α} {k r : Root} {v : α}
    (found : ((m.insert k v)[r]?).isSome) : k = r ∨ (m[r]?).isSome := by
  rw [getElem?_insert_root] at found
  by_cases same : k = r
  · exact .inl same
  · simp only [same, ↓reduceIte] at found
    exact .inr found

/-- A map of roots with no key is the empty map. -/
private theorem eq_empty_of_getElem? {α : Type} {m : Std.TreeMap Root α}
    (absent : ∀ r : Root, m[r]? = none) : m = ∅ := by
  have empty : m.isEmpty = true :=
    Std.TreeMap.isEmpty_iff_forall_not_mem.mpr fun r mem => by
      simp [Std.TreeMap.mem_iff_isSome_getElem?, absent r] at mem
  obtain ⟨⟨inner, wf⟩⟩ := m
  cases inner with
  | leaf => rfl
  | inner => exact absurd empty Bool.false_ne_true

private theorem updateCheckpoints_sameMaps (a : Store preset) (justified finalized : Checkpoint) :
    SameMaps a (a.updateCheckpoints justified finalized) := by
  rw [updateCheckpoints_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem onTickPerSlot_sameMaps {a after : Store preset} {timeMs : UInt64}
    (ticked : a.onTickPerSlot config timeMs = .ok after) : SameMaps a after := by
  unfold onTickPerSlot at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨previous, -, current, -, ticked⟩ := ticked
  split at ticked <;>
    · obtain ⟨_, _, ticked⟩ := ticked
      split at ticked
      · simp only [pure, Except.pure, Except.ok.injEq] at ticked
        subst ticked
        exact updateCheckpoints_sameMaps _ _ _
      · simp only [pure, Except.pure, Except.ok.injEq] at ticked
        subst ticked
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A tick keeps the checkpoint states, the payloads, the deadlines and the committee votes. -/
private theorem onTick_sameMaps {a after : Store preset} {timeMs : UInt64}
    (ticked : a.onTick config timeMs = .ok after) : SameMaps a after := by
  obtain ⟨_, caught, -, caughtUp, ticked⟩ := onTick_ok ticked
  have caughtSame : SameMaps a caught :=
    tickToSlot_preserves (P := fun s => SameMaps a s)
      (fun same tick => same.trans (onTickPerSlot_sameMaps tick)) (.refl a) caughtUp
  exact caughtSame.trans (onTickPerSlot_sameMaps ticked)

/-- An attester slashing keeps those maps. -/
private theorem onAttesterSlashing_sameMaps {fork : Fork} {a after : Store preset}
    {checks : SignatureChecks} {slashing : AttesterSlashing preset fork}
    (slashed : a.onAttesterSlashing config checks slashing = .ok after) : SameMaps a after := by
  unfold onAttesterSlashing at slashed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at slashed
  obtain ⟨_, _, slashed⟩ := slashed
  subst slashed
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Storing the state of a target keeps the store, or adds the state of the target's block.

That state is advanced to the start of the target's epoch when it is earlier. -/
private theorem storeTargetCheckpointState_cases {a after : Store preset}
    {checks : SignatureChecks} {target : Checkpoint}
    (stored : a.storeTargetCheckpointState config checks target = .ok after) :
    after = a ∨ ∃ state,
      a.forkedBlockStateAtEpoch config checks target.root target.epoch = .ok state ∧
      after = { a with checkpointStates := a.checkpointStates.insert target state } := by
  unfold storeTargetCheckpointState at stored
  split at stored
  · simp only [pure, Except.pure, Except.ok.injEq] at stored
    exact .inl stored.symm
  · simp only [bind_ok_iff] at stored
    obtain ⟨state, computed, stored⟩ := stored
    simp only [pure, Except.pure, Except.ok.injEq] at stored
    exact .inr ⟨state, computed, stored.symm⟩

/-- An attestation keeps the payloads, the deadlines and the votes of the payload committee.

It keeps the checkpoint states, or adds one at its target from the state of the target's block.

That state is advanced to the start of the target's epoch when it is earlier. -/
private theorem onAttestation_maps {fork : Fork} {a after : Store preset}
    {checks : SignatureChecks} {attestation : Attestation preset fork}
    {source : AttestationSource fork}
    (attested : a.onAttestation config checks attestation source = .ok after) :
    after.payloads = a.payloads ∧ after.ptcTimeliness = a.ptcTimeliness ∧
      after.payloadTimelinessVote = a.payloadTimelinessVote ∧
      after.payloadDataAvailabilityVote = a.payloadDataAvailabilityVote ∧
      (after.checkpointStates = a.checkpointStates ∨ ∃ state,
        a.forkedBlockStateAtEpoch config checks attestation.data.target.root
          attestation.data.target.epoch = .ok state ∧
        after.checkpointStates = a.checkpointStates.insert attestation.data.target state) := by
  obtain ⟨stored, -, -, -, -, storing, -, -, -, -, -, rfl⟩ := onAttestation_steps attested
  rcases storeTargetCheckpointState_cases storing with rfl | ⟨state, computed, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, .inr ⟨state, computed, rfl⟩⟩

/-- Recording a payload committee vote adds no key to the vote maps. -/
private theorem recordPtcVotes_noNewVotes {fork : Fork} {a after : Store preset}
    {data : PayloadAttestationData} {positions : List (Fin (ptcSize preset fork).toNat)}
    (recorded : a.recordPtcVotes data positions = .ok after) : NoNewVotes a after := by
  obtain ⟨_, _, _, _, timely, available, -, -, rfl⟩ := recordPtcVotes_ok recorded
  refine ⟨fun r found => ?_, fun r found => ?_⟩
  · rcases isSome_of_insert found with rfl | old
    · simp [timely]
    · exact old
  · rcases isSome_of_insert found with rfl | old
    · simp [available]
    · exact old

/-- A vote of the payload committee adds no key to the vote maps. -/
private theorem onPayloadAttestationMessage_noNewVotes {fork : Fork} {a after : Store preset}
    {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
    {message : PayloadAttestationMessage fork} {isFromBlock : Bool}
    (accepted : a.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) :
    NoNewVotes a after := by
  unfold onPayloadAttestationMessage at accepted
  simp only [bind_ok_iff] at accepted
  obtain ⟨⟨_, _⟩, _, accepted⟩ := accepted
  dsimp only at accepted
  split at accepted
  · simp only [pure, Except.pure, Except.ok.injEq] at accepted
    subst accepted
    exact .refl _
  · split at accepted
    · simp only [bind_ok_iff] at accepted
      obtain ⟨_, _, _, _, accepted⟩ := accepted
      split at accepted
      · exact recordPtcVotes_noNewVotes (by simpa using accepted)
      · simp only [bind_ok_iff] at accepted
        obtain ⟨_, -, accepted⟩ := accepted
        exact recordPtcVotes_noNewVotes accepted
    · simp [throw, throwThe, MonadExceptOf.throw] at accepted

/-- A vote of the payload committee adds no key to the deadlines or to the vote maps. -/
private theorem onPayloadAttestationMessage_keyIn {fork : Fork} {a after : Store preset}
    {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
    {message : PayloadAttestationMessage fork} {isFromBlock : Bool}
    (accepted : a.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) {root : Root} (inAfter : KeyIn after root) : KeyIn a root := by
  have keys := onPayloadAttestationMessage_noNewVotes accepted
  obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes accepted
  rcases inAfter with ptc | timely | available
  · exact .inl ptc
  · exact .inr (.inl (keys.1 root timely))
  · exact .inr (.inr (keys.2 root available))

/-- The votes that a block carries add no key to the vote maps. -/
private theorem notifyPtcMessages_noNewVotes {fork : Fork} {a after : Store preset}
    {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork} {state : BeaconState preset fork}
    {attestations : List (PayloadAttestation preset)}
    (notified : a.notifyPtcMessages config checks gloas state attestations = .ok after) :
    NoNewVotes a after := by
  unfold notifyPtcMessages at notified
  split at notified
  · simp only [pure, Except.pure, Except.ok.injEq] at notified
    subst notified
    exact .refl _
  · refine foldlM_ok_invariant (NoNewVotes a) (fun other attestation next held step => ?_)
      (.refl _) notified
    simp only [bind_ok_iff] at step
    obtain ⟨_, _, step⟩ := step
    exact foldlM_ok_invariant (NoNewVotes a) (fun _ _ _ held step =>
      held.trans (onPayloadAttestationMessage_noNewVotes step)) held step

/-- The votes on a new block add keys to the vote maps only at its root, from Gloas. -/
private theorem recordBlockPtcVotes_maps {fork : Fork} {a after : Store preset}
    {checks : SignatureChecks} {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
    {state : BeaconState preset fork}
    (recorded : a.recordBlockPtcVotes config checks signed blockRoot state = .ok after) :
    after.checkpointStates = a.checkpointStates ∧ after.payloads = a.payloads ∧
      ∀ r, KeyIn after r → KeyIn a r ∨ (r = blockRoot ∧ .glamsterdam ≤ fork) := by
  unfold recordBlockPtcVotes at recorded
  split at recorded
  · rename_i gloas
    dsimp only at recorded
    have keys := notifyPtcMessages_noNewVotes recorded
    obtain ⟨_, _, rfl⟩ := notifyPtcMessages_onlyPtcVotes recorded
    refine ⟨rfl, rfl, fun r inAfter => ?_⟩
    rcases inAfter with ptc | timely | available
    · exact .inl (.inl ptc)
    · rcases isSome_of_insert (keys.1 r timely) with rfl | old
      · exact .inr ⟨rfl, gloas⟩
      · exact .inl (.inr (.inl old))
    · rcases isSome_of_insert (keys.2 r available) with rfl | old
      · exact .inr ⟨rfl, gloas⟩
      · exact .inl (.inr (.inr old))
  · simp only [pure, Except.pure, Except.ok.injEq] at recorded
    subst recorded
    exact ⟨rfl, rfl, fun r inAfter => .inl inAfter⟩

/-- The timeliness of a new block adds a deadline only at its root, from Gloas. -/
private theorem recordBlockTimeliness_maps {fork : Fork} {a after : Store preset} {root : Root}
    (recorded : a.recordBlockTimeliness config fork root = .ok after) :
    after.checkpointStates = a.checkpointStates ∧ after.payloads = a.payloads ∧
      ∀ r, KeyIn after r → KeyIn a r ∨ (r = root ∧ .glamsterdam ≤ fork) := by
  unfold recordBlockTimeliness at recorded
  simp only [bind_ok_iff, pure, Except.pure] at recorded
  obtain ⟨_, _, _, _, _, _, _, _, recorded⟩ := recorded
  split at recorded
  · rename_i gloas
    simp only [bind_ok_iff, Except.ok.injEq] at recorded
    obtain ⟨_, _, rfl⟩ := recorded
    refine ⟨rfl, rfl, fun r inAfter => ?_⟩
    rcases inAfter with ptc | timely | available
    · rcases isSome_of_insert ptc with rfl | old
      · exact .inr ⟨rfl, gloas⟩
      · exact .inl (.inl old)
    · exact .inl (.inr (.inl timely))
    · exact .inl (.inr (.inr available))
  · cases recorded
    exact ⟨rfl, rfl, fun r inAfter => .inl inAfter⟩

private theorem updateProposerBoostRoot_sameMaps {fork : Fork} {a after : Store preset}
    {head root : Root} (updated : a.updateProposerBoostRoot config fork head root = .ok after) :
    SameMaps a after := by
  unfold updateProposerBoostRoot at updated
  split at updated
  rotate_left
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at updated
  simp only [bind_ok_iff, pure_bind] at updated
  obtain ⟨_, _, _, _, _, _, updated⟩ := updated
  split at updated <;> simp only [pure, Except.pure, Except.ok.injEq] at updated <;>
    subst updated <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem computePulledUpTip_sameMaps {fork : Fork} {a after : Store preset} {root : Root}
    (pulled : a.computePulledUpTip config fork root = .ok after) : SameMaps a after := by
  unfold computePulledUpTip at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨_, _, _, _, _, _, _, _, pulled⟩ := pulled
  split at pulled <;> simp only [pure, Except.pure, Except.ok.injEq] at pulled <;> subst pulled
  · rw [updateCheckpoints_eq, updateUnrealizedCheckpoints_eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [updateUnrealizedCheckpoints_eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A new block keeps the checkpoint states and the payloads.

It adds a deadline or a vote map key only at its root, from Gloas. -/
private theorem addBlock_maps {fork : Fork} {a after : Store preset} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    {blockRoot : Root} (added : a.addBlock config checks sources signed blockRoot = .ok after) :
    after.checkpointStates = a.checkpointStates ∧ after.payloads = a.payloads ∧
      ∀ r, KeyIn after r → KeyIn a r ∨ (r = blockRoot ∧ .glamsterdam ≤ fork) := by
  unfold addBlock at added
  simp only [bind_ok_iff] at added
  obtain ⟨state, -, -, -, head, -, voted, vote, recorded, record, boosted, boost, added⟩ := added
  obtain ⟨c0, p0, k0⟩ := recordBlockPtcVotes_maps vote
  obtain ⟨c1, p1, k1⟩ := recordBlockTimeliness_maps record
  have tail := (updateProposerBoostRoot_sameMaps boost).trans
    ((updateCheckpoints_sameMaps _ _ _).trans (computePulledUpTip_sameMaps added))
  refine ⟨tail.1.trans (c1.trans c0), tail.2.1.trans (p1.trans p0), fun r inAfter => ?_⟩
  rcases k1 r (tail.keyIn inAfter) with inVoted | new
  · exact k0 r inVoted
  · exact .inr new

/-- A block keeps the store, or adds itself at a new root with the state after it.

It keeps the checkpoint states and the payloads, and adds the other keys only at its root. -/
private theorem onBlock_maps {fork : Fork} {a after : Store preset} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (added : a.onBlock config checks sources signed = .ok after) :
    after = a ∨ ∃ blockRoot, a.blocks[blockRoot]? = none ∧
      after.blocks = a.blocks.insert blockRoot ⟨fork, signed.message⟩ ∧
      (∃ state, after.blockStates = a.blockStates.insert blockRoot ⟨fork, state⟩) ∧
      after.checkpointStates = a.checkpointStates ∧ after.payloads = a.payloads ∧
      ∀ r, KeyIn after r → KeyIn a r ∨ (r = blockRoot ∧ .glamsterdam ≤ fork) := by
  cases root : SszType.hashTreeRoot signed.message with
  | error e => simp [onBlock, root, bind, Except.bind, Except.mapError] at added
  | ok blockRoot =>
    by_cases known : a.blocks.contains blockRoot
    · rw [onBlock_known root known] at added
      cases added
      exact .inl rfl
    · obtain ⟨blocks, -, state, -, -, states⟩ := onBlock_insert root known added
      simp only [onBlock, root, known, bind, Except.bind, Except.mapError, ↓reduceIte,
        Bool.false_eq_true] at added
      obtain ⟨cps, pays, keys⟩ := addBlock_maps added
      exact .inr ⟨blockRoot, Std.TreeMap.getElem?_eq_none_of_contains_eq_false
        (Bool.eq_false_iff.mpr known), blocks, ⟨state, states⟩, cps, pays, keys⟩

/-- A store that the handlers build at the fork of the anchor is reachable over every fork. -/
theorem ReachableAt.reachable (reachable : ReachableAt config anchorState anchorBlock store) :
    Reachable config anchorState anchorBlock store := by
  induction reachable with
  | anchor made => exact .anchor made
  | tick _ ticked ih => exact .tick ih ticked
  | block _ added ih => exact .block ih added
  | attestation _ attested ih => exact .attestation ih attested
  | attesterSlashing _ slashed ih => exact .attesterSlashing ih slashed
  | payloadAttestation _ voted ih => exact .payloadAttestation ih voted
  | envelope _ accepted ih => exact .envelope ih accepted

/-- The state after a block of a reachable store is at the fork of that block. -/
theorem Reachable.blockState_fork (reachable : Reachable config anchorState anchorBlock store)
    {root : Root} {state : ForkedBeaconState preset}
    (found : store.blockStates[root]? = some state) :
    ∃ block, store.blocks[root]? = some block ∧ block.fork = state.fork := by
  induction reachable generalizing root state with
  | anchor made =>
    obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
    rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : anchorRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at found ⊢
      subst found
      exact ⟨_, rfl, rfl⟩
    · simp [same] at found
  | tick _ ticked ih =>
    obtain ⟨-, -, blocks, states⟩ := onTick_frame ticked
    rw [states] at found
    rw [blocks]
    exact ih found
  | attestation _ attested ih =>
    obtain ⟨-, blocks, states, -⟩ := onAttestation_frame attested
    rw [states] at found
    rw [blocks]
    exact ih found
  | attesterSlashing _ slashed ih =>
    obtain ⟨-, blocks, states, -⟩ := onAttesterSlashing_frame slashed
    rw [states] at found
    rw [blocks]
    exact ih found
  | payloadAttestation _ voted ih =>
    obtain ⟨-, blocks, states⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    rw [states] at found
    rw [blocks]
    exact ih found
  | envelope _ accepted ih =>
    obtain ⟨-, blocks, states⟩ := onExecutionPayloadEnvelope_frame accepted
    rw [states] at found
    rw [blocks]
    exact ih found
  | block _ added ih =>
    rcases onBlock_same_or_insert added with
      same | ⟨blockRoot, -, -, blocks, -, _, -, -, states⟩
    · subst same
      exact ih found
    rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : blockRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at found ⊢
      subst found
      exact ⟨_, rfl, rfl⟩
    · simp only [same, ↓reduceIte] at found ⊢
      exact ih found

/-- A payload of a reachable store is at the fork of its block, which is from Gloas. -/
theorem Reachable.payload_fork (reachable : Reachable config anchorState anchorBlock store)
    {root : Root} {envelope : ForkedExecutionPayloadEnvelope preset}
    (found : store.payloads[root]? = some envelope) :
    ∃ block, store.blocks[root]? = some block ∧ block.fork = envelope.fork ∧
      .glamsterdam ≤ envelope.fork := by
  induction reachable generalizing root envelope with
  | anchor made =>
    obtain ⟨_, -, -, -, -, payloads, -⟩ := getForkchoiceStore_fields made
    rw [payloads] at found
    simp at found
  | tick _ ticked ih =>
    obtain ⟨-, -, blocks, -⟩ := onTick_frame ticked
    rw [(onTick_sameMaps ticked).2.1] at found
    rw [blocks]
    exact ih found
  | attestation _ attested ih =>
    obtain ⟨-, blocks, -⟩ := onAttestation_frame attested
    rw [(onAttestation_maps attested).1] at found
    rw [blocks]
    exact ih found
  | attesterSlashing _ slashed ih =>
    obtain ⟨-, blocks, -⟩ := onAttesterSlashing_frame slashed
    rw [(onAttesterSlashing_sameMaps slashed).2.1] at found
    rw [blocks]
    exact ih found
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih found
  | @envelope _ _ _ _ _ gloas signed prev accepted ih =>
    obtain ⟨state, stateFound, -, -, rfl⟩ := onExecutionPayloadEnvelope_ok accepted
    simp only [getElem?_insert_root] at found
    by_cases same : signed.message.beaconBlockRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at found stateFound
      subst found
      obtain ⟨block, known, sameFork⟩ := prev.blockState_fork stateFound
      exact ⟨block, known, sameFork, gloas⟩
    · simp only [same, ↓reduceIte] at found
      exact ih found
  | block _ added ih =>
    rcases onBlock_maps added with same | ⟨-, -, -, -, -, payloads, -⟩
    · subst same
      exact ih found
    rw [payloads] at found
    obtain ⟨block, known, same, gloas⟩ := ih found
    exact ⟨block, onBlock_blocks_of_found added known, same, gloas⟩

/-! ## The state of each checkpoint, from the state after its block -/

/-- Each state that the store keeps for a checkpoint is the state of its block at its epoch.

That is the state after its block, advanced to the start of the epoch when it is earlier.

The advance crosses the upgrades on the way, so the state is at the fork of that slot.

The slots run with a setting of the signature checks that the given predicate allows. -/
def CheckpointStatesAdvanced (config : Config) (allowed : SignatureChecks → Prop)
    (store : Store preset) : Prop :=
  ∀ ⦃checkpoint : Checkpoint⦄ ⦃state : ForkedBeaconState preset⦄,
    store.checkpointStates[checkpoint]? = some state →
      ∃ checks, allowed checks ∧
        store.forkedBlockStateAtEpoch config checks checkpoint.root checkpoint.epoch = .ok state

/-- A store whose block states only grow keeps the link of the checkpoint states it keeps. -/
theorem CheckpointStatesAdvanced.of_states {allowed : SignatureChecks → Prop}
    {after : Store preset} (holds : store.CheckpointStatesAdvanced config allowed)
    (states : ∀ {root : Root} {state : ForkedBeaconState preset},
      store.blockStates[root]? = some state → after.blockStates[root]? = some state)
    (kept : after.checkpointStates = store.checkpointStates) :
    after.CheckpointStatesAdvanced config allowed := by
  intro checkpoint state found
  rw [kept] at found
  obtain ⟨checks, ok, computed⟩ := holds found
  obtain ⟨base, start, baseFound, rest⟩ := forkedBlockStateAtEpoch_ok_iff.mp computed
  exact ⟨checks, ok, forkedBlockStateAtEpoch_ok_iff.mpr ⟨base, start, states baseFound, rest⟩⟩

/-- A store with the same states of blocks and of checkpoints keeps their link. -/
theorem CheckpointStatesAdvanced.of_maps {allowed : SignatureChecks → Prop}
    {after : Store preset} (holds : store.CheckpointStatesAdvanced config allowed)
    (states : after.blockStates = store.blockStates)
    (kept : after.checkpointStates = store.checkpointStates) :
    after.CheckpointStatesAdvanced config allowed :=
  holds.of_states (fun found => states ▸ found) kept

/-- The store built from an anchor keeps the anchor state for its checkpoint.

That state is at the start of its epoch or later, so it is the state of its block at that epoch. -/
theorem CheckpointStatesAdvanced.anchor {allowed : SignatureChecks → Prop}
    {checks : SignatureChecks} (ok : allowed checks)
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store) :
    store.CheckpointStatesAdvanced config allowed := by
  obtain ⟨anchorRoot, rootOk, states⟩ := getForkchoiceStore_checkpointStates made
  obtain ⟨_, rootOk', -, blockStates⟩ := getForkchoiceStore_maps made
  rw [rootOk, Except.ok.injEq] at rootOk'
  subst rootOk'
  intro checkpoint state found
  rw [states, Std.TreeMap.getElem?_insert] at found
  split at found
  · rename_i same
    cases found
    obtain rfl := Checkpoint.eq_of_compare_eq same
    have startOk := computeStartSlotAtEpoch_computeEpochAtSlot (preset := preset)
      anchorState.slot
    refine ⟨checks, ok, forkedBlockStateAtEpoch_ok_iff.mpr
      ⟨_, _, by simp [blockStates], startOk, .inl ⟨?_, rfl⟩⟩⟩
    obtain ⟨-, value⟩ := computeStartSlotAtEpoch_ok_iff.mp startOk
    rw [UInt64.le_iff_toNat_le, value, computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_mul_le_self _ _
  · simp at found

/-- An attestation handled with an allowed setting keeps each checkpoint state linked to its block.

Its target state is the state of the target's block at the target's epoch. -/
theorem CheckpointStatesAdvanced.onAttestation {allowed : SignatureChecks → Prop} {fork : Fork}
    {after : Store preset} {checks : SignatureChecks} {attestation : Attestation preset fork}
    {source : AttestationSource fork} (ok : allowed checks)
    (holds : store.CheckpointStatesAdvanced config allowed)
    (attested : store.onAttestation config checks attestation source = .ok after) :
    after.CheckpointStatesAdvanced config allowed := by
  obtain ⟨-, -, states, -⟩ := onAttestation_frame attested
  rcases (onAttestation_maps attested).2.2.2.2 with kept | ⟨computedState, computed, checkpoints⟩
  · exact holds.of_maps states kept
  intro checkpoint state found
  rw [checkpoints, Std.TreeMap.getElem?_insert] at found
  split at found
  · rename_i same
    cases found
    obtain rfl := Checkpoint.eq_of_compare_eq same
    obtain ⟨base, start, baseFound, rest⟩ := forkedBlockStateAtEpoch_ok_iff.mp computed
    exact ⟨checks, ok, forkedBlockStateAtEpoch_ok_iff.mpr ⟨base, start, states ▸ baseFound, rest⟩⟩
  · obtain ⟨held, heldOk, heldComputed⟩ := holds found
    obtain ⟨base, start, baseFound, rest⟩ := forkedBlockStateAtEpoch_ok_iff.mp heldComputed
    exact ⟨held, heldOk,
      forkedBlockStateAtEpoch_ok_iff.mpr ⟨base, start, states ▸ baseFound, rest⟩⟩

/-- A block of a reachable store keeps each checkpoint state linked to the state of its block.

A new block adds its state at a root that has no state yet. -/
theorem CheckpointStatesAdvanced.onBlock {allowed : SignatureChecks → Prop} {fork : Fork}
    {after : Store preset} {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (prior : Reachable config anchorState anchorBlock store)
    (holds : store.CheckpointStatesAdvanced config allowed)
    (added : store.onBlock config checks sources signed = .ok after) :
    after.CheckpointStatesAdvanced config allowed := by
  rcases onBlock_maps added with same | ⟨blockRoot, fresh, -, ⟨_, states⟩, checkpoints, -, -⟩
  · subst same
    exact holds
  refine holds.of_states (fun {root} {state} found => ?_) checkpoints
  have other : blockRoot ≠ root := by
    rintro rfl
    obtain ⟨_, known, -⟩ := prior.blockState_fork found
    rw [fresh] at known
    cases known
  rw [states, getElem?_insert_root]
  simp only [other, ↓reduceIte]
  exact found

/-- Each state that a reachable store keeps for a checkpoint is the state of its block at its epoch.

That is the state after its block, advanced to the start of the epoch when it is earlier.

The advance crosses the upgrades on the way.

The slots may run with any setting of the signature checks. -/
theorem Reachable.checkpointStatesAdvanced
    (reachable : Reachable config anchorState anchorBlock store) :
    store.CheckpointStatesAdvanced config (fun _ => True) := by
  induction reachable with
  | anchor made => exact .anchor (checks := .acceptAll) trivial made
  | tick _ ticked ih => exact ih.of_maps (onTick_frame ticked).2.2.2 (onTick_sameMaps ticked).1
  | block prev added ih => exact .onBlock prev ih added
  | attestation _ attested ih => exact .onAttestation trivial ih attested
  | attesterSlashing _ slashed ih =>
    exact ih.of_maps (onAttesterSlashing_frame slashed).2.2.1
      (onAttesterSlashing_sameMaps slashed).1
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- The state of a checkpoint of a reachable store is at the fork of the state after its block.

Or it is at a later fork, when the state after its block crossed an upgrade to its epoch. -/
theorem Reachable.checkpointState_fork (reachable : Reachable config anchorState anchorBlock store)
    {checkpoint : Checkpoint} {state : ForkedBeaconState preset}
    (found : store.checkpointStates[checkpoint]? = some state) :
    ∃ blockState, store.blockStates[checkpoint.root]? = some blockState ∧
      blockState.fork ≤ state.fork := by
  obtain ⟨_, -, computed⟩ := reachable.checkpointStatesAdvanced found
  obtain ⟨base, start, baseFound, -, advanced⟩ := forkedBlockStateAtEpoch_ok_iff.mp computed
  rcases advanced with ⟨-, rfl⟩ | ⟨-, slots⟩
  · exact ⟨_, baseFound, Nat.le_refl _⟩
  · exact ⟨_, baseFound, processSlotsAcross_fork_le slots⟩

/-- A key of the deadlines or of a vote map of a reachable store is a block from Gloas. -/
private theorem keyIn_fork (reachable : Reachable config anchorState anchorBlock store)
    {root : Root} (inStore : KeyIn store root) :
    ∃ block, store.blocks[root]? = some block ∧ .glamsterdam ≤ block.fork := by
  induction reachable generalizing root with
  | anchor made =>
    obtain ⟨anchorRoot, hashed, blocks, -⟩ := getForkchoiceStore_maps made
    obtain ⟨anchorRoot', hashed', -, -, ptc, -, timely, available⟩ :=
      getForkchoiceStore_fields made
    rw [hashed] at hashed'
    cases hashed'
    rw [KeyIn, ptc, timely, available] at inStore
    by_cases gloas : Fork.glamsterdam ≤ anchorFork
    · simp only [gloas, ↓reduceIte] at inStore
      have same : anchorRoot = root := by
        rcases inStore with found | found | found <;>
          exact (isSome_of_insert found).resolve_right (by simp)
      subst same
      refine ⟨⟨anchorFork, anchorBlock⟩, ?_, gloas⟩
      rw [blocks, getElem?_insert_root]
      simp
    · simp [gloas] at inStore
  | tick _ ticked ih =>
    obtain ⟨-, -, blocks, -⟩ := onTick_frame ticked
    rw [blocks]
    exact ih ((onTick_sameMaps ticked).keyIn inStore)
  | attestation _ attested ih =>
    obtain ⟨-, blocks, -⟩ := onAttestation_frame attested
    obtain ⟨-, ptc, timely, available, -⟩ := onAttestation_maps attested
    rw [KeyIn, ptc, timely, available] at inStore
    rw [blocks]
    exact ih inStore
  | attesterSlashing _ slashed ih =>
    obtain ⟨-, blocks, -⟩ := onAttesterSlashing_frame slashed
    rw [blocks]
    exact ih ((onAttesterSlashing_sameMaps slashed).keyIn inStore)
  | payloadAttestation _ voted ih =>
    obtain ⟨-, blocks, -⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    rw [blocks]
    exact ih (onPayloadAttestationMessage_keyIn voted inStore)
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih inStore
  | @block blockFork _ _ _ _ signed _ added ih =>
    rcases onBlock_maps added with same | ⟨blockRoot, -, blocks, -, -, -, keys⟩
    · subst same
      exact ih inStore
    rcases keys root inStore with old | ⟨rfl, gloas⟩
    · obtain ⟨block, known, gloas⟩ := ih old
      exact ⟨block, onBlock_blocks_of_found added known, gloas⟩
    · refine ⟨⟨blockFork, signed.message⟩, ?_, gloas⟩
      rw [blocks, getElem?_insert_root]
      simp

/-- A block with a deadline of the payload committee in a reachable store is from Gloas. -/
theorem Reachable.ptcTimeliness_fork (reachable : Reachable config anchorState anchorBlock store)
    {root : Root} {timely : Bool} (found : store.ptcTimeliness[root]? = some timely) :
    ∃ block, store.blocks[root]? = some block ∧ .glamsterdam ≤ block.fork := by
  exact keyIn_fork reachable (.inl (by simp [found]))

/-- A block with timeliness votes of the payload committee in a reachable store is from Gloas. -/
theorem Reachable.payloadTimelinessVote_fork
    (reachable : Reachable config anchorState anchorBlock store) {root : Root}
    {votes : Array (Option Bool)} (found : store.payloadTimelinessVote[root]? = some votes) :
    ∃ block, store.blocks[root]? = some block ∧ .glamsterdam ≤ block.fork := by
  exact keyIn_fork reachable (.inr (.inl (by simp [found])))

/-- A block with availability votes of the payload committee in a reachable store is from Gloas. -/
theorem Reachable.payloadDataAvailabilityVote_fork
    (reachable : Reachable config anchorState anchorBlock store) {root : Root}
    {votes : Array (Option Bool)} (found : store.payloadDataAvailabilityVote[root]? = some votes) :
    ∃ block, store.blocks[root]? = some block ∧ .glamsterdam ≤ block.fork := by
  exact keyIn_fork reachable (.inr (.inr (by simp [found])))

/-! ## The sizes of the votes of the payload committee -/

/-- Each vote of the store sits at a block of the map, with one entry per member of its committee.
-/
private abbrev SizedBy (blocks : Std.TreeMap Root (ForkedBeaconBlock preset))
    (store : Store preset) : Prop :=
  ∀ (root : Root) (votes : Array (Option Bool)),
    (store.payloadTimelinessVote[root]? = some votes ∨
      store.payloadDataAvailabilityVote[root]? = some votes) →
    ∃ block, blocks[root]? = some block ∧ votes.size = (ptcSize preset block.fork).toNat

private theorem SizedBy.of_votes {blocks : Std.TreeMap Root (ForkedBeaconBlock preset)}
    {a b : Store preset} (timely : b.payloadTimelinessVote = a.payloadTimelinessVote)
    (available : b.payloadDataAvailabilityVote = a.payloadDataAvailabilityVote)
    (sized : SizedBy blocks a) : SizedBy blocks b := by
  intro root votes found
  rw [timely, available] at found
  exact sized root votes found

private theorem SizedBy.of_sameMaps {blocks : Std.TreeMap Root (ForkedBeaconBlock preset)}
    {a b : Store preset} (same : SameMaps a b) (sized : SizedBy blocks a) : SizedBy blocks b :=
  SizedBy.of_votes same.2.2.2.1 same.2.2.2.2 sized

private theorem SizedBy.mono {blocks larger : Std.TreeMap Root (ForkedBeaconBlock preset)}
    {store : Store preset}
    (grows : ∀ (r : Root) (block : ForkedBeaconBlock preset),
      blocks[r]? = some block → larger[r]? = some block)
    (sized : SizedBy blocks store) : SizedBy larger store := by
  intro root votes found
  obtain ⟨block, held, size⟩ := sized root votes found
  exact ⟨block, grows root block held, size⟩

/-- Inserting at a block a vote of each kind of the size of its committee keeps the sizes. -/
private theorem SizedBy.insert {blocks : Std.TreeMap Root (ForkedBeaconBlock preset)}
    {a : Store preset} {root : Root} {block : ForkedBeaconBlock preset}
    {timeliness availability : Array (Option Bool)} (sized : SizedBy blocks a)
    (held : blocks[root]? = some block)
    (timelySize : timeliness.size = (ptcSize preset block.fork).toNat)
    (availableSize : availability.size = (ptcSize preset block.fork).toNat) :
    SizedBy blocks ({ a with
      payloadTimelinessVote := a.payloadTimelinessVote.insert root timeliness
      payloadDataAvailabilityVote := a.payloadDataAvailabilityVote.insert root availability } :
        Store preset) := by
  intro r votes found
  simp only [getElem?_insert_root] at found
  rcases found with found | found <;> split at found
  · rename_i same
    subst same
    cases found
    exact ⟨block, held, timelySize⟩
  · exact sized r votes (.inl found)
  · rename_i same
    subst same
    cases found
    exact ⟨block, held, availableSize⟩
  · exact sized r votes (.inr found)

private theorem recordPtcVotes_sizedBy {blocks : Std.TreeMap Root (ForkedBeaconBlock preset)}
    {fork : Fork} {a after : Store preset} {data : PayloadAttestationData}
    {positions : List (Fin (ptcSize preset fork).toNat)}
    (recorded : a.recordPtcVotes data positions = .ok after) (sized : SizedBy blocks a) :
    SizedBy blocks after := by
  obtain ⟨timeliness, availability, _, _, timelyFound, availableFound, timelySet, availableSet,
    rfl⟩ := recordPtcVotes_ok recorded
  obtain ⟨block, held, timelySize⟩ := sized _ _ (.inl timelyFound)
  obtain ⟨other, heldOther, availableSize⟩ := sized _ _ (.inr availableFound)
  cases held.symm.trans heldOther
  exact SizedBy.insert sized held ((setPtcVotes_ok timelySet).1.trans timelySize)
    ((setPtcVotes_ok availableSet).1.trans availableSize)

/-- A vote of the payload committee keeps the sizes of the votes, whatever its fork. -/
private theorem onPayloadAttestationMessage_sizedBy
    {blocks : Std.TreeMap Root (ForkedBeaconBlock preset)} {fork : Fork} {a after : Store preset}
    {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
    {message : PayloadAttestationMessage fork} {isFromBlock : Bool}
    (accepted : a.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) (sized : SizedBy blocks a) : SizedBy blocks after := by
  unfold onPayloadAttestationMessage at accepted
  simp only [bind_ok_iff] at accepted
  obtain ⟨⟨_, _⟩, _, accepted⟩ := accepted
  dsimp only at accepted
  split at accepted
  · simp only [pure, Except.pure, Except.ok.injEq] at accepted
    subst accepted
    exact sized
  · split at accepted
    · simp only [bind_ok_iff] at accepted
      obtain ⟨_, _, _, _, accepted⟩ := accepted
      split at accepted
      · exact recordPtcVotes_sizedBy (by simpa using accepted) sized
      · simp only [bind_ok_iff] at accepted
        obtain ⟨_, -, accepted⟩ := accepted
        exact recordPtcVotes_sizedBy accepted sized
    · simp [throw, throwThe, MonadExceptOf.throw] at accepted

private theorem notifyPtcMessages_sizedBy {blocks : Std.TreeMap Root (ForkedBeaconBlock preset)}
    {fork : Fork} {a after : Store preset} {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {state : BeaconState preset fork}
    {attestations : List (PayloadAttestation preset)}
    (notified : a.notifyPtcMessages config checks gloas state attestations = .ok after)
    (sized : SizedBy blocks a) : SizedBy blocks after := by
  unfold notifyPtcMessages at notified
  split at notified
  · simp only [pure, Except.pure, Except.ok.injEq] at notified
    subst notified
    exact sized
  · refine foldlM_ok_invariant (SizedBy blocks) (fun other attestation next held step => ?_)
      sized notified
    simp only [bind_ok_iff] at step
    obtain ⟨_, _, step⟩ := step
    exact foldlM_ok_invariant (SizedBy blocks) (fun _ _ _ held step =>
      onPayloadAttestationMessage_sizedBy step held) held step

/-- The votes on a new block, held in the map at its fork, keep the sizes. -/
private theorem recordBlockPtcVotes_sizedBy
    {blocks : Std.TreeMap Root (ForkedBeaconBlock preset)} {fork : Fork} {a after : Store preset}
    {checks : SignatureChecks} {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
    {state : BeaconState preset fork}
    (recorded : a.recordBlockPtcVotes config checks signed blockRoot state = .ok after)
    (held : blocks[blockRoot]? = some ⟨fork, signed.message⟩) (sized : SizedBy blocks a) :
    SizedBy blocks after := by
  unfold recordBlockPtcVotes at recorded
  split at recorded
  · dsimp only at recorded
    exact notifyPtcMessages_sizedBy recorded
      (SizedBy.insert sized held Array.size_replicate Array.size_replicate)
  · simp only [pure, Except.pure, Except.ok.injEq] at recorded
    subst recorded
    exact sized

/-- Recording the timeliness of a block keeps the votes, at every fork. -/
private theorem recordBlockTimeliness_votes {fork : Fork} {a after : Store preset} {root : Root}
    (recorded : a.recordBlockTimeliness config fork root = .ok after) :
    after.payloadTimelinessVote = a.payloadTimelinessVote ∧
      after.payloadDataAvailabilityVote = a.payloadDataAvailabilityVote := by
  unfold recordBlockTimeliness at recorded
  simp only [bind_ok_iff, pure, Except.pure] at recorded
  obtain ⟨_, _, _, _, _, _, _, _, recorded⟩ := recorded
  split at recorded
  · simp only [bind_ok_iff, Except.ok.injEq] at recorded
    obtain ⟨_, _, rfl⟩ := recorded
    exact ⟨rfl, rfl⟩
  · cases recorded
    exact ⟨rfl, rfl⟩

/-- A block keeps the votes sized by the blocks of the store, with its own among them. -/
private theorem onBlock_sizedBy {fork : Fork} {a after : Store preset}
    {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork}
    (added : a.onBlock config checks sources signed = .ok after) (sized : SizedBy a.blocks a) :
    SizedBy after.blocks after := by
  cases root : SszType.hashTreeRoot signed.message with
  | error e => simp [onBlock, root, bind, Except.bind, Except.mapError] at added
  | ok blockRoot =>
    by_cases known : a.blocks.contains blockRoot
    · rw [onBlock_known root known] at added
      cases added
      exact sized
    · obtain ⟨blocks, -⟩ := onBlock_insert root known added
      rw [blocks]
      simp only [onBlock, root, known, bind, Except.bind, Except.mapError, ↓reduceIte,
        Bool.false_eq_true] at added
      unfold addBlock at added
      simp only [bind_ok_iff] at added
      obtain ⟨state, -, -, -, head, -, voted, vote, recorded, record, boosted, boost, added⟩ :=
        added
      have fresh : a.blocks[blockRoot]? = none :=
        Std.TreeMap.getElem?_eq_none_of_contains_eq_false (Bool.eq_false_iff.mpr known)
      -- The old votes sit at old blocks, so not at the new root.
      have grown : SizedBy (a.blocks.insert blockRoot ⟨fork, signed.message⟩) a :=
        SizedBy.mono (fun r block held => by
          rw [getElem?_insert_root]
          split
          · rename_i same
            subst same
            rw [fresh] at held
            cases held
          · exact held) sized
      have held : (a.blocks.insert blockRoot ⟨fork, signed.message⟩)[blockRoot]? =
          some ⟨fork, signed.message⟩ := by
        rw [getElem?_insert_root]
        simp
      have v0 := recordBlockPtcVotes_sizedBy vote held (SizedBy.of_votes rfl rfl grown)
      obtain ⟨t1, a1⟩ := recordBlockTimeliness_votes record
      exact SizedBy.of_sameMaps
        ((updateCheckpoints_sameMaps _ _ _).trans (computePulledUpTip_sameMaps added))
        (SizedBy.of_sameMaps (updateProposerBoostRoot_sameMaps boost)
          (SizedBy.of_votes t1 a1 v0))

/-- In a reachable store each vote of the payload committee sits at a block, sized by its fork. -/
private theorem Reachable.sizedBy (reachable : Reachable config anchorState anchorBlock store) :
    SizedBy store.blocks store := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRoot, hashed, blocks, -⟩ := getForkchoiceStore_maps made
    obtain ⟨anchorRoot', hashed', -, -, -, -, timely, available⟩ :=
      getForkchoiceStore_fields made
    rw [hashed] at hashed'
    cases hashed'
    intro root votes found
    rw [timely, available] at found
    rw [blocks, getElem?_insert_root]
    by_cases gloas : Fork.glamsterdam ≤ anchorFork
    · simp only [gloas, ↓reduceIte, getElem?_insert_root, Std.TreeMap.getElem?_emptyc] at found
      rcases found with found | found <;> split at found <;> cases found <;>
        rename_i same <;> simp only [same, ↓reduceIte] <;>
        exact ⟨_, rfl, Array.size_replicate⟩
    · simp [gloas] at found
  | tick _ ticked ih =>
    obtain ⟨-, -, blocks, -⟩ := onTick_frame ticked
    rw [blocks]
    exact SizedBy.of_sameMaps (onTick_sameMaps ticked) ih
  | attestation _ attested ih =>
    obtain ⟨-, blocks, -⟩ := onAttestation_frame attested
    obtain ⟨-, -, timely, available, -⟩ := onAttestation_maps attested
    rw [blocks]
    exact SizedBy.of_votes timely available ih
  | attesterSlashing _ slashed ih =>
    obtain ⟨-, blocks, -⟩ := onAttesterSlashing_frame slashed
    rw [blocks]
    exact SizedBy.of_sameMaps (onAttesterSlashing_sameMaps slashed) ih
  | payloadAttestation _ voted ih =>
    have sized := onPayloadAttestationMessage_sizedBy voted ih
    obtain ⟨-, blocks, -⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    rw [blocks]
    exact sized
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih
  | block _ added ih => exact onBlock_sizedBy added ih

/-- In a reachable store each timeliness vote on a block has the size of the block's committee. -/
theorem Reachable.payloadTimelinessVote_size
    (reachable : Reachable config anchorState anchorBlock store) {root : Root}
    {block : ForkedBeaconBlock preset} {votes : Array (Option Bool)}
    (held : store.blocks[root]? = some block)
    (found : store.payloadTimelinessVote[root]? = some votes) :
    votes.size = (ptcSize preset block.fork).toNat := by
  obtain ⟨other, heldOther, size⟩ := reachable.sizedBy root votes (.inl found)
  cases held.symm.trans heldOther
  exact size

/-- In a reachable store each availability vote on a block has the size of the block's committee.
-/
theorem Reachable.payloadDataAvailabilityVote_size
    (reachable : Reachable config anchorState anchorBlock store) {root : Root}
    {block : ForkedBeaconBlock preset} {votes : Array (Option Bool)}
    (held : store.blocks[root]? = some block)
    (found : store.payloadDataAvailabilityVote[root]? = some votes) :
    votes.size = (ptcSize preset block.fork).toNat := by
  obtain ⟨other, heldOther, size⟩ := reachable.sizedBy root votes (.inr found)
  cases held.symm.trans heldOther
  exact size

/-- Each block of a reachable store has the state after it, at the fork of the block. -/
theorem Reachable.blockState_of_block (reachable : Reachable config anchorState anchorBlock store)
    {root : Root} {block : ForkedBeaconBlock preset} (held : store.blocks[root]? = some block) :
    ∃ state, store.blockStates[root]? = some ⟨block.fork, state⟩ := by
  induction reachable generalizing root block with
  | anchor made =>
    obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
    rw [blocks, getElem?_insert_root] at held
    rw [states, getElem?_insert_root]
    by_cases same : anchorRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at held ⊢
      subst held
      exact ⟨_, rfl⟩
    · simp [same] at held
  | tick _ ticked ih =>
    obtain ⟨-, -, blocks, states⟩ := onTick_frame ticked
    rw [blocks] at held
    rw [states]
    exact ih held
  | attestation _ attested ih =>
    obtain ⟨-, blocks, states, -⟩ := onAttestation_frame attested
    rw [blocks] at held
    rw [states]
    exact ih held
  | attesterSlashing _ slashed ih =>
    obtain ⟨-, blocks, states, -⟩ := onAttesterSlashing_frame slashed
    rw [blocks] at held
    rw [states]
    exact ih held
  | payloadAttestation _ voted ih =>
    obtain ⟨-, blocks, states⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    rw [blocks] at held
    rw [states]
    exact ih held
  | envelope _ accepted ih =>
    obtain ⟨-, blocks, states⟩ := onExecutionPayloadEnvelope_frame accepted
    rw [blocks] at held
    rw [states]
    exact ih held
  | block _ added ih =>
    rcases onBlock_same_or_insert added with
      same | ⟨blockRoot, -, -, blocks, _, state, -, -, states⟩
    · subst same
      exact ih held
    rw [blocks, getElem?_insert_root] at held
    rw [states, getElem?_insert_root]
    by_cases same : blockRoot = root
    · simp only [same, ↓reduceIte, Option.some.injEq] at held ⊢
      subst held
      exact ⟨_, rfl⟩
    · simp only [same, ↓reduceIte] at held ⊢
      exact ih held

/-! ## The invariants of the block topic over every fork -/

/-- A block across the upgrades runs on a state at an earlier slot.

It leaves the state at its own slot.

It keeps the genesis time, and from Gloas it leaves its own bid as the latest bid. -/
private theorem stateTransitionAcross_facts {fork : Fork} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {forked : ForkedBeaconState preset}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    {after : BeaconState preset fork}
    (computed :
      stateTransitionAcross config checks engine forked signed validateResult = .ok after) :
    forked.state.slot < signed.message.slot ∧ after.slot = signed.message.slot ∧
      after.genesisTime = forked.state.genesisTime ∧
      ∀ gloas : .glamsterdam ≤ fork,
        after.latestExecutionPayloadBid gloas =
          (signed.message.body.signedExecutionPayloadBid gloas).message := by
  obtain ⟨advanced, slots, applied⟩ := stateTransitionAcross_ok computed
  obtain ⟨run, rfl⟩ := applySignedBlock_steps applied
  have frame := frame_processBlock run.processedOk
  have reached := processSlotsAcross_slot slots
  exact ⟨reached.1, frame.slot.trans reached.2,
    frame.genesisTime.trans (genesisTime_processSlotsAcross slots),
    fun gloas => latestExecutionPayloadBid_processBlock gloas run.processedOk⟩

/-- A store with the same blocks and states keeps its links at every fork. -/
private theorem linkedAll_of_maps {orphanParent : Root} {after : Store preset}
    (linked : ∀ other, store.Linked other orphanParent)
    (blocks : after.blocks = store.blocks) (states : after.blockStates = store.blockStates) :
    ∀ other, after.Linked other orphanParent :=
  fun other => (linked other).of_maps blocks states

/-- A new block keeps the links at every fork under three conditions.

The state of its parent, of any fork, must sit at an earlier slot, and its own state at its slot.

Its root must differ from the given parent root. -/
private theorem linkedAll_insert {orphanParent root : Root} {after : Store preset}
    {fork : Fork} {block : BeaconBlock preset fork} {pre : ForkedBeaconState preset}
    {state : BeaconState preset fork} (linked : ∀ other, store.Linked other orphanParent)
    (new : store.blocks[root]? = none) (notOrphanParent : root ≠ orphanParent)
    (parentState : store.blockStates[block.parentRoot]? = some pre)
    (earlier : pre.state.slot < block.slot) (atSlot : state.slot = block.slot)
    (blocks : after.blocks = store.blocks.insert root ⟨fork, block⟩)
    (states : after.blockStates = store.blockStates.insert root ⟨fork, state⟩) :
    ∀ other, after.Linked other orphanParent := by
  obtain ⟨parent, parentFound, parentLe⟩ := (linked pre.fork).stateAfter _ pre.state parentState
  have parentNe : block.parentRoot ≠ root := fun same => by
    rw [same, new] at parentFound
    cases parentFound
  intro other
  refine ⟨fun r s found => ?_, fun r b found unknown => ?_, fun r b p found parentOf => ?_⟩
  · rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : root = r
    · simp only [same, ↓reduceIte, Option.some.injEq, ForkedBeaconState.mk.injEq] at found ⊢
      obtain ⟨rfl, found⟩ := found
      obtain rfl := eq_of_heq found
      exact ⟨_, rfl, atSlot ▸ UInt64.le_refl _⟩
    · simp only [same, ↓reduceIte] at found ⊢
      exact (linked other).stateAfter r s found
  · rw [blocks, getElem?_insert_root] at found unknown
    by_cases same : root = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      subst found
      simp only [ForkedBeaconBlock.parentRoot_mk, Ne.symm parentNe, ↓reduceIte, parentFound]
        at unknown
      cases unknown
    · simp only [same, ↓reduceIte] at found
      by_cases hits : root = b.parentRoot
      · simp [hits] at unknown
      · simp only [hits, ↓reduceIte] at unknown
        exact (linked other).orphan r b found unknown
  · rw [blocks, getElem?_insert_root] at found parentOf
    by_cases same : root = r
    · simp only [same, ↓reduceIte, Option.some.injEq] at found
      subst found
      simp only [ForkedBeaconBlock.parentRoot_mk, Ne.symm parentNe, ↓reduceIte, parentFound,
        Option.some.injEq] at parentOf
      subst parentOf
      exact UInt64.lt_of_le_of_lt parentLe earlier
    · simp only [same, ↓reduceIte] at found
      by_cases hits : root = b.parentRoot
      · have orphaned := (linked other).orphan r b found (hits ▸ new)
        exact absurd (hits.trans orphaned) notOrphanParent
      · simp only [hits, ↓reduceIte] at parentOf
        exact (linked other).parentsBelow r b p found parentOf

/-- A reachable store is linked at every fork under the parent root of the anchor.

Otherwise it knows that root.

That needs the anchor block at or before the slot of the anchor state. -/
theorem Reachable.linked (reachable : Reachable config anchorState anchorBlock store)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) :
    (∀ other, store.Linked other anchorBlock.parentRoot) ∨
      store.blocks.contains anchorBlock.parentRoot := by
  induction reachable with
  | @anchor st made =>
    -- The anchor store keeps one state, of the anchor fork.
    obtain ⟨anchorRoot, -, -, states⟩ := getForkchoiceStore_maps made
    have only : ∀ {root : Root} {forked : ForkedBeaconState preset},
        st.blockStates[root]? = some forked → forked.fork = anchorFork := by
      intro root forked found
      rw [states, getElem?_insert_root] at found
      by_cases same : anchorRoot = root
      · simp only [same, ↓reduceIte, Option.some.injEq] at found
        rw [← found]
      · simp [same] at found
    exact (linked_getForkchoiceStore made anchorSlot).imp_left (·.of_fork only)
  | tick _ ticked holds =>
    obtain ⟨-, -, blocks, states⟩ := onTick_frame ticked
    exact holds.imp (linkedAll_of_maps · blocks states) (blocks ▸ ·)
  | attestation _ attested holds =>
    obtain ⟨-, blocks, states, -⟩ := onAttestation_frame attested
    exact holds.imp (linkedAll_of_maps · blocks states) (blocks ▸ ·)
  | attesterSlashing _ slashed holds =>
    obtain ⟨-, blocks, states, -⟩ := onAttesterSlashing_frame slashed
    exact holds.imp (linkedAll_of_maps · blocks states) (blocks ▸ ·)
  | payloadAttestation _ voted holds =>
    obtain ⟨-, blocks, states⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    exact holds.imp (linkedAll_of_maps · blocks states) (blocks ▸ ·)
  | envelope _ accepted holds =>
    obtain ⟨-, blocks, states⟩ := onExecutionPayloadEnvelope_frame accepted
    exact holds.imp (linkedAll_of_maps · blocks states) (blocks ▸ ·)
  | @block fork before after checks sources signed _ added holds =>
    rcases onBlock_same_or_insert added with same | ⟨blockRoot, -, new, blocks, inserted⟩
    · exact same ▸ holds
    obtain ⟨pre, state, parentState, transition, states⟩ := inserted
    have contains : ∀ root, before.blocks.contains root → after.blocks.contains root := by
      intro root known
      rw [blocks, Std.TreeMap.contains_insert]
      exact Bool.or_eq_true_iff.mpr (.inr known)
    rcases holds with linked | known
    · by_cases hits : blockRoot = anchorBlock.parentRoot
      · right
        rw [blocks, ← hits]
        simp
      · obtain ⟨earlier, atSlot, -⟩ := stateTransitionAcross_facts transition
        exact .inl (linkedAll_insert linked new hits parentState earlier atSlot blocks states)
    · exact .inr (contains _ known)

/-- A store with the same states keeps one genesis time across the forks. -/
private theorem oneGenesisTimeAcross_of_states {after : Store preset}
    (one : store.OneGenesisTimeAcross) (states : after.blockStates = store.blockStates) :
    after.OneGenesisTimeAcross :=
  fun found otherFound => one (states ▸ found) (states ▸ otherFound)

/-- All the states of a reachable store have one genesis time, whatever their forks.

The anchor store keeps one state, and each block and each upgrade keeps the genesis time. -/
theorem Reachable.oneGenesisTimeAcross
    (reachable : Reachable config anchorState anchorBlock store) :
    store.OneGenesisTimeAcross := by
  induction reachable with
  | @anchor st made =>
    obtain ⟨anchorRoot, -, -, states⟩ := getForkchoiceStore_maps made
    -- The only state is the anchor state.
    have only : ∀ {r : Root} {s : ForkedBeaconState preset}, st.blockStates[r]? = some s →
        s.state.genesisTime = anchorState.genesisTime := by
      intro r s found
      rw [states, getElem?_insert_root] at found
      by_cases same : anchorRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at found
        rw [← found]
      · simp [same] at found
    intro _ _ _ _ found otherFound
    rw [only found, only otherFound]
  | tick _ ticked holds =>
    exact oneGenesisTimeAcross_of_states holds (onTick_frame ticked).2.2.2
  | attestation _ attested holds =>
    exact oneGenesisTimeAcross_of_states holds (onAttestation_frame attested).2.2.1
  | attesterSlashing _ slashed holds =>
    exact oneGenesisTimeAcross_of_states holds (onAttesterSlashing_frame slashed).2.2.1
  | payloadAttestation _ voted holds =>
    exact oneGenesisTimeAcross_of_states holds
      (onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.2
  | envelope _ accepted holds =>
    exact oneGenesisTimeAcross_of_states holds (onExecutionPayloadEnvelope_frame accepted).2.2
  | @block fork before after checks sources signed _ added holds =>
    rcases onBlock_same_or_insert added with
      same | ⟨blockRoot, -, -, -, pre, state, parentState, transition, states⟩
    · exact same ▸ holds
    -- Each state after the block has the genesis time of the parent state.
    have sameGenesis : ∀ {r : Root} {kept : ForkedBeaconState preset},
        after.blockStates[r]? = some kept → kept.state.genesisTime = pre.state.genesisTime := by
      intro r kept found
      rw [states, getElem?_insert_root] at found
      by_cases same : blockRoot = r
      · simp only [same, ↓reduceIte, Option.some.injEq] at found
        rw [← found]
        exact (stateTransitionAcross_facts transition).2.2.1
      · simp only [same, ↓reduceIte] at found
        exact holds found parentState
    intro _ _ _ _ found otherFound
    exact (sameGenesis found).trans (sameGenesis otherFound).symm

/-- Each state of a reachable store has a block at its root, at every fork.

From Gloas its latest bid has the block hash of the bid of that block.

Or else its latest block hash is the block hash of its latest bid. -/
theorem Reachable.statesKeepBids (reachable : Reachable config anchorState anchorBlock store)
    -- The anchor state must meet the same condition with the anchor block.
    (anchorBid : ∀ gloas : .glamsterdam ≤ anchorFork,
      (anchorState.latestExecutionPayloadBid gloas).blockHash =
          (anchorBlock.body.signedExecutionPayloadBid gloas).message.blockHash ∨
      anchorState.latestBlockHash gloas = (anchorState.latestExecutionPayloadBid gloas).blockHash)
    (other : Fork) : store.StatesKeepBids other := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRoot, -, blocks, states⟩ := getForkchoiceStore_maps made
    intro r s found
    rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : anchorRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq, ForkedBeaconState.mk.injEq] at found ⊢
      obtain ⟨rfl, found⟩ := found
      obtain rfl := eq_of_heq found
      exact ⟨anchorBlock, rfl, anchorBid⟩
    · simp [same] at found
  | tick _ ticked holds =>
    obtain ⟨-, -, blocks, states⟩ := onTick_frame ticked
    exact fun found => blocks ▸ holds (states ▸ found)
  | attestation _ attested holds =>
    obtain ⟨-, blocks, states, -⟩ := onAttestation_frame attested
    exact fun found => blocks ▸ holds (states ▸ found)
  | attesterSlashing _ slashed holds =>
    obtain ⟨-, blocks, states, -⟩ := onAttesterSlashing_frame slashed
    exact fun found => blocks ▸ holds (states ▸ found)
  | payloadAttestation _ voted holds =>
    obtain ⟨-, blocks, states⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    exact fun found => blocks ▸ holds (states ▸ found)
  | envelope _ accepted holds =>
    obtain ⟨-, blocks, states⟩ := onExecutionPayloadEnvelope_frame accepted
    exact fun found => blocks ▸ holds (states ▸ found)
  | @block fork before after checks sources signed _ added holds =>
    rcases onBlock_same_or_insert added with
      same | ⟨blockRoot, -, -, blocks, pre, state, -, transition, states⟩
    · exact same ▸ holds
    intro r kept found
    rw [states, getElem?_insert_root] at found
    rw [blocks, getElem?_insert_root]
    by_cases same : blockRoot = r
    · simp only [same, ↓reduceIte, Option.some.injEq, ForkedBeaconState.mk.injEq] at found ⊢
      obtain ⟨rfl, found⟩ := found
      obtain rfl := eq_of_heq found
      -- A block leaves its own bid as the latest bid of the state after it.
      exact ⟨_, rfl, fun gloas =>
        .inl (congrArg (·.blockHash) ((stateTransitionAcross_facts transition).2.2.2 gloas))⟩
    · simp only [same, ↓reduceIte] at found ⊢
      exact holds found

/-- Before Gloas a store that the handlers build at the fork of the anchor holds no payload. -/
theorem ReachableAt.payloads_eq_empty_of_lt
    (reachable : ReachableAt config anchorState anchorBlock store)
    (before : anchorFork < .glamsterdam) : store.payloads = ∅ := by
  refine eq_empty_of_getElem? fun r => ?_
  cases found : store.payloads[r]? with
  | none => rfl
  | some _ =>
    obtain ⟨block, known, same, gloas⟩ := reachable.reachable.payload_fork found
    obtain ⟨value, rfl⟩ := reachable.block_of_fork known
    rw [← same] at gloas
    exact absurd gloas (Nat.not_le_of_lt before)

/-- Before Gloas such a store holds no deadline of the payload committee. -/
theorem ReachableAt.ptcTimeliness_eq_empty_of_lt
    (reachable : ReachableAt config anchorState anchorBlock store)
    (before : anchorFork < .glamsterdam) : store.ptcTimeliness = ∅ := by
  refine eq_empty_of_getElem? fun r => ?_
  cases found : store.ptcTimeliness[r]? with
  | none => rfl
  | some _ =>
    obtain ⟨block, known, gloas⟩ := reachable.reachable.ptcTimeliness_fork found
    obtain ⟨value, rfl⟩ := reachable.block_of_fork known
    exact absurd gloas (Nat.not_le_of_lt before)

/-- Before Gloas such a store holds no timeliness vote of the payload committee. -/
theorem ReachableAt.payloadTimelinessVote_eq_empty_of_lt
    (reachable : ReachableAt config anchorState anchorBlock store)
    (before : anchorFork < .glamsterdam) : store.payloadTimelinessVote = ∅ := by
  refine eq_empty_of_getElem? fun r => ?_
  cases found : store.payloadTimelinessVote[r]? with
  | none => rfl
  | some _ =>
    obtain ⟨block, known, gloas⟩ := reachable.reachable.payloadTimelinessVote_fork found
    obtain ⟨value, rfl⟩ := reachable.block_of_fork known
    exact absurd gloas (Nat.not_le_of_lt before)

/-- Before Gloas such a store holds no availability vote of the payload committee. -/
theorem ReachableAt.payloadDataAvailabilityVote_eq_empty_of_lt
    (reachable : ReachableAt config anchorState anchorBlock store)
    (before : anchorFork < .glamsterdam) : store.payloadDataAvailabilityVote = ∅ := by
  refine eq_empty_of_getElem? fun r => ?_
  cases found : store.payloadDataAvailabilityVote[r]? with
  | none => rfl
  | some _ =>
    obtain ⟨block, known, gloas⟩ := reachable.reachable.payloadDataAvailabilityVote_fork found
    obtain ⟨value, rfl⟩ := reachable.block_of_fork known
    exact absurd gloas (Nat.not_le_of_lt before)

end Store

end EthLib.Consensus
