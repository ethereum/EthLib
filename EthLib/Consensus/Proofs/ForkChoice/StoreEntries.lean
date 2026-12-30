module

public import EthLib.Consensus.Proofs.ForkChoice.ProposerHead
public import EthLib.Consensus.Proofs.ForkChoice.Reachable
import EthLib.Base.Proofs.ErrorsMeet

/-!
# Proofs: each known block of a reachable store has its entries

Each known block has its unrealized justification, its timeliness and its payload committee votes.

The timeliness of a new block reads the clock of the store.

Before Gloas the anchor has no timeliness, so the late test returns an error on the anchor.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset}

namespace Store

/-- Each key of the five maps of the first store is a key of the same map of the second store.

No handler of a reachable store removes an entry. -/
private abbrev Keeps (fork : Fork) (a b : Store preset) : Prop :=
  (∀ r : Root, (a.unrealizedJustifications[r]?).isSome →
      (b.unrealizedJustifications[r]?).isSome) ∧
    (∀ r : Root, (a.blockTimeliness[r]?).isSome → (b.blockTimeliness[r]?).isSome) ∧
    (.glamsterdam ≤ fork →
      (∀ r : Root, (a.ptcTimeliness[r]?).isSome → (b.ptcTimeliness[r]?).isSome) ∧
      (∀ r : Root, (a.payloadTimelinessVote[r]?).isSome →
        (b.payloadTimelinessVote[r]?).isSome) ∧
      (∀ r : Root, (a.payloadDataAvailabilityVote[r]?).isSome →
        (b.payloadDataAvailabilityVote[r]?).isSome))

private theorem Keeps.refl (a : Store preset) : Keeps fork a a :=
  ⟨fun _ h => h, fun _ h => h, fun _ =>
    ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩⟩

private theorem Keeps.trans {a b c : Store preset} (ab : Keeps fork a b) (bc : Keeps fork b c) :
    Keeps fork a c :=
  ⟨fun r h => bc.1 r (ab.1 r h), fun r h => bc.2.1 r (ab.2.1 r h), fun g =>
    ⟨fun r h => (bc.2.2 g).1 r ((ab.2.2 g).1 r h),
      fun r h => (bc.2.2 g).2.1 r ((ab.2.2 g).2.1 r h),
      fun r h => (bc.2.2 g).2.2 r ((ab.2.2 g).2.2 r h)⟩⟩

private theorem Keeps.of_fields {a b : Store preset}
    (unrealized : b.unrealizedJustifications = a.unrealizedJustifications)
    (timeliness : b.blockTimeliness = a.blockTimeliness)
    (ptc : b.ptcTimeliness = a.ptcTimeliness)
    (timelyVote : b.payloadTimelinessVote = a.payloadTimelinessVote)
    (availableVote : b.payloadDataAvailabilityVote = a.payloadDataAvailabilityVote) :
    Keeps fork a b := by
  refine ⟨fun r h => ?_, fun r h => ?_, fun g => ⟨fun r h => ?_, fun r h => ?_, fun r h => ?_⟩⟩
  · rwa [unrealized]
  · rwa [timeliness]
  · rwa [ptc]
  · rwa [timelyVote]
  · rwa [availableVote]

/-- A store that keeps those keys and leaves its maps of timeliness and of payloads as they are. -/
private abbrev Fixes (fork : Fork) (a b : Store preset) : Prop :=
  Keeps fork a b ∧ b.blockTimeliness = a.blockTimeliness ∧ b.payloads = a.payloads

private theorem Fixes.refl (a : Store preset) : Fixes fork a a := ⟨.refl _, rfl, rfl⟩

private theorem Fixes.trans {a b c : Store preset} (ab : Fixes fork a b) (bc : Fixes fork b c) :
    Fixes fork a c :=
  ⟨ab.1.trans bc.1, bc.2.1.trans ab.2.1, bc.2.2.trans ab.2.2⟩

private theorem Fixes.of_fields {a b : Store preset}
    -- The second store has the unrealized justifications of the first.
    (unrealized : b.unrealizedJustifications = a.unrealizedJustifications)
    -- It has the block timeliness of the first.
    (timeliness : b.blockTimeliness = a.blockTimeliness)
    -- From Gloas, it has the timeliness for the payload committee of the first.
    (ptc : b.ptcTimeliness = a.ptcTimeliness)
    -- From Gloas, it has the payload timeliness votes of the first.
    (timelyVote : b.payloadTimelinessVote = a.payloadTimelinessVote)
    -- From Gloas, it has the data availability votes of the first.
    (availableVote : b.payloadDataAvailabilityVote = a.payloadDataAvailabilityVote)
    -- From Gloas, it has the verified payloads of the first, by reflexivity unless given.
    (payloads : b.payloads = a.payloads := by rfl) :
    -- The second store keeps the keys of the five maps, the block timeliness and the payloads.
    Fixes fork a b :=
  ⟨Keeps.of_fields unrealized timeliness ptc timelyVote availableVote, timeliness, payloads⟩

private theorem isSome_insert_of {α : Type} {m : Std.TreeMap Root α} {k r : Root} {v : α}
    (h : (m[r]?).isSome) : ((m.insert k v)[r]?).isSome := by
  rw [getElem?_insert_root]
  split <;> simp_all

private theorem isSome_insert_self {α : Type} {m : Std.TreeMap Root α} {k : Root} {v : α} :
    ((m.insert k v)[k]?).isSome := by
  simp

private theorem contains_insert_root {α : Type} {m : Std.TreeMap Root α} {k r : Root} {v : α} :
    (m.insert k v).contains r = true ↔ k = r ∨ m.contains r = true := by
  simp only [Std.TreeMap.contains_insert, Bool.or_eq_true, Std.LawfulEqCmp.compare_eq_iff_eq,
    beq_iff_eq]

variable {config : Config} {a : Store preset}

private theorem updateCheckpoints_keeps (justified finalized : Checkpoint) :
    Fixes fork a (a.updateCheckpoints justified finalized) := by
  rw [updateCheckpoints_eq]
  exact Fixes.of_fields rfl rfl rfl rfl rfl

private theorem updateUnrealizedCheckpoints_keeps (justified finalized : Checkpoint) :
    Fixes fork a (a.updateUnrealizedCheckpoints justified finalized) := by
  rw [updateUnrealizedCheckpoints_eq]
  exact Fixes.of_fields rfl rfl rfl rfl rfl

private theorem onTickPerSlot_keeps {timeMs : UInt64} {after : Store preset}
    (ticked : a.onTickPerSlot config timeMs = .ok after) : Fixes fork a after := by
  unfold onTickPerSlot at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨previous, -, current, -, ticked⟩ := ticked
  split at ticked <;>
    · obtain ⟨_, _, ticked⟩ := ticked
      split at ticked
      · simp only [pure, Except.pure, Except.ok.injEq] at ticked
        subst ticked
        exact (Fixes.of_fields (by rfl) (by rfl) (by rfl) (by rfl)
          (by rfl)).trans (updateCheckpoints_keeps _ _)
      · simp only [pure, Except.pure, Except.ok.injEq] at ticked
        subst ticked
        exact Fixes.of_fields rfl rfl rfl rfl rfl

private theorem tickToSlot_keeps {tickSlot : Slot} {start after : Store preset}
    (caught : tickToSlot config start tickSlot = .ok after) : Fixes fork start after := by
  induction start using tickToSlot.induct config tickSlot with
  | _ start ih =>
    rw [tickToSlot.eq_1] at caught
    simp only [bind_ok_iff] at caught
    obtain ⟨current, -, caught⟩ := caught
    split at caught
    · simp only [bind_ok_iff] at caught
      obtain ⟨next, -, nextTimeMs, -, ticked, tick, caught⟩ := caught
      split at caught
      · exact (onTickPerSlot_keeps tick).trans (ih ticked ‹_› caught)
      · cases caught
    · simp only [pure, Except.pure, Except.ok.injEq] at caught
      subst caught
      exact .refl _

private theorem onTick_keeps {timeMs : UInt64} {after : Store preset}
    (ticked : a.onTick config timeMs = .ok after) : Fixes fork a after := by
  unfold onTick at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨tickSlot, -, caught, caughtUp, ticked⟩ := ticked
  exact (tickToSlot_keeps caughtUp).trans (onTickPerSlot_keeps ticked)

private theorem storeTargetCheckpointState_keeps {checks : SignatureChecks} {target : Checkpoint}
    {after : Store preset}
    (stored : a.storeTargetCheckpointState config checks target = .ok after) :
    Fixes fork a after := by
  unfold storeTargetCheckpointState at stored
  split at stored
  · simp only [pure, Except.pure, Except.ok.injEq] at stored
    subst stored
    exact .refl _
  · simp only [bind_ok_iff] at stored
    obtain ⟨_, _, stored⟩ := stored
    simp only [pure, Except.pure, Except.ok.injEq] at stored
    subst stored
    exact Fixes.of_fields rfl rfl rfl rfl rfl

private theorem onAttestation_keeps {checks : SignatureChecks}
    {attestation : Attestation preset fork} {source : AttestationSource fork}
    {after : Store preset}
    (attested : a.onAttestation config checks attestation source = .ok after) :
    Fixes fork a after := by
  obtain ⟨stored, -, -, -, -, storing, -, -, -, -, -, rfl⟩ := onAttestation_steps attested
  exact (storeTargetCheckpointState_keeps storing).trans (Fixes.of_fields (by rfl) (by rfl)
    (by rfl) (by rfl) (by rfl))

private theorem onAttesterSlashing_keeps {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork} {after : Store preset}
    (slashed : a.onAttesterSlashing config checks slashing = .ok after) : Fixes fork a after := by
  unfold onAttesterSlashing at slashed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at slashed
  obtain ⟨_, _, slashed⟩ := slashed
  subst slashed
  exact Fixes.of_fields rfl rfl rfl rfl rfl

private theorem recordPtcVotes_keeps {positionFork : Fork}
    {data : PayloadAttestationData} {positions : List (Fin (ptcSize preset positionFork).toNat)}
    {after : Store preset}
    (recorded : a.recordPtcVotes data positions = .ok after) : Fixes fork a after := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := recordPtcVotes_ok recorded
  exact ⟨⟨fun _ h => h, fun _ h => h, fun g =>
    ⟨fun _ h => h, fun _ h => isSome_insert_of h, fun _ h => isSome_insert_of h⟩⟩, rfl,
      rfl⟩

private theorem onPayloadAttestationMessage_keeps {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage fork} {isFromBlock : Bool}
    {after : Store preset}
    (accepted : a.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) : Fixes fork a after := by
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
      · exact recordPtcVotes_keeps (by simpa using accepted)
      · simp only [bind_ok_iff] at accepted
        obtain ⟨_, -, accepted⟩ := accepted
        exact recordPtcVotes_keeps accepted
    · simp [throw, throwThe, MonadExceptOf.throw] at accepted

private theorem notifyPtcMessages_keeps {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {state : BeaconState preset fork}
    {attestations : List (PayloadAttestation preset)} {after : Store preset}
    (notified : a.notifyPtcMessages config checks gloas state attestations = .ok after) :
    Fixes fork a after := by
  unfold notifyPtcMessages at notified
  refine foldlM_ok_invariant (Fixes fork a) (fun other attestation next held step => ?_)
    (.refl _) notified
  simp only [bind_ok_iff] at step
  obtain ⟨_, _, step⟩ := step
  exact foldlM_ok_invariant (Fixes fork a) (fun _ _ _ held step =>
    held.trans (onPayloadAttestationMessage_keeps step)) held step

private theorem recordBlockPtcVotes_entries {checks : SignatureChecks}
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
    {state : BeaconState preset fork} {after : Store preset}
    (recorded : a.recordBlockPtcVotes config checks signed blockRoot state = .ok after) :
    Fixes fork a after ∧ (.glamsterdam ≤ fork →
      (after.payloadTimelinessVote[blockRoot]?).isSome ∧
        (after.payloadDataAvailabilityVote[blockRoot]?).isSome) := by
  unfold recordBlockPtcVotes at recorded
  split at recorded
  · dsimp only at recorded
    have kept := notifyPtcMessages_keeps recorded
    refine ⟨Fixes.trans ?_ kept, fun g => ⟨(kept.1.2.2 g).2.1 _ isSome_insert_self,
      (kept.1.2.2 g).2.2 _ isSome_insert_self⟩⟩
    exact ⟨⟨fun _ h => h, fun _ h => h, fun g =>
      ⟨fun _ h => h, fun _ h => isSome_insert_of h, fun _ h => isSome_insert_of h⟩⟩, rfl,
        rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at recorded
    subst recorded
    exact ⟨.refl _, fun g => absurd g ‹_›⟩

private theorem recordBlockTimeliness_entries {root : Root} {after : Store preset}
    (recorded : a.recordBlockTimeliness config fork root = .ok after) :
    Keeps fork a after ∧ (after.blockTimeliness[root]?).isSome ∧
      (.glamsterdam ≤ fork → (after.ptcTimeliness[root]?).isSome) ∧
      (∀ r, r ≠ root → after.blockTimeliness[r]? = a.blockTimeliness[r]?) ∧
      after.payloads = a.payloads := by
  unfold recordBlockTimeliness at recorded
  simp only [bind_ok_iff, pure, Except.pure] at recorded
  obtain ⟨_, _, _, _, _, _, _, _, recorded⟩ := recorded
  split at recorded
  · simp only [bind_ok_iff, Except.ok.injEq] at recorded
    obtain ⟨_, _, rfl⟩ := recorded
    exact ⟨⟨fun _ h => h, fun _ h => isSome_insert_of h, fun g =>
      ⟨fun _ h => isSome_insert_of h, fun _ h => h, fun _ h => h⟩⟩,
      isSome_insert_self,
      fun g => isSome_insert_self, fun r ne => by simp [getElem?_insert_root, Ne.symm ne],
      rfl⟩
  · cases recorded
    exact ⟨⟨fun _ h => h, fun _ h => isSome_insert_of h, fun g =>
      ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩⟩,
      isSome_insert_self,
      fun g => absurd g ‹_›, fun r ne => by simp [getElem?_insert_root, Ne.symm ne],
      rfl⟩

private theorem updateProposerBoostRoot_keeps {head root : Root} {after : Store preset}
    (updated : a.updateProposerBoostRoot config fork head root = .ok after) :
    Fixes fork a after := by
  unfold updateProposerBoostRoot at updated
  split at updated
  rotate_left
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at updated
  simp only [bind_ok_iff, pure_bind] at updated
  obtain ⟨_, _, _, _, _, _, updated⟩ := updated
  split at updated <;> simp only [pure, Except.pure, Except.ok.injEq] at updated <;>
    subst updated <;> exact Fixes.of_fields rfl rfl rfl rfl rfl

private theorem computePulledUpTip_entries {root : Root} {after : Store preset}
    (pulled : a.computePulledUpTip config fork root = .ok after) :
    Fixes fork a after ∧ (after.unrealizedJustifications[root]?).isSome := by
  unfold computePulledUpTip at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨state, -, pulledState, -, block, -, epoch, -, pulled⟩ := pulled
  have ins : ∀ (s : Store preset) (cp : Checkpoint),
      Fixes fork s
        { s with unrealizedJustifications := s.unrealizedJustifications.insert root cp } :=
    fun s cp => ⟨⟨fun _ h => isSome_insert_of h, fun _ h => h, fun _ => ⟨fun _ h => h,
      fun _ h => h, fun _ h => h⟩⟩, rfl, rfl⟩
  split at pulled <;> simp only [pure, Except.pure, Except.ok.injEq] at pulled <;> subst pulled
  · exact ⟨(ins _ _).trans ((updateUnrealizedCheckpoints_keeps _ _).trans
      (updateCheckpoints_keeps _ _)), (updateCheckpoints_keeps (fork := fork) _ _).1.1 _
      ((updateUnrealizedCheckpoints_keeps (fork := fork) _ _).1.1 _ isSome_insert_self)⟩
  · exact ⟨(ins _ _).trans (updateUnrealizedCheckpoints_keeps _ _),
      (updateUnrealizedCheckpoints_keeps (fork := fork) _ _).1.1 _ isSome_insert_self⟩

/-- Adding a block keeps the keys of the five maps and gives the new block each of its entries. -/
private theorem addBlock_entries {checks : SignatureChecks} {sources : BlockSources preset fork}
    -- The signed block, its root and the resulting store.
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root} {after : Store preset}
    -- Adding the signed block at `blockRoot` gives `after`.
    (added : a.addBlock config checks sources signed blockRoot = .ok after) :
    -- The resulting store keeps every key of the five maps.
    Keeps fork a after ∧
      -- It holds an unrealized justification for the new block.
      (after.unrealizedJustifications[blockRoot]?).isSome ∧
      -- It holds a block timeliness for the new block.
      (after.blockTimeliness[blockRoot]?).isSome ∧
      -- From Gloas, it holds a timeliness for the payload committee for the new block.
      (.glamsterdam ≤ fork → (after.ptcTimeliness[blockRoot]?).isSome ∧
        -- It holds payload timeliness votes for the new block.
        (after.payloadTimelinessVote[blockRoot]?).isSome ∧
        -- It holds data availability votes for the new block.
        (after.payloadDataAvailabilityVote[blockRoot]?).isSome) ∧
      -- The block timeliness at every other root is unchanged.
      (∀ r, r ≠ blockRoot → after.blockTimeliness[r]? = a.blockTimeliness[r]?) ∧
      after.payloads = a.payloads := by
  unfold addBlock at added
  simp only [bind_ok_iff] at added
  obtain ⟨state, valid, -, -, head, -, voted, vote, recorded, record, boosted,
      boost, added⟩ := added
  obtain ⟨k1, v1⟩ := recordBlockPtcVotes_entries vote
  obtain ⟨k2, t2, p2, o2, s2⟩ := recordBlockTimeliness_entries record
  have k3 := updateProposerBoostRoot_keeps boost
  obtain ⟨k5, u5⟩ := computePulledUpTip_entries added
  have tail := k3.trans ((updateCheckpoints_keeps _ _).trans k5)
  refine ⟨(Fixes.of_fields (by rfl) (by rfl) (by rfl) (by rfl)
      (by rfl)).1.trans (k1.1.trans (k2.trans tail.1)), u5, tail.1.2.1 _ t2,
      fun g => ?_, fun r ne => ?_, ?_⟩
  · exact ⟨(tail.1.2.2 g).1 _ (p2 g), ((k2.trans tail.1).2.2 g).2.1 _ (v1 g).1,
      ((k2.trans tail.1).2.2 g).2.2 _ (v1 g).2⟩
  · rw [tail.2.1, o2 r ne, k1.2.1]
  · exact (tail.2.2.trans s2).trans k1.2.2

/-- The block handler keeps the store, or gives the new block each of its entries. -/
private theorem onBlock_entries {checks : SignatureChecks} {sources : BlockSources preset fork}
    -- The signed block and the resulting store.
    {signed : SignedBeaconBlock preset fork} {after : Store preset}
    -- The block handler on the signed block gives `after`.
    (added : a.onBlock config checks sources signed = .ok after) :
    -- The handler leaves the store as it was.
    after = a ∨
      -- Or, for some root `blockRoot`, the resulting store keeps every key of the five maps.
      ∃ blockRoot, Keeps fork a after ∧
      -- Its blocks are the old ones with the block of `signed` inserted at `blockRoot`.
      after.blocks = a.blocks.insert blockRoot ⟨fork, signed.message⟩ ∧
      -- It holds an unrealized justification for the new block.
      (after.unrealizedJustifications[blockRoot]?).isSome ∧
      -- It holds a block timeliness for the new block.
      (after.blockTimeliness[blockRoot]?).isSome ∧
      -- From Gloas, it holds a timeliness for the payload committee for the new block.
      (.glamsterdam ≤ fork → (after.ptcTimeliness[blockRoot]?).isSome ∧
        -- It holds payload timeliness votes for the new block.
        (after.payloadTimelinessVote[blockRoot]?).isSome ∧
        -- It holds data availability votes for the new block.
        (after.payloadDataAvailabilityVote[blockRoot]?).isSome) ∧
      -- The block timeliness at every other root is unchanged.
      (∀ r, r ≠ blockRoot → after.blockTimeliness[r]? = a.blockTimeliness[r]?) ∧
      -- The old store held no block at `blockRoot`.
      ¬ a.blocks.contains blockRoot ∧
      -- From Gloas, the verified payloads are unchanged.
       after.payloads = a.payloads := by
  rcases onBlock_cases added with rfl | ⟨blockRoot, -, known, added, ⟨run⟩⟩
  · exact .inl rfl
  obtain ⟨k, u, t, p, o, same⟩ := addBlock_entries added
  exact .inr ⟨blockRoot, k, run.blocks, u, t, p, o, known, same⟩

/-- An accepted envelope keeps the keys of the five maps. -/
private theorem onExecutionPayloadEnvelope_keeps {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset}
    (accepted : a.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    Keeps fork a after := by
  obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
  exact .refl a

private theorem getForkchoiceStore_unrealized {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset}
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store) {anchorRoot : Root}
    (hashed : SszType.hashTreeRoot anchorBlock = .ok anchorRoot) :
    (store.unrealizedJustifications[anchorRoot]?).isSome := by
  obtain ⟨_, blockRoot, justifications⟩ := getForkchoiceStore_unrealizedJustifications made
  rw [blockRoot] at hashed
  cases hashed
  rw [justifications]
  exact isSome_insert_self

/-- The entries of a known block, as the statement of the theorem gives them. -/
private abbrev Entries (anchorBlock : BeaconBlock preset fork) (store : Store preset)
    (root : Root) : Prop :=
  (store.unrealizedJustifications[root]?).isSome ∧
    ((store.blockTimeliness[root]?).isSome ∨
      (fork < .glamsterdam ∧ SszType.hashTreeRoot anchorBlock = .ok root)) ∧
    (.glamsterdam ≤ fork → (store.ptcTimeliness[root]?).isSome ∧
      (store.payloadTimelinessVote[root]?).isSome ∧
      (store.payloadDataAvailabilityVote[root]?).isSome)

private theorem Entries.mono {anchorBlock : BeaconBlock preset fork} {b : Store preset}
    {root : Root} (kept : Keeps fork a b) (entries : Entries anchorBlock a root) :
    Entries anchorBlock b root :=
  ⟨kept.1 _ entries.1, entries.2.1.imp (kept.2.1 _) id, fun g =>
    ⟨(kept.2.2 g).1 _ (entries.2.2 g).1, (kept.2.2 g).2.1 _ (entries.2.2 g).2.1,
      (kept.2.2 g).2.2 _ (entries.2.2 g).2.2⟩⟩

private theorem ReachableAt.entries_aux {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset}
    (reachable : ReachableAt config anchorState anchorBlock store) {root : Root}
    (known : store.blocks.contains root = true) : Entries anchorBlock store root := by
  -- So in a reachable store each known block has them, but the anchor's timeliness before Gloas.
  induction reachable generalizing root with
  | anchor made =>
    -- The anchor store gives the anchor an unrealized justification.
    --
    -- From Gloas it also gives the anchor its timeliness and its timeliness for the committee.
    --
    -- It also gives the anchor an empty entry in each of the two votes of that committee.
    obtain ⟨anchorRoot, hashed, blocks, -⟩ := getForkchoiceStore_maps made
    obtain ⟨anchorRoot', hashed', -, timeliness, fields⟩ := getForkchoiceStore_fields made
    rw [hashed] at hashed'
    cases hashed'
    have rootEq : anchorRoot = root := by
      rw [blocks] at known
      rcases contains_insert_root.mp known with h | h
      · exact h
      · simp at h
    subst rootEq
    refine ⟨getForkchoiceStore_unrealized made hashed, ?_, fun g => ?_⟩
    · by_cases g : Fork.glamsterdam ≤ fork
      · left
        rw [timeliness]
        simp only [g, ↓reduceIte]
        exact isSome_insert_self
      · exact .inr ⟨(Nat.lt_of_not_ge g : fork.ctorIdx < Fork.glamsterdam.ctorIdx), hashed⟩
    · obtain ⟨ptc, -, timely, available⟩ := fields
      rw [ptc, timely, available]
      simp only [g, ↓reduceIte]
      exact ⟨isSome_insert_self, isSome_insert_self, isSome_insert_self⟩
  | tick _ ticked ih =>
    obtain ⟨-, -, blocks, -⟩ := onTick_frame ticked
    exact Entries.mono (onTick_keeps ticked).1 (ih (by rwa [blocks] at known))
  | @block prior _ checks sources signed previous added ih =>
    rcases onBlock_entries added with
      same | ⟨blockRoot, kept, blocks, unrealized, timely, ptc, -, -, -⟩
    · subst same
      exact ih known
    · rw [blocks] at known
      rcases contains_insert_root.mp known with rfl | old
      · exact ⟨unrealized, .inl timely, ptc⟩
      · exact Entries.mono kept (ih old)
  | attestation _ attested ih =>
    obtain ⟨-, blocks, -⟩ := onAttestation_frame attested
    exact Entries.mono (onAttestation_keeps attested).1 (ih (by rwa [blocks] at known))
  | attesterSlashing _ slashed ih =>
    obtain ⟨-, blocks, -⟩ := onAttesterSlashing_frame slashed
    exact Entries.mono (onAttesterSlashing_keeps slashed).1 (ih (by rwa [blocks] at known))
  | payloadAttestation _ voted ih =>
    obtain ⟨-, blocks, -⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    exact Entries.mono (onPayloadAttestationMessage_keeps voted).1 (ih (by rwa [blocks] at known))
  | envelope _ accepted ih =>
    obtain ⟨-, blocks, -⟩ := onExecutionPayloadEnvelope_frame accepted
    exact Entries.mono (onExecutionPayloadEnvelope_keeps accepted) (ih (by rwa [blocks] at known))

private theorem ReachableAt.anchor_untimely {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset}
    (reachable : ReachableAt config anchorState anchorBlock store) {root : Root}
    (before : fork < .glamsterdam) (hashed : SszType.hashTreeRoot anchorBlock = .ok root) :
    store.blocks.contains root = true ∧ store.blockTimeliness[root]? = none := by
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRoot, hashedMaps, blocks, -⟩ := getForkchoiceStore_maps made
    obtain ⟨anchorRoot', hashedFields, -, timeliness, -⟩ := getForkchoiceStore_fields made
    rw [hashed] at hashedMaps hashedFields
    cases hashedMaps
    cases hashedFields
    have notGloas : ¬ Fork.glamsterdam ≤ fork := fun h => by
      have lt : fork.ctorIdx < Fork.glamsterdam.ctorIdx := before
      have le : Fork.glamsterdam.ctorIdx ≤ fork.ctorIdx := h
      omega
    refine ⟨?_, ?_⟩
    · rw [blocks]
      exact contains_insert_root.mpr (.inl rfl)
    · rw [timeliness]
      simp only [notGloas, ↓reduceIte]
      simp
  | tick _ ticked ih =>
    obtain ⟨-, -, blocks, -⟩ := onTick_frame ticked
    exact ⟨by rw [blocks]; exact ih.1, by rw [(onTick_keeps (fork := fork) ticked).2.1]; exact ih.2⟩
  | @block prior _ checks sources signed previous added ih =>
    rcases onBlock_entries added with same | ⟨blockRoot, -, blocks, -, -, -, others, fresh, -⟩
    · subst same
      exact ih
    · refine ⟨?_, ?_⟩
      · rw [blocks]
        exact contains_insert_root.mpr (.inr ih.1)
      · rw [others root (fun h => fresh (h ▸ ih.1))]
        exact ih.2
  | attestation _ attested ih =>
    obtain ⟨-, blocks, -⟩ := onAttestation_frame attested
    exact ⟨by rw [blocks]; exact ih.1, by rw [(onAttestation_keeps attested).2.1]; exact ih.2⟩
  | attesterSlashing _ slashed ih =>
    obtain ⟨-, blocks, -⟩ := onAttesterSlashing_frame slashed
    exact ⟨by rw [blocks]; exact ih.1, by rw [(onAttesterSlashing_keeps slashed).2.1]; exact ih.2⟩
  | payloadAttestation _ voted ih =>
    obtain ⟨-, blocks, -⟩ := (onPayloadAttestationMessage_onlyPtcVotes voted).frame
    exact ⟨by rw [blocks]; exact ih.1,
      by rw [(onPayloadAttestationMessage_keeps voted).2.1]; exact ih.2⟩
  | envelope _ accepted ih =>
    obtain ⟨-, blocks, -⟩ := onExecutionPayloadEnvelope_frame accepted
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ⟨by rw [blocks]; exact ih.1, ih.2⟩

/-- A tick keeps the verified payloads. -/
theorem onTick_payloads {timeMs : UInt64} {after : Store preset}
    (ticked : store.onTick config timeMs = .ok after) :
    after.payloads = store.payloads :=
  -- The kept keys read a fork, these two fields do not.
  (onTick_keeps (fork := .phase0) ticked).2.2

/-- A block keeps the verified payloads. -/
theorem onBlock_payloads {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {after : Store preset}
    (added : store.onBlock config checks sources signed = .ok after) :
    after.payloads = store.payloads := by
  rcases onBlock_entries added with same | ⟨-, -, -, -, -, -, -, -, kept⟩
  · rw [same]
  · exact kept

/-- From PQ a block keeps the verdicts of the payload committee on each block that the store holds.

Each verdict reads the votes of its own block, which the new block leaves as they were. -/
theorem onBlock_payloadVerdicts_of_pq {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    {after : Store preset} {root : Root} (pq : .pq ≤ fork)
    (accepted : store.onBlock config checks sources signed = .ok after)
    (known : store.blocks.contains root) (gloas : .glamsterdam ≤ fork) (value : Bool) :
    after.payloadTimeliness root value = store.payloadTimeliness root value ∧
      after.payloadDataAvailability root value =
        store.payloadDataAvailability root value := by
  obtain ⟨timeliness, availability⟩ := onBlock_votes_of_pq pq accepted known gloas
  have verified : after.isPayloadVerified root = store.isPayloadVerified root := by
    simp only [isPayloadVerified, onBlock_payloads accepted]
  simp only [payloadTimeliness, payloadDataAvailability, ptcVotes, timeliness, availability,
    verified, and_self]

/-- An attestation keeps the verified payloads. -/
theorem onAttestation_payloads {checks : SignatureChecks} {attestation : Attestation preset fork}
    {source : AttestationSource fork} {after : Store preset}
    (attested : store.onAttestation config checks attestation source = .ok after) :
    after.payloads = store.payloads :=
  (onAttestation_keeps attested).2.2

/-- An attester slashing keeps the verified payloads. -/
theorem onAttesterSlashing_payloads {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork} {after : Store preset}
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    after.payloads = store.payloads :=
  (onAttesterSlashing_keeps slashed).2.2

/-- Recording the timeliness of a held block reads the clock of the store.

The block is timely when the clock is in its slot, before the attestations are due. -/
theorem recordBlockTimeliness_blockTimeliness {root : Root} {after : Store preset}
    (recorded : store.recordBlockTimeliness config fork root = .ok after) :
    ∃ block current time due, store.blocks[root]? = some block ∧
      store.getCurrentSlot config = .ok current ∧ store.getTimeIntoSlotMs config = .ok time ∧
      getAttestationDueMs config fork = .ok due ∧
      after.blockTimeliness[root]? = some (decide (current = block.slot ∧ time < due)) := by
  obtain ⟨block, current, time, due, found, currentOk, timeOk, dueOk, _, -, -, rfl⟩ :=
    recordBlockTimeliness_eq_ok_iff.mp recorded
  exact ⟨block, current, time, due, found, currentOk, timeOk, dueOk, by simp⟩

/-- A new block gets its timeliness from the clock of the store.

It is timely when the clock is in the slot of the block, before the attestations are due. -/
theorem addBlock_blockTimeliness {checks : SignatureChecks} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} {blockRoot : Root} {after : Store preset}
    (added : store.addBlock config checks sources signed blockRoot = .ok after) :
    ∃ current time due, store.getCurrentSlot config = .ok current ∧
      store.getTimeIntoSlotMs config = .ok time ∧ getAttestationDueMs config fork = .ok due ∧
      after.blockTimeliness[blockRoot]? =
        some (decide (current = signed.message.slot ∧ time < due)) := by
  obtain ⟨⟨_, -, -, -, _, -, _, -, _, _, rfl, _, record, _, boost, added⟩⟩ := addBlock_run added
  -- The steps after the record keep the timeliness.
  have tail := (updateProposerBoostRoot_keeps boost).trans
    ((updateCheckpoints_keeps _ _).trans (computePulledUpTip_entries added).1)
  rw [tail.2.1]
  -- The record reads the clock of the store, and the block that the store has just taken.
  obtain ⟨block, current, time, due, found, currentOk, timeOk, dueOk, timely⟩ :=
    recordBlockTimeliness_blockTimeliness record
  simp only [getElem?_insert_root, ↓reduceIte, Option.some.injEq] at found
  subst found
  exact ⟨current, time, due, currentOk, timeOk, dueOk, timely⟩

/-- A block keeps the timeliness of each block that the store holds. -/
theorem onBlock_blockTimeliness_of_contains {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    {after : Store preset} (added : store.onBlock config checks sources signed = .ok after)
    {root : Root} (held : store.blocks.contains root) :
    after.blockTimeliness[root]? = store.blockTimeliness[root]? := by
  rcases onBlock_entries added with same | ⟨blockRoot, -, -, -, -, -, other, fresh, -⟩
  · rw [same]
  · exact other root fun same => fresh (same ▸ held)

/-- A tick keeps the timeliness of every block. -/
theorem onTick_blockTimeliness {timeMs : UInt64} {after : Store preset}
    (ticked : store.onTick config timeMs = .ok after) :
    after.blockTimeliness = store.blockTimeliness :=
  -- The kept keys read a fork, these two fields do not.
  (onTick_keeps (fork := .phase0) ticked).2.1

/-- An attestation keeps the timeliness of every block. -/
theorem onAttestation_blockTimeliness {checks : SignatureChecks}
    {attestation : Attestation preset fork} {source : AttestationSource fork}
    {after : Store preset}
    (attested : store.onAttestation config checks attestation source = .ok after) :
    after.blockTimeliness = store.blockTimeliness :=
  (onAttestation_keeps attested).2.1

/-- An attester slashing keeps the timeliness of every block. -/
theorem onAttesterSlashing_blockTimeliness {checks : SignatureChecks}
    {slashing : AttesterSlashing preset fork} {after : Store preset}
    (slashed : store.onAttesterSlashing config checks slashing = .ok after) :
    after.blockTimeliness = store.blockTimeliness :=
  (onAttesterSlashing_keeps slashed).2.1

/-- From Gloas, a vote of the payload committee keeps the timeliness of every block. -/
theorem onPayloadAttestationMessage_blockTimeliness {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage fork} {isFromBlock : Bool}
    {after : Store preset}
    (accepted : store.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) :
    after.blockTimeliness = store.blockTimeliness :=
  (onPayloadAttestationMessage_keeps accepted).2.1

/-- From Gloas, an envelope keeps the timeliness of every block. -/
theorem onExecutionPayloadEnvelope_blockTimeliness {checks : SignatureChecks}
    {sources : BlockSources preset fork} {gloas : .glamsterdam ≤ fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {after : Store preset}
    (accepted : store.onExecutionPayloadEnvelope config checks sources gloas signed = .ok after) :
    after.blockTimeliness = store.blockTimeliness := by
  obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
  rfl

end Store

namespace Store

/-- From Gloas, each held block is the anchor block, or has a held parent.

When the block builds on that parent's full node, the parent's payload is verified. -/
private abbrev ParentsVerifiedOrAnchor (anchorBlock : BeaconBlock preset fork)
    (store : Store preset) : Prop :=
  ∀ (root : Root) (block : ForkedBeaconBlock preset), store.blocks[root]? = some block →
    block = ⟨fork, anchorBlock⟩ ∨ ∃ parent, store.blocks[block.parentRoot]? = some parent ∧
      (parentPayloadStatus fork block parent = .full →
        store.isPayloadVerified block.parentRoot = true)

/-- A step that keeps the blocks and every verified payload keeps the invariant. -/
private theorem ParentsVerifiedOrAnchor.of_kept
    {store after : Store preset} (holds : ParentsVerifiedOrAnchor anchorBlock store)
    (blocks : after.blocks = store.blocks)
    (kept : ∀ root, store.isPayloadVerified root = true →
      after.isPayloadVerified root = true) :
    ParentsVerifiedOrAnchor anchorBlock after := by
  intro root block found
  rw [blocks] at found
  rcases holds root block found with same | ⟨parent, parentFound, verified⟩
  · exact .inl same
  · exact .inr ⟨parent, blocks ▸ parentFound, fun full => kept _ (verified full)⟩

/-- A block at a new root whose parent payload passed its check keeps the invariant. -/
private theorem ParentsVerifiedOrAnchor.insert
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The old and new stores, the new root and its block.
    {store after : Store preset} {root : Root} {block : BeaconBlock preset fork}
    -- In the old store, each block is the anchor or has a held parent, verified when full.
    (holds : ParentsVerifiedOrAnchor anchorBlock store)
    -- The old store holds no block at `root`.
    (fresh : store.blocks[root]? = none)
    -- The new blocks are the old ones with `block` inserted at `root`.
    (blocks : after.blocks = store.blocks.insert root ⟨fork, block⟩)
    -- The new store has the verified payloads of the old one.
    (payloads : after.payloads = store.payloads)
    -- In the old store, the check of the parent payload of `block` passes.
    (checked : store.validateParentPayload block = .ok ()) :
    -- The new store has the same property on its blocks.
    ParentsVerifiedOrAnchor anchorBlock after := by
  have sameVerified : ∀ r, after.isPayloadVerified r = store.isPayloadVerified r :=
    fun r => by simp only [isPayloadVerified, payloads]
  -- A held parent is not at the new root, so the insertion keeps it.
  have keepsParent : ∀ {r : Root} {p : ForkedBeaconBlock preset}, store.blocks[r]? = some p →
      after.blocks[r]? = some p := by
    intro r p found
    have differ : root ≠ r := fun same => by rw [same, found] at fresh; cases fresh
    rw [blocks, getElem?_insert_root, ite_eq_right_iff.mpr (fun eq => absurd eq differ), found]
  intro r b found
  rw [blocks, getElem?_insert_root] at found
  split at found
  · cases found
    obtain ⟨parent, parentFound, verified⟩ := (validateParentPayload_ok_iff gloas).mp checked
    exact .inr ⟨parent, keepsParent parentFound, fun full => by
      rw [sameVerified]
      exact verified full⟩
  · rcases holds r b found with same | ⟨parent, parentFound, verified⟩
    · exact .inl same
    · exact .inr ⟨parent, keepsParent parentFound, fun full => by
        rw [sameVerified]
        exact verified full⟩

end Store

/-- From Gloas, each held block is the anchor block, or has a held parent.

If the block builds on the payload of that parent, the store has verified that payload. -/
theorem Store.ReachableAt.anchor_or_parentVerified
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) :
    -- Take any held block.
    ∀ (root : Root) (block : ForkedBeaconBlock preset), store.blocks[root]? = some block →
      -- It is the anchor block, or the store holds its parent.
      block = ⟨fork, anchorBlock⟩ ∨ ∃ parent, store.blocks[block.parentRoot]? = some parent ∧
        -- When the block builds on the payload of that parent, the store has verified it.
        (Store.parentPayloadStatus fork block parent = .full →
          store.isPayloadVerified block.parentRoot = true) := by
  change Store.ParentsVerifiedOrAnchor anchorBlock store
  induction reachable with
  | anchor made =>
    obtain ⟨anchorRoot, -, blocks, -⟩ := getForkchoiceStore_maps made
    intro root block found
    rw [blocks, getElem?_insert_root] at found
    split at found
    · exact .inl (Option.some.inj found).symm
    · simp at found
  | tick _ ticked ih =>
    exact ih.of_kept (onTick_frame ticked).2.2.1
      fun r v => by simpa [isPayloadVerified, onTick_payloads ticked] using v
  | block _ added ih =>
    rcases onBlock_same_or_insert added with same | ⟨blockRoot, root, fresh, blocks, -⟩
    · exact same ▸ ih
    · exact ih.insert (gloas := gloas) fresh blocks (onBlock_payloads added)
        (onBlock_validateParentPayload root
          (by simp [Std.TreeMap.contains_eq_isSome_getElem?, fresh]) added)
  | attestation _ attested ih =>
    exact ih.of_kept (onAttestation_frame attested).2.1
      fun r v => by simpa [isPayloadVerified, onAttestation_payloads attested] using v
  | attesterSlashing _ slashed ih =>
    exact ih.of_kept (onAttesterSlashing_frame slashed).2.1
      fun r v => by simpa [isPayloadVerified, onAttesterSlashing_payloads slashed] using v
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih
  | envelope _ accepted ih =>
    have kept r v := (onExecutionPayloadEnvelope_isPayloadVerified_iff accepted r).mpr (.inl v)
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes accepted
    exact ih.of_kept rfl kept

/-- From Gloas, a reachable store keeps verified the payload of each full parent of a held block.

The store must hold no block at the anchor's parent root. -/
theorem Store.ReachableAt.fullParentsVerified
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    (absent : store.blocks[anchorBlock.parentRoot]? = none)
    (gloas : .glamsterdam ≤ fork) : store.FullParentsVerified fork := by
  have holds := reachable.anchor_or_parentVerified gloas
  intro root block parent found parentFound full
  rcases holds root block found with same | ⟨parent', parentFound', verified⟩
  · subst same
    have clash := parentFound.symm.trans absent
    cases clash
  · rw [parentFound, Option.some.injEq] at parentFound'
    subst parentFound'
    exact verified full

/-- Each verified payload of a reachable store is a payload of the anchor's fork. -/
theorem Store.ReachableAt.payload_of_fork
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    {root : Root} {envelope : ForkedExecutionPayloadEnvelope preset}
    (found : store.payloads[root]? = some envelope) :
    ∃ value : ExecutionPayloadEnvelope preset fork, envelope = ⟨fork, value⟩ := by
  induction reachable generalizing root envelope with
  | anchor made =>
    obtain ⟨_, -, -, -, fields⟩ := getForkchoiceStore_fields made
    simp [fields.2.1] at found
  | tick _ ticked ih => exact ih (onTick_payloads ticked ▸ found)
  | block _ added ih => exact ih (onBlock_payloads added ▸ found)
  | attestation _ attested ih => exact ih (onAttestation_payloads attested ▸ found)
  | attesterSlashing _ slashed ih => exact ih (onAttesterSlashing_payloads slashed ▸ found)
  | payloadAttestation _ voted ih =>
    obtain ⟨_, _, rfl⟩ := onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih found
  | envelope _ accepted ih =>
    -- The handler adds the envelope at the anchor's fork.
    obtain ⟨_, -, -, -, rfl⟩ := onExecutionPayloadEnvelope_ok accepted
    simp only [Std.TreeMap.getElem?_insert] at found
    split at found
    · exact ⟨_, (Option.some.inj found).symm⟩
    · exact ih found

/-- In a reachable store, each known block has an unrealized justification. -/
theorem Store.ReachableAt.unrealizedJustification_isSome
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {root : Root}
    (known : store.blocks.contains root) :
    (store.unrealizedJustifications[root]?).isSome :=
  (reachable.entries_aux known).1

/-- In a reachable store, each known block has a timeliness, except the anchor before Gloas. -/
theorem Store.ReachableAt.blockTimeliness_isSome
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {root : Root}
    (known : store.blocks.contains root)
    (notAnchor : .glamsterdam ≤ fork ∨ SszType.hashTreeRoot anchorBlock ≠ .ok root) :
    (store.blockTimeliness[root]?).isSome := by
  rcases (reachable.entries_aux known).2.1 with found | ⟨before, hashed⟩
  · exact found
  · rcases notAnchor with gloas | differ
    · have lt : fork.ctorIdx < Fork.glamsterdam.ctorIdx := before
      have le : Fork.glamsterdam.ctorIdx ≤ fork.ctorIdx := gloas
      omega
    · exact absurd hashed differ

/-- Before Gloas, the anchor of a reachable store has no timeliness.

No handler records the timeliness of a block that the store already knows. -/
theorem Store.ReachableAt.blockTimeliness_anchor
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {root : Root}
    (before : fork < .glamsterdam) (hashed : SszType.hashTreeRoot anchorBlock = .ok root) :
    store.blockTimeliness[root]? = none :=
  (reachable.anchor_untimely before hashed).2

/-- From Gloas, in a reachable store, each known block has a timeliness for the payload committee.
-/
theorem Store.ReachableAt.ptcTimeliness_isSome
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {root : Root}
    (known : store.blocks.contains root) (gloas : .glamsterdam ≤ fork) :
    (store.ptcTimeliness[root]?).isSome :=
  ((reachable.entries_aux known).2.2 gloas).1

/-- From Gloas, each vote of the store has one entry per position of the committee. -/
def Store.VotesSized (store : Store preset) (fork : Fork) : Prop :=
  .glamsterdam ≤ fork → ∀ (root : Root) (votes : Array (Option Bool)),
    (store.payloadTimelinessVote[root]? = some votes ∨
      store.payloadDataAvailabilityVote[root]? = some votes) →
      votes.size = (ptcSize preset fork).toNat

namespace Store

private theorem VotesSized.of_sameVotes {a b : Store preset} (same : SameVotes fork a b)
    (sized : a.VotesSized fork) : b.VotesSized fork := by
  intro g root votes found
  rw [(same g).1, (same g).2] at found
  exact sized g root votes found

/-- Inserting a sized vote of each kind at a root keeps the votes sized. -/
private theorem VotesSized.insert {a : Store preset}
    {root : Root} {timeliness availability : Array (Option Bool)} (sized : a.VotesSized fork)
    (timelySize : timeliness.size = (ptcSize preset fork).toNat)
    (availableSize : availability.size = (ptcSize preset fork).toNat) :
    Store.VotesSized ({ a with
      payloadTimelinessVote := a.payloadTimelinessVote.insert root timeliness
      payloadDataAvailabilityVote := a.payloadDataAvailabilityVote.insert root availability } :
        Store preset) fork := by
  intro g r votes found
  simp only [getElem?_insert_root] at found
  rcases found with found | found <;> split at found
  · cases found
    exact timelySize
  · exact sized g r votes (.inl found)
  · cases found
    exact availableSize
  · exact sized g r votes (.inr found)

private theorem onTickPerSlot_sameVotes {a after : Store preset} {timeMs : UInt64}
    (ticked : a.onTickPerSlot config timeMs = .ok after) : SameVotes fork a after := by
  unfold onTickPerSlot at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨previous, -, current, -, ticked⟩ := ticked
  split at ticked <;>
    · obtain ⟨_, _, ticked⟩ := ticked
      split at ticked <;>
        · simp only [pure, Except.pure, Except.ok.injEq] at ticked
          subst ticked
          simp [SameVotes, updateCheckpoints_eq]

private theorem onTick_votesSized {a after : Store preset} {timeMs : UInt64}
    (ticked : a.onTick config timeMs = .ok after) (sized : a.VotesSized fork) :
    after.VotesSized fork := by
  obtain ⟨_, caught, -, caughtUp, ticked⟩ := onTick_ok ticked
  exact (tickToSlot_preserves (P := (·.VotesSized fork))
    (fun held tick => held.of_sameVotes (onTickPerSlot_sameVotes tick)) sized caughtUp).of_sameVotes
    (onTickPerSlot_sameVotes ticked)

private theorem onAttestation_sameVotes {a after : Store preset} {checks : SignatureChecks}
    {attestation : Attestation preset fork} {source : AttestationSource fork}
    (attested : a.onAttestation config checks attestation source = .ok after) :
    SameVotes fork a after := by
  obtain ⟨stored, -, -, -, -, storing, -, -, -, -, -, rfl⟩ := onAttestation_steps attested
  unfold storeTargetCheckpointState at storing
  split at storing
  · simp only [pure, Except.pure, Except.ok.injEq] at storing
    subst storing
    exact fun _ => ⟨rfl, rfl⟩
  · simp only [bind_ok_iff] at storing
    obtain ⟨_, _, storing⟩ := storing
    simp only [pure, Except.pure, Except.ok.injEq] at storing
    subst storing
    exact fun _ => ⟨rfl, rfl⟩

private theorem onAttesterSlashing_sameVotes {a after : Store preset}
    {checks : SignatureChecks} {slashing : AttesterSlashing preset fork}
    (slashed : a.onAttesterSlashing config checks slashing = .ok after) :
    SameVotes fork a after := by
  unfold onAttesterSlashing at slashed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at slashed
  obtain ⟨_, _, slashed⟩ := slashed
  subst slashed
  exact fun _ => ⟨rfl, rfl⟩

private theorem recordPtcVotes_votesSized {a after : Store preset} {positionFork : Fork}
    {data : PayloadAttestationData}
    {positions : List (Fin (ptcSize preset positionFork).toNat)}
    (recorded : a.recordPtcVotes data positions = .ok after) (sized : a.VotesSized fork) :
    after.VotesSized fork := by
  obtain ⟨timeliness, availability, _, _, timelyFound, availableFound, timelySet, availableSet,
    rfl⟩ := recordPtcVotes_ok recorded
  intro g
  refine sized.insert ?_ ?_ g
  · rw [(setPtcVotes_ok timelySet).1]
    exact sized g _ _ (.inl timelyFound)
  · rw [(setPtcVotes_ok availableSet).1]
    exact sized g _ _ (.inr availableFound)

private theorem onPayloadAttestationMessage_votesSized {a after : Store preset}
    {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork}
    {message : PayloadAttestationMessage fork} {isFromBlock : Bool}
    (accepted : a.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) (sized : a.VotesSized fork) : after.VotesSized fork := by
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
      · exact recordPtcVotes_votesSized (by simpa using accepted) sized
      · simp only [bind_ok_iff] at accepted
        obtain ⟨_, -, accepted⟩ := accepted
        exact recordPtcVotes_votesSized accepted sized
    · simp [throw, throwThe, MonadExceptOf.throw] at accepted

private theorem notifyPtcMessages_votesSized {a after : Store preset}
    {checks : SignatureChecks} {gloas : .glamsterdam ≤ fork} {state : BeaconState preset fork}
    {attestations : List (PayloadAttestation preset)}
    (notified : a.notifyPtcMessages config checks gloas state attestations = .ok after)
    (sized : a.VotesSized fork) : after.VotesSized fork := by
  unfold notifyPtcMessages at notified
  refine foldlM_ok_invariant (·.VotesSized fork) (fun other attestation next held step => ?_)
    sized notified
  simp only [bind_ok_iff] at step
  obtain ⟨_, _, step⟩ := step
  exact foldlM_ok_invariant (·.VotesSized fork) (fun _ _ _ held step =>
    onPayloadAttestationMessage_votesSized step held) held step

private theorem recordBlockPtcVotes_votesSized {a after : Store preset}
    {checks : SignatureChecks} {signed : SignedBeaconBlock preset fork} {blockRoot : Root}
    {state : BeaconState preset fork}
    (recorded : a.recordBlockPtcVotes config checks signed blockRoot state = .ok after)
    (sized : a.VotesSized fork) : after.VotesSized fork := by
  unfold recordBlockPtcVotes at recorded
  split at recorded
  · dsimp only at recorded
    exact notifyPtcMessages_votesSized recorded (sized.insert Array.size_replicate
      Array.size_replicate)
  · simp only [pure, Except.pure, Except.ok.injEq] at recorded
    subst recorded
    exact sized

private theorem onBlock_votesSized {a after : Store preset} {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    (added : a.onBlock config checks sources signed = .ok after) (sized : a.VotesSized fork) :
    after.VotesSized fork := by
  cases root : SszType.hashTreeRoot signed.message with
  | error e => simp [onBlock, root, bind, Except.bind, Except.mapError] at added
  | ok blockRoot =>
    by_cases known : a.blocks.contains blockRoot
    · rw [onBlock_known root known] at added
      cases added
      exact sized
    · simp only [onBlock, root, known, bind, Except.bind, Except.mapError, ↓reduceIte,
        Bool.false_eq_true] at added
      unfold addBlock at added
      simp only [bind_ok_iff] at added
      obtain ⟨state, valid, -, -, head, -, voted, vote, recorded, record, boosted, boost, added⟩ :=
        added
      have voted := recordBlockPtcVotes_votesSized vote
        (sized.of_sameVotes (fun _ => ⟨rfl, rfl⟩))
      exact (((voted.of_sameVotes (recordBlockTimeliness_sameVotes record)).of_sameVotes
        (updateProposerBoostRoot_sameVotes boost)).of_sameVotes
        (updateCheckpoints_sameVotes _ _)).of_sameVotes (computePulledUpTip_sameVotes added)

end Store

/-- In a reachable store, each vote has one entry per position of the committee of the store. -/
theorem Store.ReachableAt.votesSized
    (reachable : Store.ReachableAt config anchorState anchorBlock store) :
    store.VotesSized fork := by
  induction reachable with
  | anchor made =>
    obtain ⟨_, -, -, -, fields⟩ := getForkchoiceStore_fields made
    intro g root votes found
    obtain ⟨-, -, timely, available⟩ := fields
    rw [timely, available] at found
    simp only [g, ↓reduceIte, getElem?_insert_root, Std.TreeMap.getElem?_emptyc] at found
    rcases found with found | found <;> split at found <;> cases found <;>
      exact Array.size_replicate
  | tick _ ticked ih => exact Store.onTick_votesSized ticked ih
  | block _ added ih => exact Store.onBlock_votesSized added ih
  | attestation _ attested ih => exact ih.of_sameVotes (Store.onAttestation_sameVotes attested)
  | attesterSlashing _ slashed ih =>
    exact ih.of_sameVotes (Store.onAttesterSlashing_sameVotes slashed)
  | payloadAttestation _ voted ih => exact Store.onPayloadAttestationMessage_votesSized voted ih
  | envelope _ accepted ih =>
    obtain ⟨_, rfl⟩ := Store.onExecutionPayloadEnvelope_changes accepted
    exact ih

/-- In a store whose votes are sized, recording a vote fails only without votes for its block.

So no position of the committee is past the votes of the block. -/
theorem Store.recordPtcVotes_error_of_votesSized {store : Store preset}
    (gloas : .glamsterdam ≤ fork) {data : PayloadAttestationData}
    {positions : List (Fin (ptcSize preset fork).toNat)} {error : ForkChoiceError}
    (sized : store.VotesSized fork) (failed : store.recordPtcVotes data positions = .error error) :
    error = .unknownPayloadVotes data.beaconBlockRoot := by
  -- Each position of the committee is within votes with one entry per position.
  have inside : ∀ votes : Array (Option Bool), votes.size = (ptcSize preset fork).toNat →
      ∀ position ∈ positions.map (·.val), position < votes.size := by
    intro votes size position mem
    obtain ⟨index, -, rfl⟩ := List.mem_map.mp mem
    rw [size]
    exact index.isLt
  unfold recordPtcVotes ptcVotes at failed
  cases timely : store.payloadTimelinessVote[data.beaconBlockRoot]? with
  | none =>
    simp [timely, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at failed
    exact failed.symm
  | some timeliness =>
    cases available : store.payloadDataAvailabilityVote[data.beaconBlockRoot]? with
    | none =>
      simp [timely, available, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        pure, Except.pure] at failed
      exact failed.symm
    | some availability =>
      obtain ⟨_, timelySet⟩ :=
        (setPtcVotes_exists_ok_iff (root := data.beaconBlockRoot)
          (value := data.payloadPresent)).mpr
        (inside timeliness (sized gloas _ _ (.inl timely)))
      obtain ⟨_, availableSet⟩ :=
        (setPtcVotes_exists_ok_iff (root := data.beaconBlockRoot)
          (value := data.blobDataAvailable)).mpr
        (inside availability (sized gloas _ _ (.inr available)))
      simp [timely, available, timelySet, availableSet, bind, Except.bind, pure,
        Except.pure] at failed

/-- In a reachable store, a vote of the payload committee never names a position past the votes.

The positions are those of the committee, and each vote has one entry per position. -/
theorem Store.ReachableAt.onPayloadAttestationMessage_ne_ptcPositionOutOfRange
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage fork} {isFromBlock : Bool}
    (root : Root) (position : Nat) :
    store.onPayloadAttestationMessage config checks gloas message isFromBlock ≠
      .error (.ptcPositionOutOfRange root position) := by
  intro failed
  have meets : ErrorsMeet (fun e => ∀ r p, e ≠ .ptcPositionOutOfRange r p)
      (store.onPayloadAttestationMessage config checks gloas message isFromBlock) := by
    unfold Store.onPayloadAttestationMessage
    refine .bind ?_ fun ⟨stateFork, state⟩ found => ?_
    · unfold Store.forkedBlockState
      split
      · exact .pure _
      · exact .throw (by simp)
    -- The state of the block is of the fork of the anchor, as every state of the store.
    obtain rfl : stateFork = fork :=
      reachable.fork_of_blockState (Store.forkedBlockState_ok_iff.mp found)
    unfold Option.elim
    dsimp only
    -- Each step fails with an error of another kind, or not at all.
    --
    -- Recording the votes fails only without votes for the block, since they are sized.
    repeat' first
      | exact .pure _
      | exact .throw (by simp)
      | exact .mapError fun _ _ _ _ => by simp
      | exact fun _ checked r p same =>
          Store.validatePtcMessage_ne_ptcPositionOutOfRange r p (same ▸ checked)
      | exact fun _ recorded => by
          rw [Store.recordPtcVotes_error_of_votesSized (gloas := gloas) reachable.votesSized
            recorded]
          simp
      | refine .bind ?_ fun _ _ => ?_
      | split
  exact meets _ failed root position rfl

/-- From Gloas, in a reachable store, each known block has its timeliness votes of the committee.
-/
theorem Store.ReachableAt.payloadTimelinessVote_isSome
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {root : Root}
    (known : store.blocks.contains root) (gloas : .glamsterdam ≤ fork) :
    (store.payloadTimelinessVote[root]?).isSome :=
  ((reachable.entries_aux known).2.2 gloas).2.1

/-- From Gloas, in a reachable store, each known block has its availability votes of the committee.
-/
theorem Store.ReachableAt.payloadDataAvailabilityVote_isSome
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {root : Root}
    (known : store.blocks.contains root) (gloas : .glamsterdam ≤ fork) :
    (store.payloadDataAvailabilityVote[root]?).isSome :=
  ((reachable.entries_aux known).2.2 gloas).2.2

/-- Recording committee votes succeeds when the store holds both votes of the block, one per seat.
-/
theorem Store.recordPtcVotes_exists_ok_of_sized (data : PayloadAttestationData)
    (positions : List (Fin (ptcSize preset fork).toNat))
    {timeliness availability : Array (Option Bool)}
    -- The store holds the timeliness votes of the block.
    (timely : store.payloadTimelinessVote[data.beaconBlockRoot]? = some timeliness)
    -- They have one entry per committee seat.
    (timelySize : timeliness.size = (ptcSize preset fork).toNat)
    -- The store holds the availability votes of the block.
    (available : store.payloadDataAvailabilityVote[data.beaconBlockRoot]? = some availability)
    -- They have one entry per committee seat.
    (availableSize : availability.size = (ptcSize preset fork).toNat) :
    -- Recording the votes at those positions succeeds.
    ∃ after, store.recordPtcVotes data positions = .ok after := by
  -- A committee position fits both arrays, even when a member holds several positions.
  have sets (votes : Array (Option Bool)) (value : Bool)
      (size : votes.size = (ptcSize preset fork).toNat) :
      ∃ out, setPtcVotes data.beaconBlockRoot votes value (positions.map Fin.val) = .ok out := by
    apply setPtcVotes_exists_ok_iff.mpr
    intro position member
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp member
    exact size.symm ▸ index.isLt
  obtain ⟨_, timelySet⟩ := sets timeliness data.payloadPresent timelySize
  obtain ⟨_, availableSet⟩ := sets availability data.blobDataAvailable availableSize
  simp only [Store.recordPtcVotes, Store.ptcVotes, timely, available, bind, Except.bind, pure,
    Except.pure, timelySet, availableSet]
  exact ⟨_, rfl⟩

/-- From Gloas, in a reachable store, recording committee votes for a known block succeeds. -/
theorem Store.ReachableAt.recordPtcVotes_exists_ok
    -- The handlers build the store from the anchor.
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork) (data : PayloadAttestationData)
    -- The store holds the block that the votes name.
    (known : store.blocks.contains data.beaconBlockRoot)
    (positions : List (Fin (ptcSize preset fork).toNat)) :
    -- Recording the votes at those positions succeeds.
    ∃ after, store.recordPtcVotes data positions = .ok after := by
  obtain ⟨timeliness, timely⟩ :=
    Option.isSome_iff_exists.mp (reachable.payloadTimelinessVote_isSome known gloas)
  obtain ⟨availability, available⟩ :=
    Option.isSome_iff_exists.mp (reachable.payloadDataAvailabilityVote_isSome known gloas)
  exact Store.recordPtcVotes_exists_ok_of_sized data positions timely
    (reachable.votesSized gloas _ _ (.inl timely)) available
    (reachable.votesSized gloas _ _ (.inr available))

/-- In a reachable store, each known block has an unrealized justified checkpoint. -/
theorem Store.ReachableAt.unrealizedJustification_ok
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {root : Root}
    (known : store.blocks.contains root) :
    ∃ checkpoint, store.unrealizedJustification root = .ok checkpoint := by
  obtain ⟨checkpoint, h⟩ :=
    Option.isSome_iff_exists.mp (reachable.unrealizedJustification_isSome known)
  exact ⟨checkpoint, by simp [Store.unrealizedJustification, h, pure, Except.pure]⟩

/-- In a reachable store, the late test answers for each known block but the anchor before Gloas.
-/
theorem Store.ReachableAt.isHeadLate_ok
    (reachable : Store.ReachableAt config anchorState anchorBlock store) {root : Root}
    (known : store.blocks.contains root)
    (notAnchor : .glamsterdam ≤ fork ∨ SszType.hashTreeRoot anchorBlock ≠ .ok root) :
    ∃ late, store.isHeadLate root = .ok late := by
  obtain ⟨t, h⟩ := Option.isSome_iff_exists.mp (reachable.blockTimeliness_isSome known notAnchor)
  exact ⟨!t, Store.isHeadLate_ok_iff.mpr ⟨t, h, rfl⟩⟩

/-- In a reachable store, the test of two known blocks on justification answers. -/
theorem Store.ReachableAt.isFfgCompetitive_ok
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    {headRoot parentRoot : Root}
    (headKnown : store.blocks.contains headRoot) (parentKnown : store.blocks.contains parentRoot) :
    ∃ competitive, store.isFfgCompetitive headRoot parentRoot = .ok competitive := by
  obtain ⟨first, hFirst⟩ :=
    Option.isSome_iff_exists.mp (reachable.unrealizedJustification_isSome headKnown)
  obtain ⟨second, hSecond⟩ :=
    Option.isSome_iff_exists.mp (reachable.unrealizedJustification_isSome parentKnown)
  exact ⟨decide (first = second),
    Store.isFfgCompetitive_ok_iff.mpr ⟨first, second, hFirst, hSecond, rfl⟩⟩

/-- The choice of a proposer in a reachable store, from the answers of its tests.

The store answers the late test and the test on justification by itself.

The head must not be the anchor before Gloas.

The other tests and conditions are those of the choice in any store. -/
theorem Store.ReachableAt.getProposerHead_eq
    (reachable : Store.ReachableAt config anchorState anchorBlock store)
    {headNode : ForkChoiceNode} {slot : Slot} {head parent : ForkedBeaconBlock preset}
    {shuffling recent onTime weak strong equivocation : Bool}
    (notAnchor : .glamsterdam ≤ fork ∨ SszType.hashTreeRoot anchorBlock ≠ .ok headNode.root)
    (unboosted : store.proposerBoostRoot ≠ headNode.root)
    (headKnown : store.blocks[headNode.root]? = some head)
    (parentKnown : store.blocks[head.parentRoot]? = some parent)
    (shufflingFound : shufflingAllowsReorg preset fork slot = .ok shuffling)
    (recentFound : store.isFinalizationOk config slot = .ok recent)
    (onTimeFound : store.isProposingOnTime config = .ok onTime)
    (parentFits : parent.slot.toNat + 1 < 2 ^ 64) (headFits : head.slot.toNat + 1 < 2 ^ 64)
    (weakFound : store.isHeadWeak config fork headNode.root = .ok weak)
    (strongFound : store.isParentStrong config fork headNode.root = .ok strong)
    (equivocationFound : store.isProposerEquivocation headNode.root = .ok equivocation) :
    ∃ late competitive, store.isHeadLate headNode.root = .ok late ∧
      store.isFfgCompetitive headNode.root head.parentRoot = .ok competitive ∧
      store.getProposerHead config fork headNode slot = .ok
        (if (late ∧ shuffling ∧ competitive ∧ recent ∧ onTime ∧
              (parent.slot.toNat + 1 = head.slot.toNat ∧ head.slot.toNat + 1 = slot.toNat) ∧
              weak ∧ strong) ∨
            (weak ∧ head.slot.toNat + 1 = slot.toNat ∧ equivocation)
          then ⟨head.parentRoot, parentPayloadStatus fork head parent⟩
          else headNode) := by
  have headContains : store.blocks.contains headNode.root = true := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, headKnown]
    rfl
  have parentContains : store.blocks.contains head.parentRoot = true := by
    rw [Std.TreeMap.contains_eq_isSome_getElem?, parentKnown]
    rfl
  obtain ⟨late, lateFound⟩ := reachable.isHeadLate_ok headContains notAnchor
  obtain ⟨competitive, competitiveFound⟩ :=
    reachable.isFfgCompetitive_ok headContains parentContains
  exact ⟨late, competitive, lateFound, competitiveFound, Store.getProposerHead_eq unboosted
    headKnown parentKnown lateFound shufflingFound competitiveFound recentFound onTimeFound
    parentFits headFits weakFound strongFound equivocationFound⟩

end EthLib.Consensus
