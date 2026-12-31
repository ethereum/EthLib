module

public import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Base.Proofs.MapM

/-!
# Proofs: equal PTC votes at repeated seats

A validator can appear at more than one position in a payload timeliness committee.

Every PTC vote handler writes to every position of that validator at once.

In any reachable store from Gloas, repeated seats of one validator hold equal votes.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base EthLib.Consensus.Store

variable {preset : Preset} {fork : Fork} {config : Config} {a after : Store preset fork}

/-- Repeated positions of one validator hold equal timeliness and availability votes. -/
private def PtcSeatsUniform (config : Config) (gloas : .glamsterdam ≤ fork)
    (a : Store preset fork) : Prop :=
  ∀ (root : Root) (state : BeaconState preset fork)
    (ptc : PayloadTimelinessCommittee preset),
    a.blockStates[root]? = some state →
    getPtc config state gloas state.slot = .ok ptc →
    ∀ i j : Fin preset.PTC_SIZE.toNat, ptc[i] = ptc[j] →
      ((a.payloadTimelinessVote gloas)[root]?.map (·[i])) =
        ((a.payloadTimelinessVote gloas)[root]?.map (·[j])) ∧
      ((a.payloadDataAvailabilityVote gloas)[root]?.map (·[i])) =
        ((a.payloadDataAvailabilityVote gloas)[root]?.map (·[j]))

/-- Preserve seat uniformity when block states and both PTC vote maps are unchanged. -/
private theorem PtcSeatsUniform.of_eq {gloas : .glamsterdam ≤ fork}
    (held : PtcSeatsUniform config gloas a)
    (states : after.blockStates = a.blockStates)
    (timeliness : after.payloadTimelinessVote gloas = a.payloadTimelinessVote gloas)
    (availability : after.payloadDataAvailabilityVote gloas =
      a.payloadDataAvailabilityVote gloas) :
    PtcSeatsUniform config gloas after := by
  intro r s c found got i j eq
  rw [states] at found
  rw [timeliness, availability]
  exact held r s c found got i j eq

/-- Recording PTC votes at all positions of one validator preserves seat uniformity. -/
private theorem PtcSeatsUniform.of_recordPtcVotes {gloas : .glamsterdam ≤ fork}
    {data : PayloadAttestationData} {state : BeaconState preset fork}
    {ptc : PayloadTimelinessCommittee preset} {validator : ValidatorIndex}
    -- The store before recording has equal votes at repeated seats.
    (held : PtcSeatsUniform config gloas a)
    -- The store holds `state` for the voted block root.
    (stateFound : a.blockStates[data.beaconBlockRoot]? = some state)
    -- `ptc` is the payload timeliness committee of `state` at its slot.
    (ptcOk : getPtc config state gloas state.slot = .ok ptc)
    -- Recording the validator's positions succeeds with `after`.
    (ok : a.recordPtcVotes gloas data (ptcPositions ptc validator) = .ok after) :
    -- The updated store keeps equal votes at repeated seats.
    PtcSeatsUniform config gloas after := by
  unfold recordPtcVotes at ok
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨t, ht, d, hd, rfl⟩ := ok
  intro r s c found got i j eq
  have old := held r s c found got i j eq
  dsimp only [Store.payloadTimelinessVote, Store.payloadDataAvailabilityVote]
  simp only [getElem?_insert_root]
  by_cases hit : data.beaconBlockRoot = r
  · subst hit
    rw [stateFound] at found
    cases found
    rw [ptcOk] at got
    cases got
    unfold ptcVotes at ht hd
    cases htm : (a.payloadTimelinessVote gloas)[data.beaconBlockRoot]? with
    | none => simp [htm, throw, throwThe, MonadExceptOf.throw] at ht
    | some tv =>
      cases hdm : (a.payloadDataAvailabilityVote gloas)[data.beaconBlockRoot]? with
      | none => simp [hdm, throw, throwThe, MonadExceptOf.throw] at hd
      | some dv =>
        simp only [htm, hdm, pure, Except.pure, Except.ok.injEq] at ht hd
        subst ht hd
        rw [htm, hdm] at old
        simp only [Option.map_some, Option.some.injEq] at old
        simp only [↓reduceIte, Option.map_some, Option.some.injEq]
        by_cases mem : i ∈ ptcPositions ptc validator
        · have mem' : j ∈ ptcPositions ptc validator := by
            rw [mem_ptcPositions] at mem ⊢
            exact eq.symm.trans mem
          rw [setPtcVotes_get_of_mem mem, setPtcVotes_get_of_mem mem',
            setPtcVotes_get_of_mem mem, setPtcVotes_get_of_mem mem']
          exact ⟨rfl, rfl⟩
        · have mem' : j ∉ ptcPositions ptc validator := by
            intro h
            rw [mem_ptcPositions] at mem h
            exact mem (eq.trans h)
          rw [setPtcVotes_get_of_not_mem mem, setPtcVotes_get_of_not_mem mem',
            setPtcVotes_get_of_not_mem mem, setPtcVotes_get_of_not_mem mem']
          exact old
  · simpa only [hit, ↓reduceIte] using old

/-- Processing one payload attestation message preserves seat uniformity. -/
private theorem PtcSeatsUniform.of_onPayloadAttestationMessage {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage} {isFromBlock : Bool}
    (accepted : a.onPayloadAttestationMessage config checks gloas message isFromBlock =
      .ok after) (held : PtcSeatsUniform config gloas a) :
    PtcSeatsUniform config gloas after := by
  obtain ⟨state, found, ⟨_, rfl⟩ | ⟨_, ptc, ptcOk, _, recorded⟩⟩ :=
    onPayloadAttestationMessage_cases accepted
  · exact held
  · exact held.of_recordPtcVotes found ptcOk recorded

/-- Processing a list of block payload attestations preserves seat uniformity. -/
private theorem PtcSeatsUniform.of_notifyPtcMessages {checks : SignatureChecks}
    {gloas : .glamsterdam ≤ fork} {state : BeaconState preset fork}
    {xs : List (PayloadAttestation preset)}
    (ok : a.notifyPtcMessages config checks gloas state xs = .ok after)
    (held : PtcSeatsUniform config gloas a) : PtcSeatsUniform config gloas after := by
  unfold notifyPtcMessages at ok
  refine foldlM_ok_invariant (PtcSeatsUniform config gloas) (fun _ _ _ start step => ?_) held ok
  simp only [bind_ok_iff] at step
  obtain ⟨_, _, step⟩ := step
  exact foldlM_ok_invariant (PtcSeatsUniform config gloas)
    (fun _ _ _ ih h => ih.of_onPayloadAttestationMessage h) start step

/-- Processing a single tick per slot preserves both PTC vote maps. -/
private theorem onTickPerSlot_samePtcVotes {timeMs : UInt64} {gloas : .glamsterdam ≤ fork}
    (ticked : a.onTickPerSlot config timeMs = .ok after) :
    after.payloadTimelinessVote gloas = a.payloadTimelinessVote gloas ∧
    after.payloadDataAvailabilityVote gloas = a.payloadDataAvailabilityVote gloas := by
  unfold onTickPerSlot at ticked
  simp only [bind_ok_iff] at ticked
  obtain ⟨_, -, _, -, ticked⟩ := ticked
  split at ticked <;>
    · obtain ⟨_, _, ticked⟩ := ticked
      split at ticked <;>
        · simp only [pure, Except.pure, Except.ok.injEq] at ticked
          subst ticked
          simp [updateCheckpoints_eq]

/-- Recording block timeliness preserves both PTC vote maps. -/
private theorem recordBlockTimeliness_samePtcVotes {root : Root} {gloas : .glamsterdam ≤ fork}
    (recorded : a.recordBlockTimeliness config root = .ok after) :
    after.payloadTimelinessVote gloas = a.payloadTimelinessVote gloas ∧
    after.payloadDataAvailabilityVote gloas = a.payloadDataAvailabilityVote gloas := by
  unfold recordBlockTimeliness at recorded
  simp only [bind_ok_iff] at recorded
  obtain ⟨_, -, _, -, _, -, _, -, recorded⟩ := recorded
  simp only [gloas, ↓reduceDIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at recorded
  obtain ⟨_, -, rfl⟩ := recorded
  exact ⟨rfl, rfl⟩

/-- Updating the proposer boost root preserves both PTC vote maps. -/
private theorem updateProposerBoostRoot_samePtcVotes {head root : Root}
    {gloas : .glamsterdam ≤ fork}
    (updated : a.updateProposerBoostRoot config head root = .ok after) :
    after.payloadTimelinessVote gloas = a.payloadTimelinessVote gloas ∧
    after.payloadDataAvailabilityVote gloas = a.payloadDataAvailabilityVote gloas := by
  obtain ⟨_, _, _, _, -, -, -, -, rfl⟩ := updateProposerBoostRoot_eq_ok_iff.mp updated
  split <;> exact ⟨rfl, rfl⟩

/-- Pulling up the tip preserves both PTC vote maps. -/
private theorem computePulledUpTip_samePtcVotes {root : Root} {gloas : .glamsterdam ≤ fork}
    (pulled : a.computePulledUpTip config root = .ok after) :
    after.payloadTimelinessVote gloas = a.payloadTimelinessVote gloas ∧
    after.payloadDataAvailabilityVote gloas = a.payloadDataAvailabilityVote gloas := by
  unfold computePulledUpTip at pulled
  simp only [bind_ok_iff] at pulled
  obtain ⟨_, -, _, -, _, -, _, -, pulled⟩ := pulled
  split at pulled <;>
    · simp only [pure, Except.pure, Except.ok.injEq] at pulled
      subst pulled
      simp only [updateCheckpoints_eq, updateUnrealizedCheckpoints]
      split <;> split <;> simp

/-- Processing a signed block preserves seat uniformity. -/
private theorem PtcSeatsUniform.of_onBlock {checks : SignatureChecks}
    {sources : BlockSources preset fork} {signed : SignedBeaconBlock preset fork}
    {gloas : .glamsterdam ≤ fork}
    (added : a.onBlock config checks sources signed = .ok after)
    (held : PtcSeatsUniform config gloas a) : PtcSeatsUniform config gloas after := by
  rcases onBlock_cases added with rfl | ⟨root, -, -, -, ⟨run⟩⟩
  · exact held
  have voted := run.votedOk
  unfold recordBlockPtcVotes at voted
  simp only [gloas, ↓reduceDIte] at voted
  have votes : PtcSeatsUniform config gloas run.voted := by
    apply PtcSeatsUniform.of_notifyPtcMessages voted
    intro r s c found got i j eq
    dsimp only [Store.payloadTimelinessVote, Store.payloadDataAvailabilityVote]
    by_cases h : root = r
    · subst h
      simp
    · simp only [getElem?_insert_root, h, ↓reduceIte] at found ⊢
      exact held r s c found got i j eq
  obtain ⟨t1, d1⟩ := recordBlockTimeliness_samePtcVotes (gloas := gloas) run.recordedOk
  obtain ⟨t2, d2⟩ := updateProposerBoostRoot_samePtcVotes (gloas := gloas) run.boostedOk
  obtain ⟨t3, d3⟩ := computePulledUpTip_samePtcVotes (gloas := gloas) run.pulledOk
  apply votes.of_eq
  · rw [run.blockStates, run.votedEq]
  · exact t3.trans (by simpa [updateCheckpoints_eq] using t2.trans t1)
  · exact d3.trans (by simpa [updateCheckpoints_eq] using d2.trans d1)

/-- Every reachable store from Gloas keeps equal votes at repeated PTC seats. -/
private theorem Reachable.ptcSeatsUniform {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    (gloas : .glamsterdam ≤ fork)
    (reachable : Store.Reachable config anchorState anchorBlock store) :
    PtcSeatsUniform config gloas store := by
  induction reachable with
  | anchor made =>
    have extra := (getForkchoiceStore_fields made).choose_spec.2.2.2
    obtain ⟨_, _, ht, hd⟩ := extra gloas
    intro r s c found got i j eq
    rw [ht, hd]
    simp only [getElem?_insert_root, Std.TreeMap.getElem?_emptyc]
    split <;> simp
  | tick _ ticked ih =>
    obtain ⟨_, _, -, caughtUp, last⟩ := onTick_ok ticked
    have one : ∀ {x y : Store preset fork} {t}, PtcSeatsUniform config gloas x →
        x.onTickPerSlot config t = .ok y → PtcSeatsUniform config gloas y := fun held h =>
      let ⟨ht, hd⟩ := onTickPerSlot_samePtcVotes (gloas := gloas) h
      held.of_eq (onTickPerSlot_frame h).2.2.2.2.1 ht hd
    exact one (tickToSlot_preserves (P := PtcSeatsUniform config gloas)
      (fun held h => one held h) ih caughtUp) last
  | block _ h ih => exact ih.of_onBlock h
  | attestation _ h ih =>
    unfold onAttestation at h
    simp only [bind_ok_iff] at h
    obtain ⟨_, _, stored, storing, _, _, _, _, _, _, _, _, h⟩ := h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have kept : PtcSeatsUniform config gloas stored := by
        unfold storeTargetCheckpointState at storing
        split at storing
        · simp only [pure, Except.pure, Except.ok.injEq] at storing
          subst storing
          exact ih
        · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at storing
          obtain ⟨_, _, rfl⟩ := storing
          exact ih
      exact kept.of_eq rfl rfl rfl
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | attesterSlashing _ h ih =>
    unfold onAttesterSlashing at h
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, _, h⟩ := h
    subst h
    exact ih
  | payloadAttestation _ h ih => exact ih.of_onPayloadAttestationMessage h
  | envelope _ h ih =>
    obtain ⟨_, rfl⟩ := onExecutionPayloadEnvelope_changes h
    exact ih

/-- Repeated PTC positions of one validator hold equal payload timeliness votes. -/
theorem Store.Reachable.payloadTimelinessVote_eq_of_ptc_eq
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    {root : Root} {state : BeaconState preset fork}
    {ptc : PayloadTimelinessCommittee preset}
    -- The store holds `state` for `root`.
    (found : store.blockStates[root]? = some state)
    -- `ptc` is the payload timeliness committee of `state` at its slot.
    (got : getPtc config state gloas state.slot = .ok ptc)
    -- Two positions assigned to the same validator.
    {i j : Fin preset.PTC_SIZE.toNat} (same : ptc[i] = ptc[j]) :
    -- Their payload timeliness vote entries agree.
    ((store.payloadTimelinessVote gloas)[root]?.map (·[i])) =
      ((store.payloadTimelinessVote gloas)[root]?.map (·[j])) :=
  (Reachable.ptcSeatsUniform gloas reachable root state ptc found got i j same).1

/-- Repeated PTC positions of one validator hold equal payload data availability votes. -/
theorem Store.Reachable.payloadDataAvailabilityVote_eq_of_ptc_eq
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The store is reachable from the anchor.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    {root : Root} {state : BeaconState preset fork}
    {ptc : PayloadTimelinessCommittee preset}
    -- The store holds `state` for `root`.
    (found : store.blockStates[root]? = some state)
    -- `ptc` is the payload timeliness committee of `state` at its slot.
    (got : getPtc config state gloas state.slot = .ok ptc)
    -- Two positions assigned to the same validator.
    {i j : Fin preset.PTC_SIZE.toNat} (same : ptc[i] = ptc[j]) :
    -- Their payload data availability vote entries agree.
    ((store.payloadDataAvailabilityVote gloas)[root]?.map (·[i])) =
      ((store.payloadDataAvailabilityVote gloas)[root]?.map (·[j])) :=
  (Reachable.ptcSeatsUniform gloas reachable root state ptc found got i j same).2

end EthLib.Consensus
