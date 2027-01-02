module

public import EthLib.Consensus.Proofs.ForkChoice.InvalidPayloadRuns
import EthLib.Consensus.Proofs.ForkChoice.Optimistic
import EthLib.Consensus.Proofs.ForkChoice.StoreReads

/-!
# Proofs: equal PTC votes at repeated positions

The committee samples its members by balance, so one validator can hold several positions.

A vote of the committee sets both votes of its validator at every position it holds.

So from Gloas, a store that the handlers build holds equal votes at repeated positions.

Removals of invalid payloads drop the states and the votes of a block together, and keep this.

The handler is that of [EIP-7732, Fork-Choice changes][epbs].

[epbs]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-choice-changes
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

/-- Seat uniformity holds when block states and both PTC vote maps are unchanged. -/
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
  simp only [bind_ok_iff, ptcVotes_eq_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨tv, htm, dv, hdm, rfl⟩ := ok
  intro r s c found got i j eq
  have old := held r s c found got i j eq
  dsimp only [Store.payloadTimelinessVote, Store.payloadDataAvailabilityVote]
  simp only [getElem?_insert_root]
  by_cases hit : data.beaconBlockRoot = r
  · subst hit
    cases stateFound.symm.trans found
    cases ptcOk.symm.trans got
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

/-- Advancing the store by one slot tick preserves both PTC vote maps. -/
private theorem onTickPerSlot_keeps_ptcVotes {timeMs : UInt64} {gloas : .glamsterdam ≤ fork}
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

/-- Pulling up the tip preserves both PTC vote maps. -/
private theorem computePulledUpTip_keeps_ptcVotes {root : Root} {gloas : .glamsterdam ≤ fork}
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
  -- Block timeliness and the proposer boost change no vote.
  obtain ⟨_, _, _, _, -, -, -, -, _, -, recorded⟩ :=
    recordBlockTimeliness_eq_ok_iff.mp run.recordedOk
  obtain ⟨_, _, _, _, -, -, -, -, boosted⟩ := updateProposerBoostRoot_eq_ok_iff.mp run.boostedOk
  obtain ⟨t3, d3⟩ := computePulledUpTip_keeps_ptcVotes (gloas := gloas) run.pulledOk
  apply votes.of_eq
  · rw [run.blockStates, run.votedEq]
  · rw [t3, boosted, recorded]
    split <;> simp [updateCheckpoints_eq]
  · rw [d3, boosted, recorded]
    split <;> simp [updateCheckpoints_eq]

/-- Removing blocks drops their states and votes together, and keeps seat uniformity. -/
private theorem PtcSeatsUniform.removeBlocks {gloas : .glamsterdam ≤ fork}
    (held : PtcSeatsUniform config gloas a) (roots : List Root) :
    PtcSeatsUniform config gloas (a.removeBlocks roots) := by
  intro r s c found got i j eq
  rw [removeBlocks_blockStates] at found
  rw [removeBlocks_payloadTimelinessVote, removeBlocks_payloadDataAvailabilityVote]
  split at found
  · cases found
  · simp only [*]
    exact held r s c found got i j eq

/-- Every store from Gloas that the handlers build keeps equal votes at repeated PTC seats. -/
private theorem Store.ReachableWithInvalidPayloads.ptcSeatsUniform
    {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    (gloas : .glamsterdam ≤ fork)
    (reachable : Store.ReachableWithInvalidPayloads config anchorState anchorBlock store) :
    PtcSeatsUniform config gloas store := by
  induction reachable with
  | anchor made =>
    obtain ⟨_, -, -, -, fromGloas⟩ := getForkchoiceStore_fields made
    obtain ⟨-, -, ht, hd⟩ := fromGloas gloas
    intro r s c found got i j eq
    rw [ht, hd]
    simp only [getElem?_insert_root, Std.TreeMap.getElem?_emptyc]
    split <;> simp
  | tick _ ticked ih =>
    obtain ⟨_, _, -, caughtUp, last⟩ := onTick_ok ticked
    have one : ∀ {x y : Store preset fork} {t}, PtcSeatsUniform config gloas x →
        x.onTickPerSlot config t = .ok y → PtcSeatsUniform config gloas y := fun held h =>
      let ⟨ht, hd⟩ := onTickPerSlot_keeps_ptcVotes (gloas := gloas) h
      let ⟨_, _, _, _, states, _⟩ := onTickPerSlot_frame h
      held.of_eq states ht hd
    exact one (tickToSlot_preserves (P := PtcSeatsUniform config gloas)
      (fun held h => one held h) ih caughtUp) last
  | block _ h ih => exact ih.of_onBlock h
  | attestation _ h ih =>
    unfold onAttestation at h
    simp only [bind_ok_iff] at h
    obtain ⟨_, -, _, storing, _, -, _, -, _, -, _, -, h⟩ := h
    split at h
    · cases h
      rcases storeTargetCheckpointState_eq_ok_iff.mp storing with
        ⟨-, rfl⟩ | ⟨_, -, -, rfl⟩ <;> exact ih
    · cases h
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
  | invalidPayload _ invalidated ih =>
    rcases onInvalidPayload_eq invalidated with
      ⟨-, rfl⟩ | ⟨-, _, removed⟩ | ⟨_, _, _, -, -, removed⟩
    · exact ih
    · rcases removeDescendants_eq removed with ⟨-, rfl⟩ | ⟨roots, -, -, rfl⟩
      · exact ih
      · exact ih.removeBlocks roots
    · refine foldlM_ok_invariant (PtcSeatsUniform config gloas)
        (fun _ _ _ held step => ?_) ih removed
      rcases removeFullDescendants_eq step with ⟨-, rfl⟩ | ⟨roots, -, -, -, rfl⟩
      · exact held
      · exact (held.removeBlocks roots).of_eq rfl rfl rfl

/-- Repeated PTC positions of one validator hold equal payload timeliness votes. -/
theorem Store.ReachableWithInvalidPayloads.payloadTimelinessVote_eq_of_same_validator
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The handlers build the store from the anchor, perhaps with invalid payloads removed.
    (reachable : Store.ReachableWithInvalidPayloads config anchorState anchorBlock store)
    {root : Root} {state : BeaconState preset fork}
    {ptc : PayloadTimelinessCommittee preset}
    {votes : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The store holds `state` for `root`.
    (found : store.blockStates[root]? = some state)
    -- `ptc` is the payload timeliness committee of `state` at its slot.
    (got : getPtc config state gloas state.slot = .ok ptc)
    -- The store holds `votes` as the payload timeliness votes for `root`.
    (voted : (store.payloadTimelinessVote gloas)[root]? = some votes)
    -- Two positions assigned to the same validator.
    {i j : Fin preset.PTC_SIZE.toNat} (same : ptc[i] = ptc[j]) :
    -- Their payload timeliness votes agree.
    votes[i] = votes[j] := by
  have seats := (reachable.ptcSeatsUniform gloas root state ptc found got i j same).1
  simpa only [voted, Option.map_some, Option.some.injEq] using seats

/-- Repeated PTC positions of one validator hold equal payload data availability votes. -/
theorem Store.ReachableWithInvalidPayloads.payloadDataAvailabilityVote_eq_of_same_validator
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The handlers build the store from the anchor, perhaps with invalid payloads removed.
    (reachable : Store.ReachableWithInvalidPayloads config anchorState anchorBlock store)
    {root : Root} {state : BeaconState preset fork}
    {ptc : PayloadTimelinessCommittee preset}
    {votes : Vector (Option Bool) preset.PTC_SIZE.toNat}
    -- The store holds `state` for `root`.
    (found : store.blockStates[root]? = some state)
    -- `ptc` is the payload timeliness committee of `state` at its slot.
    (got : getPtc config state gloas state.slot = .ok ptc)
    -- The store holds `votes` as the payload data availability votes for `root`.
    (voted : (store.payloadDataAvailabilityVote gloas)[root]? = some votes)
    -- Two positions assigned to the same validator.
    {i j : Fin preset.PTC_SIZE.toNat} (same : ptc[i] = ptc[j]) :
    -- Their payload data availability votes agree.
    votes[i] = votes[j] := by
  have seats := (reachable.ptcSeatsUniform gloas root state ptc found got i j same).2
  simpa only [voted, Option.map_some, Option.some.injEq] using seats

end EthLib.Consensus
