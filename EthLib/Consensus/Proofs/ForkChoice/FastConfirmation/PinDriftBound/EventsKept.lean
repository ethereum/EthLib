module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.Transition.EpochReads
public import EthLib.Consensus.Proofs.Transition.RegistryKept
import EthLib.Consensus.Proofs.Transition.InactivityLeakBound
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.LookaheadActive
import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Ownership
import Mathlib.Algebra.Order.Floor.Div

@[expose] public section

namespace EthLib.Consensus.Models.Network

open DirectSafety.Apriori.Internal (recordBalance_single)

section

/-! Which validator fields persist through transitions and their recorded events. -/

namespace PinDrift.Internal

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A replay step keeps the registry and the slot, and records no deposit event. -/
private structure Grew {f : Fork} (p q : BalanceReplay preset f) : Prop where
  kept : RegistryKept p.1 q.1
  slot : q.1.slot = p.1.slot
  size : q.1.validators.data.size = p.1.validators.data.size
  events : ∀ e ∈ q.2, e ∈ p.2 ∨ e.source ≠ .deposits

/-- A replay step that does nothing grows the replay. -/
private theorem Grew.refl {f : Fork} (p : BalanceReplay preset f) : Grew p p :=
  ⟨RegistryKept.of_data rfl, rfl, rfl, fun _ member => .inl member⟩

/-- Two growing replay steps in a row grow the replay. -/
private theorem Grew.trans {f : Fork} {p q r : BalanceReplay preset f} (one : Grew p q)
    (two : Grew q r) : Grew p r where
  kept := one.kept.trans two.kept
  slot := two.slot.trans one.slot
  size := two.size.trans one.size
  events e member := by
    rcases two.events e member with old | other
    · exact one.events e old
    · exact .inr other

/-- A replay event either came from the input log or has the source of the appended events. -/
theorem mem_or_source_of_append {source : BalanceSource}
    {pre post : List (BalanceEvent preset)} {added e : BalanceEvent preset}
    (events : post = pre ++ [added]) (same : added.source = source)
    (member : e ∈ post) : e ∈ pre ∨ e.source = source := by
  rw [events] at member
  rcases List.mem_append.mp member with old | added
  · exact .inl old
  · exact .inr ((congrArg BalanceEvent.source (List.mem_singleton.mp added)).trans same)

/-- A carried pass changes the state by its action and records nothing. -/
theorem carryBalance_cases {f : Fork}
    {action : BeaconState preset f → Except TransitionError (BeaconState preset f)}
    {p q : BalanceReplay preset f} (ok : carryBalance action p = .ok q) :
    action p.1 = .ok q.1 ∧ q.2 = p.2 := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨after, computed, rfl⟩ := ok
  exact ⟨computed, rfl⟩

/-- A replay of reward and penalty deltas keeps the registry and records no deposit. -/
private theorem replayDeltas_grew {f : Fork} {source : BalanceSource}
    {deltas : Array Gwei × Array Gwei} {p q : BalanceReplay preset f}
    (notDeposit : source ≠ .deposits) (ok : replayDeltas source deltas p = .ok q) : Grew p q := by
  unfold replayDeltas at ok
  refine foldlM_ok_invariant (fun r => Grew p r) (fun r i r' previous step => ?_) (Grew.refl p) ok
  refine previous.trans ?_
  simp only [bind_ok_iff] at step
  obtain ⟨index, _, raised, raisedOk, loweredOk⟩ := step
  obtain ⟨_, _, _, raisedAction, raisedEvents⟩ := recordBalance_single raisedOk
  obtain ⟨_, _, _, loweredAction, loweredEvents⟩ := recordBalance_single loweredOk
  have raisedAction := liftAccessor_ok.mp raisedAction
  have loweredAction := liftAccessor_ok.mp loweredAction
  have first : Grew r raised :=
    ⟨RegistryKept.of_data (congrArg (·.data) (increaseBalance_validators raisedAction)),
      (frame_increaseBalance raisedAction).toFrame.slot,
      congrArg Array.size (congrArg (·.data) (increaseBalance_validators raisedAction)),
      fun e member => by
        rcases PinDrift.Internal.mem_or_source_of_append raisedEvents rfl member with old | new
        · exact .inl old
        · refine .inr ?_
          rw [new]
          exact (show BalanceSource.rewards ≠ .deposits by decide)⟩
  have second : Grew raised r' :=
    ⟨RegistryKept.of_data (congrArg (·.data) (decreaseBalance_validators loweredAction)),
      (frame_decreaseBalance loweredAction).toFrame.slot,
      congrArg Array.size (congrArg (·.data) (decreaseBalance_validators loweredAction)),
      fun e member => by
        rcases PinDrift.Internal.mem_or_source_of_append loweredEvents rfl member with old | new
        · exact .inl old
        · exact .inr (by rw [new]; exact notDeposit)⟩
  exact first.trans second

/-- The replay of the rewards and penalties keeps the registry and records no deposit. -/
private theorem replayRewards_grew {f : Fork} {p q : BalanceReplay preset f}
    (ok : replayRewards (config := config) p = .ok q) : Grew p q := by
  unfold replayRewards at ok
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact Grew.refl _
  · simp only [bind_ok_iff] at ok
    obtain ⟨ordinary, _, inactivity, _, ok⟩ := ok
    split at ok
    · obtain ⟨middle, middleOk, lastOk⟩ := bind_ok_iff.mp ok
      have first : Grew p middle := foldlM_ok_rel Grew Grew.refl Grew.trans
        (fun _ _ _ ok => replayDeltas_grew (by decide) ok) middleOk
      exact first.trans (replayDeltas_grew (by decide) lastOk)
    · obtain ⟨_, _, ok⟩ := bind_ok_iff.mp ok
      obtain ⟨one, oneOk, ok⟩ := bind_ok_iff.mp ok
      obtain ⟨two, twoOk, lastOk⟩ := bind_ok_iff.mp ok
      have middle : Grew one two := foldlM_ok_rel Grew Grew.refl Grew.trans
        (fun _ _ _ ok => replayDeltas_grew (by decide) ok) twoOk
      exact ((replayDeltas_grew (by decide) oneOk).trans middle).trans
        (replayDeltas_grew (by decide) lastOk)

/-- Each stage of an epoch before the pending deposits keeps the registry. -/
private theorem replay_stage {f : Fork} {k : EpochStage}
    (member : k ∈ [EpochStage.justification, .inactivity, .rewards, .registry, .slashings,
      .eth1Reset]) {p q : BalanceReplay preset f}
    (ok : epochReplayAction (config := config) (checks := checks) k p = .ok q) : Grew p q := by
  have sizeOf : ∀ {k' : EpochStage} (e : EpochStage.Edge config checks k' p.1 q.1),
      (k' ≠ .registry ∧ k' ≠ .pendingDeposits ∧ k' ≠ .effectiveBalances) →
        q.1.validators.data.size = p.1.validators.data.size := fun e other =>
    congrArg Array.size (congrArg (·.data) (e.validators_eq other))
  have ofEdge (edge : EpochStage.Edge config checks k p.1 q.1) (same : q.2 = p.2)
      (size : q.1.validators.data.size = p.1.validators.data.size) : Grew p q :=
    ⟨edge.registryKept, edge.slot_eq, size, fun e member => .inl (same ▸ member)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [epochReplayAction] at ok
    obtain ⟨action, same⟩ := PinDrift.Internal.carryBalance_cases ok
    exact ofEdge action same (sizeOf (k' := .justification) action ⟨nofun, nofun, nofun⟩)
  · simp only [epochReplayAction] at ok
    split at ok
    · obtain ⟨action, same⟩ := PinDrift.Internal.carryBalance_cases ok
      rename_i h
      have edge : EpochStage.Edge config checks .inactivity p.1 q.1 := by
        simp only [EpochStage.Edge, h, ↓reduceDIte]; exact action
      exact ofEdge edge same (sizeOf edge ⟨nofun, nofun, nofun⟩)
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      exact Grew.refl _
  · simp only [epochReplayAction] at ok
    exact replayRewards_grew ok
  · simp only [epochReplayAction] at ok
    obtain ⟨action, same⟩ := PinDrift.Internal.carryBalance_cases ok
    exact ofEdge action same (sameSizes_processRegistryUpdates (config := config)
      (by simpa only [EpochStage.Edge] using action)).1
  · simp only [epochReplayAction] at ok
    obtain ⟨_, _, _, action, events⟩ := recordBalance_single ok
    have edge : EpochStage.Edge config checks .slashings p.1 q.1 := action
    exact ⟨edge.registryKept, edge.slot_eq, sizeOf edge ⟨nofun, nofun, nofun⟩,
      fun e member => by
        rcases PinDrift.Internal.mem_or_source_of_append events rfl member with old | new
        · exact .inl old
        · refine .inr ?_
          rw [new]
          exact (show BalanceSource.slashings ≠ .deposits by decide)⟩
  · simp only [epochReplayAction] at ok
    split at ok
    · obtain ⟨action, same⟩ := PinDrift.Internal.carryBalance_cases ok
      rename_i h
      have edge : EpochStage.Edge config checks .eth1Reset p.1 q.1 := by
        simp only [EpochStage.Edge, h, ↓reduceDIte]; exact action
      exact ofEdge edge same (sizeOf edge ⟨nofun, nofun, nofun⟩)
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      exact Grew.refl _

/-- A later state has the exit and withdrawable epochs of an earlier one at its indices. -/
def ExitsStay {f g : Fork} (s : BeaconState preset f) (t : BeaconState preset g) : Prop :=
  ∀ (i : ℕ) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ w.exitEpoch = v.exitEpoch ∧
      w.withdrawableEpoch = v.withdrawableEpoch

/-- Two states in a row that keep the exits and withdrawable epochs keep them together. -/
private theorem ExitsStay.trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : PinDrift.Internal.ExitsStay s t) (two :
      PinDrift.Internal.ExitsStay t u) : PinDrift.Internal.ExitsStay s u :=
  fun i v found => by
    obtain ⟨m, mFound, exit, wd⟩ := one i v found
    obtain ⟨w, wFound, exit', wd'⟩ := two i m mFound
    exact ⟨w, wFound, exit'.trans exit, wd'.trans wd⟩

/-- A state with the same validators has the same exits. -/
private theorem ExitsStay.of_data {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (same : t.validators.data = s.validators.data) : PinDrift.Internal.ExitsStay s t :=
  fun i v found => ⟨v, by rw [same]; exact found, rfl, rfl⟩

/-- A deposit event of a slot reads a registry that keeps the facts of that slot's input. -/
theorem Step.deposit_input {u w : ForkedBeaconState preset}
    -- Processing one slot takes the state `u` to the state `w`.
    (ok : advanceSlotAcross config checks u = .ok w)
    -- The slot starts at or after Electra.
    (electra : .pectra ≤ u.fork)
    -- The state after the slot is before PQ.
    (beforePq : w.fork < .pq)
    -- The balance events recorded by that slot.
    {events : List (BalanceEvent preset)}
    -- Replaying the slot records the list `events`.
    (replayed : (Step.slot ok : Step config checks u w).balanceEvents = .ok events) :
    -- Every recorded event whose source is the deposits satisfies the facts below.
    ∀ e ∈ events, e.source = .deposits →
      -- Its input keeps the lifecycle, slashing and withdrawability facts of the slot input.
      RegistryKept u.state e.before.state ∧
      -- Its input has the registry size of the slot input.
      e.before.state.validators.data.size = u.state.validators.data.size ∧
      -- Its input has the current epoch of the slot input.
      getCurrentEpoch e.before.state = getCurrentEpoch u.state ∧
      -- The slot output has the exit and withdrawable epochs of the event input.
      PinDrift.Internal.ExitsStay e.before.state w.state ∧
      -- The slot ends in a later epoch than it starts.
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch w.state).toNat := by
  intro e member source
  have electraU : .pectra ≤ u.fork := electra
  obtain ⟨advanced, cached, crossings, advanceOk, upgrades, cachedOk, crossingOk, branch⟩ :=
    Step.balanceEvents_slot_any_fork ok replayed
  have noCrossings : crossings = [] :=
    DirectSafety.Apriori.Internal.upgradeBalanceReplay_electra_nil
      (u := ⟨u.fork, advanced⟩) electraU crossingOk
  rcases branch with ⟨_, eventsEq⟩ | ⟨middle, paid, updated, recorded, recordOk, -, paidValidators,
      -, -, updatedOk, validatorsEq, _, eventsEq, next, nextNat, nextSlot, nextMod, -⟩
  · rw [eventsEq, noCrossings] at member
    cases member
  rw [eventsEq, noCrossings, List.append_nil] at member
  have cachedKept : RegistryKept u.state cached := by
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact RegistryKept.of_data rfl
  have cachedSlot : cached.slot = u.state.slot := (frame_processSlot cachedOk).slot
  have trace := epochBalanceReplay_trace recordOk
  change EpochTrace _ ([EpochStage.justification, .inactivity, .rewards, .registry, .slashings,
    .eth1Reset] ++ [.pendingDeposits, .pendingConsolidations]) _ _ at trace
  obtain ⟨six, head, rest⟩ := EpochTrace.append_iff.mp trace
  have grew : Grew (cached, []) six := head.transport (fun p q => Grew p q) Grew.refl Grew.trans
    (fun _ member _ _ computed => replay_stage member computed)
  cases rest with
  | cons first rest =>
    cases rest with
    | cons second rest =>
      cases rest
      simp only [epochReplayAction, electraU, ↓reduceDIte, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at first second
      obtain ⟨deposited, depositOk, rfl⟩ := first
      obtain ⟨consolidated, consolidatedOk, same⟩ := second
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      rcases List.mem_append.mp member with old | last
      · rcases List.mem_append.mp old with old | added
        · rcases grew.events e old with listed | other
          · cases listed
          · exact absurd source other
        · rw [List.mem_singleton.mp added]
          have cachedSize : cached.validators.data.size = u.state.validators.data.size := by
            obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
            rfl
          have same : getCurrentEpoch six.1 = getCurrentEpoch u.state := by
            simp only [getCurrentEpoch, grew.slot, cachedSlot]
          have deposits : PinDrift.Internal.ExitsStay six.1 deposited := fun i v found =>
            ⟨v, processPendingDeposits_getElem? depositOk i v found, rfl, rfl⟩
          have consolidations : PinDrift.Internal.ExitsStay deposited consolidated :=
            PinDrift.Internal.ExitsStay.of_data (congrArg (·.data)
              (processPendingConsolidations_fields consolidatedOk).1)
          -- The builder payments keep the validators.
          have payments : PinDrift.Internal.ExitsStay consolidated paid :=
            PinDrift.Internal.ExitsStay.of_data (congrArg (·.data) paidValidators)
          have updates : PinDrift.Internal.ExitsStay paid updated := fun i v found => by
            obtain ⟨balance, owned⟩ := processEffectiveBalanceUpdates_owned updatedOk found
            obtain ⟨_, read, -⟩ :=
              processEffectiveBalanceUpdates_effectiveBalance_eq updatedOk found owned
            exact ⟨_, read, rfl, rfl⟩
          have upgraded : PinDrift.Internal.ExitsStay updated w.state :=
            PinDrift.Internal.ExitsStay.of_data
            ((processUpgrades_validators_of_electra (s := ⟨u.fork, advanced⟩) electraU
              (.inl beforePq) upgrades).trans
                (congrArg (·.data) validatorsEq))
          have crossed : (getCurrentEpoch u.state).toNat < (getCurrentEpoch w.state).toNat := by
            rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat,
              (processUpgrades_slot upgrades).trans nextSlot,
              nextSlot_epoch_of_boundary nextNat nextMod]
            omega
          exact ⟨cachedKept.trans grew.kept, grew.size.trans cachedSize, same,
            deposits.trans (consolidations.trans (payments.trans (updates.trans upgraded))),
            crossed⟩
      · rw [List.mem_singleton.mp last] at source
        cases source

/-- Each deposit event in a slot replay keeps lifecycle and withdrawability from the run's start. -/
theorem Run.events_kept {x y : ForkedBeaconState preset}
    -- The run starts at a state with the state invariant.
    (holds : Invariant x.state)
    -- A run goes from `x` to `y`.
    (tail : Run config checks x y)
    -- The run starts at or after Electra.
    (electra : .pectra ≤ x.fork)
    -- A slot step goes from `u` to `w`.
    {u w : ForkedBeaconState preset} (ok : advanceSlotAcross config checks u = .ok w)
    -- That slot step is a step of the run.
    (contained : tail.Contains (Step.slot ok)) (beforePq : w.fork < .pq)
    {events : List (BalanceEvent preset)}
    -- The replay of the slot step records the balance events `events`.
    (replayed : (Step.slot ok : Step config checks u w).balanceEvents = .ok events) :
    -- Take each deposit event of `events`.
    ∀ e ∈ events, e.source = .deposits →
      -- The event's start keeps each validator of the run's start, with its set epochs.
      RegistryLifecycle x.state e.before.state ∧
      -- A set exit's withdrawable epoch at the run's start never falls, and moves only if slashed.
      WithdrawableKept x.state e.before.state ∧
      -- The epoch at the event's start is before the epoch at the run's end.
      getCurrentEpoch e.before.state < getCurrentEpoch y.state ∧
      -- The registry at the event's start has the same size as the one at the slot step's start.
      e.before.state.validators.data.size = u.state.validators.data.size ∧
      -- A slashed key at the slot step's start is slashed at the event's start.
      SlashedPersistence u.state e.before.state ∧
      -- The event starts in the epoch of the slot step's start.
      getCurrentEpoch e.before.state = getCurrentEpoch u.state := by
  intro e member source
  obtain ⟨pre, post, rfl⟩ := Run.contains_split tail (Step.slot ok) contained
  have electraU : .pectra ≤ u.fork := Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
  -- The steps of the run before the slot keep the registry.
  have run : RegistryKept x.state u.state :=
    Run.registryKept holds pre
      (.inl (Nat.lt_of_le_of_lt (Step.slot ok).chainStep.fork_le beforePq))
  -- A slot step records a deposit event only for the pending deposits of its epoch pass.
  -- So the event starts at the input of that pass.
  -- That input is the state after the first six stages of the epoch.
  -- They are justification, inactivity, rewards, registry updates, slashings and the eth1 reset.
  -- Each of those stages keeps the registry.
  obtain ⟨kept, size, same, -, crossed⟩ :=
    PinDrift.Internal.Step.deposit_input ok electraU beforePq replayed e member source
  -- The slot ends in a later epoch, and the rest of the run does not go back.
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
  have total := run.trans kept
  refine ⟨total.life, total.withdrawable, ?_, size, kept.slashed, same⟩
  rw [same]
  exact UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le crossed later)

end PinDrift.Internal

end

end EthLib.Consensus.Models.Network
