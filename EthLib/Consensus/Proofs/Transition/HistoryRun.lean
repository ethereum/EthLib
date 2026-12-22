module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.RegistryWrites
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.SlashingsHistory
import EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock

/-!
# Proofs: historical roots and summaries along a run

Along every run, both historical lists only grow, and from Capella historical roots never change.

Both lists together grow by one entry per completed span of epochs.

Each added entry commits to the state that the slot step completing its span reaches.

Within the circular-buffer window, each state and block root is kept or set by one slot step.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The number of epochs in a span, `floor(SLOTS_PER_HISTORICAL_ROOT / SLOTS_PER_EPOCH)`. -/
def spanEpochs (preset : Preset) : Nat :=
  (preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH).toNat

/-- The number of historical summaries held by a state, or zero before Capella. -/
def historicalSummariesCount (x : ForkedBeaconState preset) : Nat :=
  if capella : .shapella ≤ x.fork then
    (x.state.historicalSummaries capella).data.size
  else 0

/-- The total number of historical entries held by a state across roots and summaries. -/
def historyCount (x : ForkedBeaconState preset) : Nat :=
  x.state.historicalRoots.data.size + historicalSummariesCount x

/-- The second state has the block roots, state roots and slot of the first. -/
private def RootsSlotKept (s t : BeaconState preset fork) : Prop :=
  t.blockRoots = s.blockRoots ∧ t.stateRoots = s.stateRoots ∧ t.slot = s.slot

namespace RootsSlotKept

variable {s t u : BeaconState preset fork}

/-- Reflexivity of the roots-and-slot preservation relation. -/
private theorem refl (s : BeaconState preset fork) : RootsSlotKept s s := ⟨rfl, rfl, rfl⟩

/-- Transitivity of the roots-and-slot preservation relation. -/
private theorem trans (one : RootsSlotKept s t) (two : RootsSlotKept t u) : RootsSlotKept s u :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩

/-- Writing a validator entry keeps roots and slot. -/
private theorem setValidatorAt {p : Nat} {v : Validator}
    (ok : s.setValidatorAt p v = .ok t) : RootsSlotKept s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  exact ⟨rfl, rfl, rfl⟩

/-- Setting a validator keeps roots and slot. -/
private theorem setValidator {i : ValidatorIndex} {v : Validator}
    (ok : s.setValidator i v = .ok t) : RootsSlotKept s t :=
  setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

/-- Setting a balance keeps roots and slot. -/
private theorem setBalance {i : ValidatorIndex} {b : Gwei}
    (ok : s.setBalance i b = .ok t) : RootsSlotKept s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  exact ⟨rfl, rfl, rfl⟩

/-- Increasing a balance keeps roots and slot. -/
private theorem increase {i : ValidatorIndex} {d : Gwei}
    (ok : increaseBalance s i d = .ok t) : RootsSlotKept s t := by
  obtain ⟨_, set⟩ := increaseBalance_ok ok
  exact setBalance set

/-- Decreasing a balance keeps roots and slot. -/
private theorem decrease {i : ValidatorIndex} {d : Gwei}
    (ok : decreaseBalance s i d = .ok t) : RootsSlotKept s t := by
  obtain ⟨_, set⟩ := decreaseBalance_ok ok
  exact setBalance set

/-- Initiating a validator exit keeps roots and slot. -/
private theorem exit {i : ValidatorIndex}
    (ok : initiateValidatorExit config s i = .ok t) : RootsSlotKept s t := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · exact refl _
  refine trans ?_ (setValidator set)
  unfold exitEpochAndUpdateChurnAtFork at queue
  split at queue
  · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
    exact ⟨rfl, rfl, rfl⟩
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
    obtain ⟨_, _, rfl, _⟩ := queue
    exact refl _

/-- Adding a validator keeps roots and slot. -/
private theorem addValidator {k : BLSPubkey} {c : Bytes32} {a : Gwei}
    (ok : addValidatorToRegistry s k c a = .ok t) : RootsSlotKept s t := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
  exact ⟨rfl, rfl, rfl⟩

/-- Epoch frame laws for roots-and-slot preservation. -/
private theorem epochFrameLaws : EpochFrameLaws (@RootsSlotKept preset fork) where
  refl := refl
  trans one two := one.trans two
  setValidatorAt set _ _ _ _ _ := setValidatorAt set
  increaseBalance := increase
  decreaseBalance := decrease
  initiateValidatorExit := exit
  addValidatorToRegistry added _ := addValidator added
  eth1DataVotes _ _ := ⟨rfl, rfl, rfl⟩
  inactivityScores _ _ := ⟨rfl, rfl, rfl⟩
  slashings _ _ := ⟨rfl, rfl, rfl⟩
  randaoMixes _ _ := ⟨rfl, rfl, rfl⟩
  historicalRoots _ _ := ⟨rfl, rfl, rfl⟩
  historicalSummaries _ _ := ⟨rfl, rfl, rfl⟩
  participationRecords _ := ⟨rfl, rfl, rfl⟩
  pendingDeposits _ _ _ := ⟨rfl, rfl, rfl⟩
  pendingConsolidations _ _ := ⟨rfl, rfl, rfl⟩
  syncCommittees _ _ _ := ⟨rfl, rfl, rfl⟩
  proposerLookahead _ _ := ⟨rfl, rfl, rfl⟩
  ptcWindow _ _ := ⟨rfl, rfl, rfl⟩

/-- Applying a pending deposit keeps roots and slot. -/
private theorem pendingDeposit {d : PendingDeposit}
    (ok : applyPendingDeposit config checks s d = .ok t) : RootsSlotKept s t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact refl _
  · exact increase raised
  · exact addValidator added

/-- Every epoch stage keeps block roots, state roots and slot. -/
private theorem epochStage {k : EpochStage} (ok : EpochStage.action config checks k s = .ok t) :
    RootsSlotKept s t := by
  by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation ∧
      k ≠ .pendingDeposits
  · exact epochFrameLaws.toEpochStepLaws.epochEdge ordinary ok
  have edge := EpochStage.action_cases.mp ok
  cases k
  case justification =>
    rw [processJustificationAndFinalization_eq edge]
    exact ⟨rfl, rfl, rfl⟩
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact ⟨rfl, rfl, rfl⟩
    · exact edge ▸ refl _
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · cases edge
      exact ⟨rfl, rfl, rfl⟩
    · simp only [processParticipationRecordUpdates] at edge
      cases edge
      exact ⟨rfl, rfl, rfl⟩
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits_of RootsSlotKept refl (fun one two => one.trans two)
        (fun ok => pendingDeposit ok) (fun _ _ _ => ⟨rfl, rfl, rfl⟩) edge
    · exact edge ▸ refl _
  all_goals simp at ordinary

end RootsSlotKept

/-- The second state also has both historical lists of the first. -/
private def HistoryKept (s t : BeaconState preset fork) : Prop :=
  RootsSlotKept s t ∧ t.historicalRoots = s.historicalRoots ∧
    t.historicalSummaries = s.historicalSummaries

namespace HistoryKept

variable {s t u : BeaconState preset fork}

/-- Reflexivity of full history preservation. -/
private theorem refl (s : BeaconState preset fork) : HistoryKept s s := ⟨.refl s, rfl, rfl⟩

/-- Transitivity of full history preservation. -/
private theorem trans (one : HistoryKept s t) (two : HistoryKept t u) : HistoryKept s u :=
  ⟨one.1.trans two.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩

/-- Setting a validator keeps roots, slot and both historical lists. -/
private theorem setValidator {i : ValidatorIndex} {v : Validator}
    (ok : s.setValidator i v = .ok t) : HistoryKept s t := by
  rw [setValidator_eq_setValidatorAt] at ok
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Setting a balance keeps roots, slot and both historical lists. -/
private theorem setBalance {i : ValidatorIndex} {b : Gwei}
    (ok : s.setBalance i b = .ok t) : HistoryKept s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Queueing excess active balance keeps roots, slot and both historical lists. -/
private theorem excess {electra : .pectra ≤ fork} {i : ValidatorIndex}
    (ok : queueExcessActiveBalance s electra i = .ok t) : HistoryKept s t := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

end HistoryKept

/-- The historical roots of a state, then its historical summaries, as one list. -/
private def history (x : ForkedBeaconState preset) : List (Root ⊕ HistoricalSummary) :=
  x.state.historicalRoots.data.toList.map .inl ++
    if capella : .shapella ≤ x.fork then
      (x.state.historicalSummaries capella).data.toList.map .inr
    else []

/-- The entry commits to the block roots and state roots of the state, as a batch or a summary. -/
private def EntryCommits (x : ForkedBeaconState preset) : Root ⊕ HistoricalSummary → Prop
  | .inl root =>
    SszType.hashTreeRoot
      { blockRoots := x.state.blockRoots, stateRoots := x.state.stateRoots :
        HistoricalBatch preset } = .ok root
  | .inr entry =>
    SszType.hashTreeRoot x.state.blockRoots = .ok entry.blockSummaryRoot ∧
      SszType.hashTreeRoot x.state.stateRoots = .ok entry.stateSummaryRoot

/-- Two states at non-decreasing forks have the same history, roots and slot. -/
private def HistoryCarried {f h : Base.Fork} (s : BeaconState preset f)
    (t : BeaconState preset h) : Prop :=
  f ≤ h ∧ history { fork := h, state := t } = history { fork := f, state := s } ∧
    t.historicalRoots = s.historicalRoots ∧
    t.blockRoots = s.blockRoots ∧ t.stateRoots = s.stateRoots ∧ t.slot = s.slot

/-- A same-fork full preservation step carries history across forks. -/
private theorem HistoryKept.carry {s t : BeaconState preset fork} (full : HistoryKept s t) :
    HistoryCarried s t := by
  refine ⟨Nat.le_refl _, ?_, full.2.1, full.1⟩
  simp only [history, full.2.1, full.2.2]

/-- Transitivity of cross-fork history preservation. -/
private theorem HistoryCarried.trans {f g h : Base.Fork}
    {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : HistoryCarried s t) (two : HistoryCarried t u) :
    HistoryCarried s u :=
  ⟨Nat.le_trans one.1 two.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    two.2.2.2.1.trans one.2.2.2.1, two.2.2.2.2.1.trans one.2.2.2.2.1,
    two.2.2.2.2.2.trans one.2.2.2.2.2⟩

/-- Every fork upgrade keeps the history, block roots, state roots and slot. -/
private theorem upgradeNext_historyCarried {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) : HistoryCarried pre.state post.val.state := by
  refine ⟨Nat.le_of_lt post.property, ?_⟩
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case phase0 =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨_, folded, _, rfl⟩ := upgradeToAltair_ok upgraded
    have kept := (foldlM_ok_rel HistoryKept HistoryKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        obtain ⟨_, rfl, -⟩ := translateAttestation_spec ok
        exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩) folded).carry.2
    exact ⟨kept.1.trans rfl, kept.2.1.trans rfl, kept.2.2.1.trans rfl, kept.2.2.2.1.trans rfl,
      kept.2.2.2.2.trans rfl⟩
  case altair => subst ok; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case bellatrix => subst ok; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case shapella => subst ok; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case dencun =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, -, _, -, _, -, _, -, _, queuedOk, compounded⟩ := upgraded
    have two := foldlM_ok_rel HistoryKept HistoryKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
        · exact HistoryKept.refl _
        · exact HistoryKept.excess queueOk) compounded
    have one := foldlM_ok_rel HistoryKept HistoryKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
          Except.ok.injEq] at ok
        obtain ⟨_, _, _, -, _, -, _, set₁, _, set₂, rfl⟩ := ok
        exact (HistoryKept.setBalance set₁).trans ((HistoryKept.setValidator set₂).trans
          ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩))
      queuedOk
    have kept := (one.trans two).carry.2
    exact ⟨kept.1.trans rfl, kept.2.1.trans rfl, kept.2.2.1.trans rfl, kept.2.2.2.1.trans rfl,
      kept.2.2.2.2.trans rfl⟩
  case pectra =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, -, rfl⟩ := upgraded
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case fusaka =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    unfold upgradeToGloas at upgraded
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨_, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨_, _, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- An epoch keeps roots and slot, and adds one entry when the next epoch starts a span. -/
private theorem processEpoch_history {s t : BeaconState preset fork}
    (ok : processEpoch config checks s = .ok t) :
    RootsSlotKept s t ∧ (.shapella ≤ fork → t.historicalRoots = s.historicalRoots) ∧
      if ((getCurrentEpoch s).toNat + 1) % spanEpochs preset = 0 then
        ∃ e, history { fork, state := t } = history { fork, state := s } ++ [e] ∧
          EntryCommits { fork, state := t } e
      else history { fork, state := t } = history { fork, state := s } := by
  have whole : RootsSlotKept s t :=
    (processEpoch_trace ok).transport RootsSlotKept .refl (fun a b => a.trans b)
    (fun _ _ _ _ ok => .epochStage ok)
  obtain ⟨before, mid, head, historyOk, tail⟩ := processEpoch_cut .history ok
  have one : HistoryKept s before := head.transport HistoryKept .refl (fun a b => a.trans b)
    fun stage member _ _ ok => by
      refine ⟨.epochStage ok, ?_⟩
      by_cases reset : stage = .slashingsReset
      · subst reset
        obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq (EpochStage.action_cases.mp ok)
        exact ⟨rfl, rfl⟩
      · exact ((EpochStage.action_cases.mp ok).slashingsHistory
          ⟨reset, ne_of_mem_of_not_mem member (by decide)⟩).2
  have two : HistoryKept mid t := tail.transport HistoryKept .refl (fun a b => a.trans b)
    fun stage member _ _ ok => ⟨.epochStage ok, ((EpochStage.action_cases.mp ok).slashingsHistory
      ⟨ne_of_mem_of_not_mem member (by decide), ne_of_mem_of_not_mem member (by decide)⟩).2⟩
  have epoch : getCurrentEpoch before = getCurrentEpoch s := by
    simp only [getCurrentEpoch, one.1.2.2]
  have last : RootsSlotKept before t := (RootsSlotKept.epochStage historyOk).trans two.1
  have edge := EpochStage.action_cases.mp historyOk
  simp only [EpochStage.Edge] at edge
  rw [two.carry.2.1, ← one.carry.2.1, ← epoch]
  split at edge
  · rename_i capella
    obtain ⟨_, -, kept⟩ := processHistoricalSummariesUpdate_eq edge
    refine ⟨whole, fun _ => ?_, ?_⟩
    · rw [two.2.1, ← one.2.1]
      split at kept
      · obtain ⟨_, _, _, _, _, same⟩ := kept
        exact congrArg (fun s => s.historicalRoots) same
      · rw [kept]
    · change if _ % spanEpochs preset = 0 then _ else _ at kept
      split at kept
      · rename_i at_
        rw [ite_eq_left at_]
        obtain ⟨blocks, states, blocksOk, statesOk, pushed, same⟩ := kept
        refine ⟨.inr { blockSummaryRoot := blocks, stateSummaryRoot := states }, ?_, ?_⟩
        · have roots := congrArg (fun s => s.historicalRoots) same
          dsimp only at roots
          simp only [history, capella, ↓reduceDIte, pushed, roots, Array.toList_push,
            List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        · simp only [EntryCommits]
          rw [last.1, last.2.1]
          exact ⟨blocksOk, statesOk⟩
      · rename_i off
        rw [ite_eq_right off, kept]
  · rename_i early
    obtain ⟨_, -, kept⟩ := processHistoricalRootsUpdate_eq (Nat.lt_of_not_le early) edge
    refine ⟨whole, fun capella => absurd capella early, ?_⟩
    change if _ % spanEpochs preset = 0 then _ else _ at kept
    split at kept
    · rename_i at_
      rw [ite_eq_left at_]
      obtain ⟨root, rootOk, pushed, -⟩ := kept
      refine ⟨.inl root, ?_, ?_⟩
      · simp only [history, early, ↓reduceDIte, pushed, Array.toList_push,
          List.map_append, List.map_cons, List.map_nil, List.append_nil]
      · simp only [EntryCommits]
        rw [last.1, last.2.1]
        exact rootOk
    · rename_i off
      rw [ite_eq_right off, kept]

/-- The number of spans completed before the epoch of a state. -/
private def spanCount (x : ForkedBeaconState preset) : Nat :=
  (getCurrentEpoch x.state).toNat / spanEpochs preset

/-- A slot step adds one entry when it completes a span, and else none. -/
private theorem advanceSlotAcross_history
    -- The states before and after the slot step across upgrades.
    {x y : ForkedBeaconState preset}
    -- The slot step succeeds.
    (ok : advanceSlotAcross config checks x = .ok y) :
    -- The fork does not go backwards.
    x.fork ≤ y.fork ∧
      -- From Capella, historical roots are unchanged.
      (.shapella ≤ x.fork → y.state.historicalRoots = x.state.historicalRoots) ∧
      -- Either no span ends and history is unchanged, or one committing entry is added.
      (spanCount y = spanCount x ∧ history y = history x ∨
        spanCount y = spanCount x + 1 ∧
          y.state.slot.toNat = preset.SLOTS_PER_EPOCH.toNat * (spanEpochs preset * spanCount y) ∧
          ∃ e, history y = history x ++ [e] ∧ EntryCommits y e) := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  have up : HistoryCarried advanced y.state :=
    processUpgrades_induction (forked := { fork := x.fork, state := advanced })
      (property := fun post => HistoryCarried advanced post.state)
      (fun before ok => before.trans (upgradeNext_historyCarried ok))
      (HistoryKept.refl advanced).carry upgrades
  obtain ⟨forward, sameHist, sameRoots, blocks, states, slots⟩ := up
  have rooted : ∀ e, EntryCommits { fork := x.fork, state := advanced } e → EntryCommits y e := by
    intro e held
    cases e <;> simpa only [EntryCommits, blocks, states] using held
  have spansEq : spanCount y = spanCount { fork := x.fork, state := advanced } := by
    simp only [spanCount, getCurrentEpoch, slots]
  have histEq : history y = history { fork := x.fork, state := advanced } := sameHist
  rw [spansEq, histEq, sameRoots, slots]
  refine ⟨forward, ?_⟩
  obtain ⟨run, rfl⟩ := advanceSlot_steps slotOk
  have next := run.next_toNat
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedHist : history { fork := x.fork, state := run.cached } = history x := by
    rw [cachedEq]; rfl
  have cachedRoots : run.cached.historicalRoots = x.state.historicalRoots := by rw [cachedEq]
  have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch x.state := by rw [cachedEq]; rfl
  have epochX : (getCurrentEpoch x.state).toNat =
      x.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := UInt64.toNat_div ..
  have epochY : (getCurrentEpoch run.result).toNat =
      run.next.toNat / preset.SLOTS_PER_EPOCH.toNat := UInt64.toNat_div ..
  have resultHist :
      history { fork := x.fork, state := run.result } =
        history { fork := x.fork, state := run.epoched } := rfl
  rw [resultHist]
  obtain ⟨starts, ok⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · have divides : preset.SLOTS_PER_EPOCH.toNat ∣ x.state.slot.toNat + 1 := by
      have zero := congrArg UInt64.toNat starts
      rw [UInt64.toNat_mod, next] at zero
      exact Nat.dvd_of_mod_eq_zero zero
    have epochs : (getCurrentEpoch run.result).toNat = (getCurrentEpoch x.state).toNat + 1 := by
      rw [epochY, epochX, next, Nat.succ_div_of_dvd divides]
    obtain ⟨-, frozen, entry⟩ := processEpoch_history ok
    refine ⟨fun capella => (frozen capella).trans cachedRoots, ?_⟩
    rw [cachedEpoch, cachedHist] at entry
    split at entry
    · rename_i boundary
      have moved : spanCount { fork := x.fork, state := run.result } = spanCount x + 1 := by
        simp only [spanCount]
        rw [epochs, Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero boundary)]
      obtain ⟨e, added, held⟩ := entry
      refine .inr ⟨moved, ?_, e, added, rooted e held⟩
      have whole : spanEpochs preset * spanCount { fork := x.fork, state := run.result } =
          (getCurrentEpoch run.result).toNat := by
        simp only [spanCount]
        rw [epochs]
        exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero boundary)
      rw [whole, epochY, next]
      exact (Nat.mul_div_cancel' divides).symm
    · rename_i off
      refine .inl ⟨?_, entry⟩
      simp only [spanCount]
      rw [epochs, Nat.succ_div_of_not_dvd (fun d => off (Nat.mod_eq_zero_of_dvd d))]
  · refine ⟨fun _ => by rw [← cachedRoots, ← same], .inl ⟨?_, by rw [same, cachedHist]⟩⟩
    simp only [spanCount]
    rw [epochY, epochX, next]
    by_cases none : preset.SLOTS_PER_EPOCH.toNat = 0
    · simp only [none, Nat.div_zero]
    · rw [Nat.succ_div_of_not_dvd]
      intro d
      apply inside
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, next]
      exact Nat.mod_eq_zero_of_dvd d

/-- A slot step of the run completes span `n`, and the entry commits to the state it reaches. -/
private def AddedAtSlot {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (n : Nat) (e : Root ⊕ HistoricalSummary) : Prop :=
  ∃ (x y : ForkedBeaconState preset) (ok : advanceSlotAcross config checks x = .ok y),
    run.Contains (.slot ok) ∧
      y.state.slot.toNat = preset.SLOTS_PER_EPOCH.toNat * (spanEpochs preset * n) ∧ EntryCommits y e

/-- Combined induction for history growth, span count and entry provenance along a run. -/
private theorem run_history {first last : ForkedBeaconState preset}
    (run : Run config checks first last) :
    first.fork ≤ last.fork ∧
      (.shapella ≤ first.fork → last.state.historicalRoots = first.state.historicalRoots) ∧
      ∃ es, history last = history first ++ es ∧ spanCount last = spanCount first + es.length ∧
        ∀ i e, es[i]? = some e → AddedAtSlot run (spanCount first + i + 1) e := by
  induction run with
  | nil => exact ⟨Nat.le_refl _, fun _ => rfl, [], by simp, rfl, by simp⟩
  | snoc pre step ih =>
    obtain ⟨forward, frozen, es, listed, counted, made⟩ := ih
    have old :
        ∀ i e, es[i]? = some e → AddedAtSlot (pre.snoc step) (spanCount first + i + 1) e := by
      intro i e found
      obtain ⟨x, y, ok, inRun, rest⟩ := made i e found
      exact ⟨x, y, ok, .earlier inRun _, rest⟩
    cases step with
    | slot ok =>
      obtain ⟨more, kept, ⟨same, none⟩ | ⟨moved, starts, e, added, rooted⟩⟩ :=
        advanceSlotAcross_history ok
      · exact ⟨Nat.le_trans forward more,
          fun capella => (kept (Nat.le_trans capella forward)).trans (frozen capella),
          es, none.trans listed, same.trans counted, old⟩
      · refine ⟨Nat.le_trans forward more,
          fun capella => (kept (Nat.le_trans capella forward)).trans (frozen capella),
          es ++ [e], by rw [added, listed, List.append_assoc],
          by rw [moved, counted, List.length_append]; rfl, fun i e' found => ?_⟩
        rcases Nat.lt_or_ge i es.length with inside | outside
        · rw [List.getElem?_append_left inside] at found
          exact old i e' found
        · rw [List.getElem?_append_right outside] at found
          obtain ⟨at_, same⟩ : i - es.length = 0 ∧ e = e' := by
            cases shift : i - es.length with
            | zero => rw [shift] at found; exact ⟨rfl, by simpa using found⟩
            | succ n => rw [shift] at found; simp at found
          subst same
          refine ⟨_, _, ok, .last pre _, ?_, rooted⟩
          rw [starts, moved, counted, show i = es.length by omega]
    | @block fork before after engine signed due ok =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
      have kept := processBlock_blockKept blockRun.processedOk
      have slot := (frame_processBlock blockRun.processedOk).slot
      have result : blockRun.processed = blockRun.result := rfl
      rw [result, ← same] at kept slot
      have histSame : history { fork, state := after } = history { fork, state := before } := by
        simp only [history, kept.roots, kept.summaries]
      have spansSame :
          spanCount { fork, state := after } = spanCount { fork, state := before } := by
        simp only [spanCount, getCurrentEpoch, slot]
      exact ⟨forward, fun capella => kept.roots.trans (frozen capella), es,
        histSame.trans listed, spansSame.trans counted, old⟩

/-- Projecting the left entries recovers historical roots. -/
private theorem history_roots (x : ForkedBeaconState preset) :
    (history x).filterMap Sum.getLeft? = x.state.historicalRoots.data.toList := by
  unfold history
  split <;> simp [List.filterMap_append, List.filterMap_map, Function.comp_def]

/-- Projecting the right entries from Capella recovers historical summaries. -/
private theorem history_summaries (x : ForkedBeaconState preset) (capella : .shapella ≤ x.fork) :
    (history x).filterMap Sum.getRight? = (x.state.historicalSummaries capella).data.toList := by
  simp [history, capella, List.filterMap_append, List.filterMap_map, Function.comp_def]

/-- The combined history list length equals the combined entry count. -/
private theorem history_length (x : ForkedBeaconState preset) :
    (history x).length = historyCount x := by
  unfold history historyCount historicalSummariesCount
  split <;> simp

/-- Shifting a span index by an initial offset preserves the closed-form slot equation. -/
private theorem slot_shift (p k a b c d : Nat) (same : a = c - d) (le : d ≤ c) :
    p * (k * (b + a + 1)) + p * (k * d) = p * (k * (b + c + 1)) := by
  rw [← Nat.mul_add, ← Nat.mul_add]
  congr 2
  omega

/-- Along every run, the historical roots of the first state stay as a prefix. -/
theorem Run.historicalRoots_prefix
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- A run of slot steps and block steps from `first` to `last`.
    (run : Run config checks first last) :
    -- The historical roots of `first` are a prefix of those of `last`.
    first.state.historicalRoots.data.toList <+: last.state.historicalRoots.data.toList := by
  obtain ⟨-, -, _, listed, -, -⟩ := run_history run
  rw [← history_roots, ← history_roots, listed, List.filterMap_append]
  exact List.prefix_append _ _

/-- From Capella, the historical roots never change along any run. -/
theorem Run.historicalRoots_eq_of_capella
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The run starts at Capella or later.
    (capella : .shapella ≤ first.fork)
    -- A run of slot steps and block steps from `first` to `last`.
    (run : Run config checks first last) :
    -- The historical roots are unchanged.
    last.state.historicalRoots = first.state.historicalRoots :=
  (run_history run).2.1 capella

/-- Along every run from Capella, the historical summaries of the first state stay as a prefix. -/
theorem Run.historicalSummaries_prefix
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The first state is at Capella or later.
    (capella : .shapella ≤ first.fork)
    -- A run of slot steps and block steps from `first` to `last`.
    (run : Run config checks first last) :
    -- The historical summaries of `first` are a prefix of those of `last`.
    (first.state.historicalSummaries capella).data.toList <+:
      (last.state.historicalSummaries
        (Nat.le_trans capella (fork_le_of_chainSteps run.chainSteps))).data.toList := by
  obtain ⟨-, -, _, listed, -, -⟩ := run_history run
  rw [← history_summaries _ capella, ← history_summaries _, listed,
    List.filterMap_append]
  exact List.prefix_append _ _

/-- Both historical lists together grow by the number of spans that the run completes. -/
theorem Run.historyCount_add
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- A run of slot steps and block steps from `first` to `last`.
    (run : Run config checks first last) :
    -- The combined entry count grows by the difference in completed spans.
    historyCount last + (getCurrentEpoch first.state).toNat / spanEpochs preset =
      historyCount first + (getCurrentEpoch last.state).toNat / spanEpochs preset := by
  obtain ⟨-, -, es, listed, counted, -⟩ := run_history run
  have total := congrArg List.length listed
  rw [List.length_append, history_length, history_length] at total
  simp only [spanCount] at counted
  omega

/-- Each historical root that a run adds commits to the state the step ending its span reaches. -/
theorem Run.historicalRoots_added
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- A run of slot steps and block steps from `first` to `last`.
    (run : Run config checks first last)
    -- The position and root in the ending state's historical roots.
    {i : Nat} {root : Root}
    -- That entry is present in the ending state.
    (found : last.state.historicalRoots.data[i]? = some root)
    -- That position is past the historical roots of the starting state.
    (added : first.state.historicalRoots.data.size ≤ i) :
    -- Some slot step of the run reaches the first slot after the span of that root.
    ∃ (x y : ForkedBeaconState preset) (ok : advanceSlotAcross config checks x = .ok y),
      -- The slot step occurs in the run.
      run.Contains (.slot ok) ∧
      -- The slot that step reaches follows from the entry's position.
      y.state.slot.toNat + preset.SLOTS_PER_EPOCH.toNat *
          (spanEpochs preset * first.state.historicalRoots.data.size) =
        preset.SLOTS_PER_EPOCH.toNat *
          (spanEpochs preset *
            ((getCurrentEpoch first.state).toNat / spanEpochs preset + i + 1)) ∧
      -- The entry is the hash tree root of the block roots and state roots that step reaches.
      SszType.hashTreeRoot
        { blockRoots := y.state.blockRoots, stateRoots := y.state.stateRoots :
          HistoricalBatch preset } = .ok root := by
  obtain ⟨-, frozen, es, listed, -, made⟩ := run_history run
  have inside : i < last.state.historicalRoots.data.size :=
    (Array.getElem?_eq_some_iff.mp found).1
  have before : ¬ Base.Fork.shapella ≤ first.fork := fun capella => by
    rw [frozen capella] at inside
    omega
  have length : (history first).length = first.state.historicalRoots.data.size := by
    rw [history_length, historyCount, historicalSummariesCount, dite_eq_right before]
    rfl
  have read : (history last)[i]? = some (.inl root) := by
    unfold history
    rw [List.getElem?_append_left (by simpa using inside)]
    simp [found]
  rw [listed, List.getElem?_append_right (by omega)] at read
  obtain ⟨x, y, ok, inRun, slot, rooted⟩ := made _ _ read
  refine ⟨x, y, ok, inRun, ?_, rooted⟩
  rw [slot]
  exact slot_shift _ _ _ _ _ _ (by rw [length]) added

/-- Each historical summary a run adds commits to the state the step ending its span reaches. -/
theorem Run.historicalSummaries_added
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The ending state is at Capella or later.
    (capella : .shapella ≤ last.fork)
    -- A run of slot steps and block steps from `first` to `last`.
    (run : Run config checks first last)
    -- The position and summary in the ending state's historical summaries.
    {i : Nat} {entry : HistoricalSummary}
    -- That summary is present in the ending state.
    (found : (last.state.historicalSummaries capella).data[i]? = some entry)
    -- That position is past the historical summaries of the starting state.
    (added : historicalSummariesCount first ≤ i) :
    -- Some slot step of the run reaches the first slot after the span of that summary.
    ∃ (x y : ForkedBeaconState preset) (ok : advanceSlotAcross config checks x = .ok y),
      -- The slot step occurs in the run.
      run.Contains (.slot ok) ∧
      -- The slot that step reaches follows from the entry's position.
      y.state.slot.toNat + preset.SLOTS_PER_EPOCH.toNat *
          (spanEpochs preset * historyCount first) =
        preset.SLOTS_PER_EPOCH.toNat *
          (spanEpochs preset *
            ((getCurrentEpoch first.state).toNat / spanEpochs preset +
              last.state.historicalRoots.data.size + i + 1)) ∧
      -- Its block summary root is the hash tree root of the block roots that step reaches.
      SszType.hashTreeRoot y.state.blockRoots = .ok entry.blockSummaryRoot ∧
      -- Its state summary root is the hash tree root of the state roots that step reaches.
      SszType.hashTreeRoot y.state.stateRoots = .ok entry.stateSummaryRoot := by
  obtain ⟨-, -, es, listed, -, made⟩ := run_history run
  have read : (history last)[last.state.historicalRoots.data.size + i]? = some (.inr entry) := by
    simp only [history, capella, ↓reduceDIte]
    rw [List.getElem?_append_right (by simp)]
    simp [found]
  have grown : first.state.historicalRoots.data.size ≤ last.state.historicalRoots.data.size := by
    simpa using (run.historicalRoots_prefix).length_le
  have length := history_length first
  rw [listed, List.getElem?_append_right (by unfold historyCount at length; omega)] at read
  obtain ⟨x, y, ok, inRun, slot, rooted⟩ := made _ _ read
  refine ⟨x, y, ok, inRun, ?_, rooted⟩
  rw [slot, Nat.add_assoc (_ / _)]
  exact slot_shift _ _ _ _ _ _ (by rw [length]) (by unfold historyCount; omega)


/-! ## State roots and block roots along a run -/

namespace RootsSlotKept

variable {s t : BeaconState preset fork}

/-- Registry-only writes keep block roots, state roots and slot. -/
private theorem of_writes (step : WritesRegistry s t) : RootsSlotKept s t :=
  step.keeps fun _ _ => ⟨rfl, rfl, rfl⟩

/-- Folding a step that keeps roots and slot keeps them across the list. -/
private theorem foldlM {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (keeps : ∀ a x b, step a x = .ok b → RootsSlotKept a b) {items : List α}
    (ok : items.foldlM step s = .ok t) : RootsSlotKept s t :=
  foldlM_ok_rel RootsSlotKept refl (fun one two => one.trans two) keeps ok

/-- Processing a builder deposit request keeps roots and slot. -/
private theorem processBuilderDepositRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (ok : Consensus.processBuilderDepositRequest config checks s gloas request = .ok t) :
    RootsSlotKept s t := by
  obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
  exact ⟨rfl, rfl, rfl⟩

/-- Processing a builder exit request keeps roots and slot. -/
private theorem processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest}
    (ok : Consensus.processBuilderExitRequest config s gloas request = .ok t) :
    RootsSlotKept s t := by
  rcases processBuilderExitRequest_cases ok with rfl | ⟨_, _, _, _, _, exited⟩
  · exact refl _
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact ⟨rfl, rfl, rfl⟩

/-- Processing the parent execution payload keeps roots and slot. -/
private theorem processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : Consensus.processParentExecutionPayload config checks s gloas body = .ok t) :
    RootsSlotKept s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, exitsOk, -, rfl⟩
  · exact refl _
  · have first : RootsSlotKept s settled := by
      rw [settleParentPayment_eq settledOk]
      exact ⟨rfl, rfl, rfl⟩
    exact first.trans <|
      (of_writes <| (WritesRegistry.laws.foldlM
        (fun _ _ _ ok => writesRegistry_processDepositRequest ok) depositsOk).trans <|
        (WritesRegistry.laws.foldlM
          (fun _ _ _ ok => writesRegistry_processWithdrawalRequest ok) withdrawalsOk).trans <|
        WritesRegistry.laws.foldlM
          (fun _ _ _ ok => writesRegistry_processConsolidationRequest ok) consolidationsOk).trans <|
      (foldlM (fun _ _ _ ok => processBuilderDepositRequest ok) buildersOk).trans <|
      (foldlM (fun _ _ _ ok => processBuilderExitRequest ok) exitsOk).trans ⟨rfl, rfl, rfl⟩

/-- Applying expected withdrawals keeps roots and slot. -/
private theorem applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (ok : Consensus.applyExpectedWithdrawals s capella expected = .ok t) : RootsSlotKept s t := by
  apply applyExpectedWithdrawals_of_setters RootsSlotKept refl
    (fun one two => one.trans two) (fun step => by
      rw [applyWithdrawal_eq step]
      exact ⟨rfl, rfl, rfl⟩) (computed := ok)
  all_goals exact fun _ _ => ⟨rfl, rfl, rfl⟩

/-- Processing withdrawals keeps roots and slot. -/
private theorem processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (ok : Consensus.processWithdrawals s capella payload = .ok t) : RootsSlotKept s t :=
  processWithdrawals_of RootsSlotKept (refl _) (fun _ => applyExpectedWithdrawals) ok

/-- Processing a proposer slashing keeps roots and slot. -/
private theorem processProposerSlashing {slashing : ProposerSlashing}
    (ok : Consensus.processProposerSlashing config checks s slashing = .ok t) :
    RootsSlotKept s t :=
  of_writes (writesRegistry_slashValidator (slashValidator_of_processProposerSlashing ok))

/-- Slashing a single attester index keeps roots and slot. -/
private theorem slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (ok : Consensus.slashIfSlashable config step index = .ok next) :
    RootsSlotKept step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact run.result_of slashedAny (refl _) fun _ _ slashed =>
    of_writes (writesRegistry_slashValidator slashed)

/-- Processing an attester slashing keeps roots and slot. -/
private theorem processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (ok : Consensus.processAttesterSlashing config checks s slashing = .ok t) :
    RootsSlotKept s t := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_ok_invariant (fun step => RootsSlotKept s step.1)
    (fun _ _ _ before ok => before.trans (slashIfSlashable ok))
    (show RootsSlotKept s (s, false).1 from refl s) folded

/-- Processing an attestation keeps roots and slot. -/
private theorem processAttestation {attestation : Attestation preset fork} {parentSlot : Slot}
    (ok : Consensus.processAttestation config checks s parentSlot attestation = .ok t) :
    RootsSlotKept s t := by
  by_cases altair : Base.Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have last : RootsSlotKept run.raised run.result := by
      rw [run.result_writes]
      exact ⟨rfl, rfl, rfl⟩
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        RootsSlotKept s (setEpochParticipation s current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      exact ⟨rfl, rfl, rfl⟩
    exact (flags _ _).trans ((of_writes (writesRegistry_increaseBalance run.raisedOk)).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ := processAttestation_records (Nat.lt_of_not_le altair) ok
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    exact ⟨rfl, rfl, rfl⟩

/-- Processing a BLS-to-execution change keeps roots and slot. -/
private theorem processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (ok : Consensus.processBlsToExecutionChange config checks s signed = .ok t) :
    RootsSlotKept s t := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  exact of_writes (writesRegistry_setValidator run.nextOk)

/-- Processing block operations keeps roots and slot. -/
private theorem processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (ok : Consensus.processOperations config checks s body parentSlot = .ok t) :
    RootsSlotKept s t := by
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of RootsSlotKept refl (fun one two => one.trans two)
      (fun ok => of_writes (writesRegistry_processDeposit ok))
      (fun exited => of_writes
        (writesRegistry_initiateValidatorExit (processVoluntaryExit_initiates exited)))
      (fun ok => processBlsToExecutionChange ok)
      (fun ok => of_writes (writesRegistry_processExecutionRequests ok)) ok
  exact (foldlM (fun _ _ _ ok => processProposerSlashing ok) proposersOk).trans <|
    (foldlM (fun _ _ _ ok => processAttesterSlashing ok) slashingsOk).trans <|
    (foldlM (fun _ _ _ ok => processAttestation ok) attestedOk).trans rest

/-- Processing block execution keeps roots and slot. -/
private theorem processBlockExecution {body : BeaconBlockBody preset fork}
    {engine : ExecutionEngine preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : Consensus.processBlockExecution config checks engine s body bellatrix = .ok t) :
    RootsSlotKept s t :=
  processBlockExecution_of_writes RootsSlotKept (refl _) (fun one two => one.trans two)
    processWithdrawals (fun _ _ => ⟨rfl, rfl, rfl⟩) ok

/-- Processing a block keeps both circular root buffers and the slot. -/
private theorem processBlock {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork}
    (ok : Consensus.processBlock config checks engine s block = .ok t) : RootsSlotKept s t := by
  obtain ⟨run, rfl⟩ := processBlock_ok ok
  have head : RootsSlotKept s run.input.result :=
    OperationsInput.step_of RootsSlotKept refl (fun one two => one.trans two)
      (fun _ paid => processParentExecutionPayload paid)
      (fun headed => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact ⟨rfl, rfl, rfl⟩)
      (fun _ executed => processBlockExecution executed)
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact ⟨rfl, rfl, rfl⟩)
      (fun voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        rw [← rest]
        exact ⟨rfl, rfl, rfl⟩) (.of_run run.input)
  have tail : RootsSlotKept run.operated run.result :=
    run.syncedStep_of RootsSlotKept refl fun _ synced => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact refl _
  exact head.trans ((processOperations run.operatedOk).trans tail)

end RootsSlotKept

/-- Caching a slot writes the pre-state root at its slot position in `stateRoots`. -/
private theorem processSlot_stateRoots {state cached : BeaconState preset fork}
    (computed : processSlot state = .ok cached) :
    ∃ root, SszType.hashTreeRoot state = .ok root ∧
      writeCircular state.stateRoots.elements state.slot root = .ok cached.stateRoots.elements := by
  unfold processSlot at computed
  simp only [bind_ok_iff, liftSsz_ok, liftAccessor_ok] at computed
  obtain ⟨root, hashed, _, written, _, _, _, _, computed⟩ := computed
  have elements := writeCircularRooted_elements state.stateRoots state.slot root
  rw [written] at elements
  obtain ⟨_, rfl⟩ := processNextPayloadAvailability_ok computed
  exact ⟨root, hashed, elements.symm⟩

/-- A slot step across upgrades writes the pre-state root and the filled header root. -/
private theorem advanceSlotAcross_roots {x y : ForkedBeaconState preset}
    -- The slot step across upgrades succeeds.
    (ok : advanceSlotAcross config checks x = .ok y) :
    -- The slot advances by one.
    y.state.slot.toNat = x.state.slot.toNat + 1 ∧
      -- The pre-state root `root` and filled header root `block` exist.
      ∃ root block : Root,
        -- `root` is the hash tree root of the pre-state.
        SszType.hashTreeRoot x.state = .ok root ∧
        -- `root` is written into `stateRoots` at the pre-state slot.
        writeCircular x.state.stateRoots.elements x.state.slot root =
          .ok y.state.stateRoots.elements ∧
        -- An empty latest-block-header state root is filled with `root`.
        y.state.latestBlockHeader =
          (if x.state.latestBlockHeader.stateRoot = Vector.replicate 32 0 then
            { x.state.latestBlockHeader with stateRoot := root } else x.state.latestBlockHeader) ∧
        -- `block` is the hash tree root of the filled latest block header.
        SszType.hashTreeRoot y.state.latestBlockHeader = .ok block ∧
        -- `block` is written into `blockRoots` at the pre-state slot.
        writeCircular x.state.blockRoots.elements x.state.slot block =
          .ok y.state.blockRoots.elements := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  have up : HistoryCarried advanced y.state :=
    processUpgrades_induction (forked := { fork := x.fork, state := advanced })
      (property := fun post => HistoryCarried advanced post.state)
      (fun before ok => before.trans (upgradeNext_historyCarried ok))
      (HistoryKept.refl advanced).carry upgrades
  have header := latestBlockHeader_processUpgrades upgrades
  obtain ⟨_, _, _, blocks, states, slots⟩ := up
  obtain ⟨cached, cachedOk, -, cachedBlocks, cachedHeader, -, -, -⟩ :=
    advanceSlot_cachedRoots slotOk
  obtain ⟨run, rfl⟩ := advanceSlot_steps slotOk
  obtain rfl : cached = run.cached := Except.ok.inj (cachedOk.symm.trans run.cachedOk)
  have epochSame : RootsSlotKept run.cached run.epoched := by
    obtain ⟨_, epochOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact (processEpoch_trace epochOk).transport RootsSlotKept .refl (fun a b => a.trans b)
        (fun _ _ _ _ ok => .epochStage ok)
    · rw [same]
      exact RootsSlotKept.refl _
  obtain ⟨root, hashed, writtenStates⟩ := processSlot_stateRoots run.cachedOk
  obtain ⟨root', hashed', headerEq⟩ := processSlot_latestBlockHeader run.cachedOk
  obtain rfl : root = root' := Except.ok.inj (hashed.symm.trans hashed')
  obtain ⟨block, blockHashed, writtenBlocks⟩ := processSlot_blockRoots run.cachedOk
  refine ⟨by rw [slots]; exact run.next_toNat, root, block, hashed, ?_, ?_, ?_, ?_⟩
  · rw [states]
    change writeCircular _ _ _ = .ok run.epoched.stateRoots.elements
    rw [epochSame.2.1]
    exact writtenStates
  · simp only at header
    rw [header, cachedHeader]
    exact headerEq
  · simp only at header
    rw [header, cachedHeader]
    exact blockHashed
  · rw [blocks, cachedBlocks]
    exact writtenBlocks

/-- A checked block step keeps both root buffers and verifies the block state root. -/
private theorem applySignedBlock_roots {before after : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    (ok : applySignedBlock config checks engine before signed true = .ok after) :
    RootsSlotKept before after ∧ SszType.hashTreeRoot after = .ok signed.message.stateRoot := by
  obtain ⟨blockRun, same⟩ := applySignedBlock_steps ok
  have kept := RootsSlotKept.processBlock blockRun.processedOk
  have rooted := blockRun.rootOk rfl
  have result : blockRun.processed = blockRun.result := rfl
  rw [result, ← same] at kept rooted
  exact ⟨kept, rooted⟩

/-- No step of a run lowers the slot. -/
private theorem step_slot_le {x y : ForkedBeaconState preset} (step : Step config checks x y) :
    x.state.slot.toNat ≤ y.state.slot.toNat := by
  cases step with
  | slot ok =>
    have := (advanceSlotAcross_roots ok).1
    omega
  | block engine signed due ok =>
    exact Nat.le_of_eq (congrArg UInt64.toNat (applySignedBlock_roots ok).1.2.2).symm

/-- Every slot step in a run starts strictly before the last slot of the run. -/
private theorem contains_slot_lt {first last : ForkedBeaconState preset}
    (run : Run config checks first last) :
    ∀ {x y : ForkedBeaconState preset} {ok : advanceSlotAcross config checks x = .ok y},
      run.Contains (.slot ok) → x.state.slot.toNat < last.state.slot.toNat := by
  induction run with
  | nil =>
    intro x y ok member
    cases member
  | snoc pre step ih =>
    intro x y ok member
    have mono := step_slot_le step
    cases member with
    | last =>
      have := (advanceSlotAcross_roots ok).1
      omega
    | earlier member => exact Nat.lt_of_lt_of_le (ih member) mono

/-- Combined induction tracking circular `stateRoots` and `blockRoots` entries along a run. -/
private theorem run_rootsLedger {first last : ForkedBeaconState preset}
    -- The run from `first` to `last`.
    (run : Run config checks first last) :
    -- The slot never falls along the run.
    first.state.slot.toNat ≤ last.state.slot.toNat ∧
    -- For every recent slot strictly before the end of the run within one circular-buffer window:
    ∀ slot : Slot, slot.toNat < last.state.slot.toNat →
      last.state.slot.toNat ≤ slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat →
      -- Slots before the run keep their initial `stateRoots` and `blockRoots` entries.
      (slot.toNat < first.state.slot.toNat →
        readCircular last.state.stateRoots.elements slot =
            readCircular first.state.stateRoots.elements slot ∧
          readCircular last.state.blockRoots.elements slot =
            readCircular first.state.blockRoots.elements slot) ∧
      -- Slots inside the run are left by one unique slot step whose written entries persist.
      (first.state.slot.toNat ≤ slot.toNat →
        ∃ (x y : ForkedBeaconState preset) (ok : advanceSlotAcross config checks x = .ok y),
          run.Contains (.slot ok) ∧ x.state.slot = slot ∧
          readCircular last.state.stateRoots.elements slot =
            readCircular y.state.stateRoots.elements slot ∧
          readCircular last.state.blockRoots.elements slot =
            readCircular y.state.blockRoots.elements slot ∧
          ∀ (x' y' : ForkedBeaconState preset)
            (ok' : advanceSlotAcross config checks x' = .ok y'),
            run.Contains (.slot ok') → x'.state.slot = slot → x' = x ∧ y' = y) := by
  induction run with
  | nil =>
    exact ⟨Nat.le_refl _, fun slot recent _ =>
      ⟨fun _ => ⟨rfl, rfl⟩, fun early => absurd recent (by omega)⟩⟩
  | @snoc middle last pre step ih =>
    obtain ⟨forward, held⟩ := ih
    cases step with
    | slot ok =>
      obtain ⟨succ, root, block, -, states, -, -, blocks⟩ := advanceSlotAcross_roots ok
      refine ⟨by omega, fun slot recent window => ?_⟩
      by_cases here : slot.toNat = middle.state.slot.toNat
      · have slotEq : middle.state.slot = slot := UInt64.toNat_inj.mp here.symm
        refine ⟨fun early => absurd early (by omega),
          fun _ => ⟨middle, last, ok, .last pre _, slotEq, rfl, rfl, ?_⟩⟩
        intro x' y' ok' member same
        cases member with
        | last => exact ⟨rfl, rfl⟩
        | earlier member =>
          have lower := contains_slot_lt pre member
          rw [same] at lower
          omega
      · have below : slot.toNat < middle.state.slot.toNat := by omega
        have other : middle.state.slot % preset.SLOTS_PER_HISTORICAL_ROOT ≠
            slot % preset.SLOTS_PER_HISTORICAL_ROOT := by
          intro same
          have same' := congrArg UInt64.toNat same
          rw [UInt64.toNat_mod, UInt64.toNat_mod] at same'
          exact Nat.mod_ne_of_sub_lt below (by omega) same'
        have keptStates := readCircular_writeCircular_of_ne states other
        have keptBlocks := readCircular_writeCircular_of_ne blocks other
        obtain ⟨before, during⟩ := held slot below (by omega)
        refine ⟨fun early => ?_, fun late => ?_⟩
        · obtain ⟨sameStates, sameBlocks⟩ := before early
          exact ⟨keptStates.trans sameStates, keptBlocks.trans sameBlocks⟩
        · obtain ⟨x, y, okx, member, slotx, sx, bx, unique⟩ := during late
          refine ⟨x, y, okx, .earlier member _, slotx, keptStates.trans sx, keptBlocks.trans bx,
            ?_⟩
          intro x' y' ok' member' same
          cases member' with
          | last => exact absurd (congrArg UInt64.toNat same).symm here
          | earlier member' => exact unique x' y' ok' member' same
    | @block fork before after engine signed due ok =>
      obtain ⟨⟨blocks, states, slots⟩, -⟩ := applySignedBlock_roots ok
      dsimp only at forward held ⊢
      refine ⟨by rw [slots]; exact forward, fun slot recent window => ?_⟩
      rw [slots] at recent window
      obtain ⟨early, during⟩ := held slot recent window
      refine ⟨fun lt => by rw [states, blocks]; exact early lt, fun late => ?_⟩
      obtain ⟨x, y, okx, member, slotx, sx, bx, unique⟩ := during late
      refine ⟨x, y, okx, .earlier member _, slotx, by rw [states]; exact sx,
        by rw [blocks]; exact bx, ?_⟩
      intro x' y' ok' member' same
      cases member' with
      | earlier member' => exact unique x' y' ok' member' same

/-- A recent slot before the run keeps its entry in the state-roots ring buffer. -/
theorem Run.stateRoots_of_lt {first last : ForkedBeaconState preset}
    -- The run from `first` to `last`.
    (run : Run config checks first last)
    -- The slot lies strictly before the start of the run.
    {slot : Slot} (early : slot < first.state.slot)
    -- The slot lies within one circular-buffer window of the end of the run.
    (window : last.state.slot.toNat ≤ slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    -- The last state reads the same state root at `slot` as the first state.
    readCircular last.state.stateRoots.elements slot =
      readCircular first.state.stateRoots.elements slot := by
  obtain ⟨forward, held⟩ := run_rootsLedger run
  have early' := UInt64.lt_iff_toNat_lt.mp early
  exact ((held slot (Nat.lt_of_lt_of_le early' forward) window).1 early').1

/-- A recent slot before the run keeps its entry in the block-roots ring buffer. -/
theorem Run.blockRoots_of_lt {first last : ForkedBeaconState preset}
    -- The run from `first` to `last`.
    (run : Run config checks first last)
    -- The slot lies strictly before the start of the run.
    {slot : Slot} (early : slot < first.state.slot)
    -- The slot lies within one circular-buffer window of the end of the run.
    (window : last.state.slot.toNat ≤ slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    -- The last state reads the same block root at `slot` as the first state.
    readCircular last.state.blockRoots.elements slot =
      readCircular first.state.blockRoots.elements slot := by
  obtain ⟨forward, held⟩ := run_rootsLedger run
  have early' := UInt64.lt_iff_toNat_lt.mp early
  exact ((held slot (Nat.lt_of_lt_of_le early' forward) window).1 early').2

/-- Each recent slot of a run has its state root and block root set by one unique slot step.

That step writes the pre-state root into the state-roots buffer and fills an empty header root.

It also writes the filled header root into the block-roots buffer, matching checked block roots. -/
theorem Run.roots_of_le {first last : ForkedBeaconState preset}
    -- The run from `first` to `last`.
    (run : Run config checks first last)
    -- The slot lies in the run and strictly before the last slot.
    {slot : Slot} (started : first.state.slot ≤ slot) (recent : slot < last.state.slot)
    -- The slot lies within one circular-buffer window of the end of the run.
    (window : last.state.slot.toNat ≤ slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat) :
    -- A slot step `ok` of the run leaves `slot`.
    ∃ (x y : ForkedBeaconState preset) (ok : advanceSlotAcross config checks x = .ok y),
      run.Contains (.slot ok) ∧ x.state.slot = slot ∧
      -- No other slot step of the run leaves `slot`.
      (∀ (x' y' : ForkedBeaconState preset) (ok' : advanceSlotAcross config checks x' = .ok y'),
        run.Contains (.slot ok') → x'.state.slot = slot → x' = x ∧ y' = y) ∧
      -- The root of `x.state` is the entry held in `stateRoots` at `slot`.
      ∃ root block : Root,
        SszType.hashTreeRoot x.state = .ok root ∧
        readCircular last.state.stateRoots.elements slot = .ok root ∧
        -- The step fills an empty latest-block-header state root with `root`.
        y.state.latestBlockHeader =
          (if x.state.latestBlockHeader.stateRoot = Vector.replicate 32 0 then
            { x.state.latestBlockHeader with stateRoot := root }
          else x.state.latestBlockHeader) ∧
        -- The root of that header is the entry held in `blockRoots` at `slot`.
        SszType.hashTreeRoot y.state.latestBlockHeader = .ok block ∧
        readCircular last.state.blockRoots.elements slot = .ok block ∧
        -- Any checked block step ending at `x` carries `root` as its block state root.
        ∀ {f : Base.Fork} {b a : BeaconState preset f} (engine : ExecutionEngine preset f)
          (signed : SignedBeaconBlock preset f),
          applySignedBlock config checks engine b signed true = .ok a →
          ({ fork := f, state := a } : ForkedBeaconState preset) = x →
          signed.message.stateRoot = root := by
  obtain ⟨-, held⟩ := run_rootsLedger run
  obtain ⟨x, y, ok, member, slotx, sx, bx, unique⟩ :=
    (held slot (UInt64.lt_iff_toNat_lt.mp recent) window).2 (UInt64.le_iff_toNat_le.mp started)
  obtain ⟨-, root, block, hashed, states, header, blockHashed, blocks⟩ := advanceSlotAcross_roots ok
  rw [slotx] at states blocks
  refine ⟨x, y, ok, member, slotx, unique, root, block, hashed,
    sx.trans (readCircular_writeCircular states), header, blockHashed,
    bx.trans (readCircular_writeCircular blocks), ?_⟩
  intro f b a engine signed applied same
  subst same
  have rooted := (applySignedBlock_roots applied).2
  exact Except.ok.inj (rooted.symm.trans hashed)

end EthLib.Consensus
