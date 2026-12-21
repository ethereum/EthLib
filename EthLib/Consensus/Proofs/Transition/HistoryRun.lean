module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.SlashingsHistory
import EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock

/-!
# Proofs: historical roots and summaries along a run

Along every run, both historical lists only grow, and from Capella historical roots never change.

Both lists together grow by one entry per completed span of epochs.

Each added entry commits to the state that the slot step completing its span reaches.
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
private theorem addValidator {k : BLSPubkey} {c : Bytes32} {a : Gwei} {e : DepositExtras}
    (ok : addValidatorToRegistry s k c a e = .ok t) : RootsSlotKept s t := by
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
  aggregationWindow _ _ := ⟨rfl, rfl, rfl⟩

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
  case glamsterdam =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  case hegota =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToPq, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩ := upgraded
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

end EthLib.Consensus
