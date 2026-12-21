module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.SlashingsHistory
import EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock

/-!
# Proofs: historical roots and summaries along a run

Along every run, both historical lists only grow, and from Capella historical roots never change.

Both lists together grow by one entry per completed span of `SLOTS_PER_HISTORICAL_ROOT` slots.

Each added entry comes from the slot step that completes its span, at the slot its position gives.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The number of epochs in a span of `SLOTS_PER_HISTORICAL_ROOT` slots. -/
def historyPeriod (preset : Preset) : Nat :=
  (preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH).toNat

/-- The number of historical summaries held by a state, or zero before Capella. -/
def historicalSummariesCount (x : ForkedBeaconState preset) : Nat :=
  if capella : .shapella ≤ x.fork then
    (x.state.historicalSummaries capella).data.size
  else 0

/-- The total number of historical entries held by a state across roots and summaries. -/
def historyCount (x : ForkedBeaconState preset) : Nat :=
  x.state.historicalRoots.data.size + historicalSummariesCount x

/-- The step writes neither the block roots, the state roots nor the slot. -/
private def Same (s t : BeaconState preset fork) : Prop :=
  t.blockRoots = s.blockRoots ∧ t.stateRoots = s.stateRoots ∧ t.slot = s.slot

namespace Same

variable {s t u : BeaconState preset fork}

/-- Reflexivity of the roots-and-slot preservation relation. -/
private theorem refl (s : BeaconState preset fork) : Same s s := ⟨rfl, rfl, rfl⟩

/-- Transitivity of the roots-and-slot preservation relation. -/
private theorem trans (one : Same s t) (two : Same t u) : Same s u :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩

/-- Writing a validator entry keeps roots and slot. -/
private theorem setValidatorAt {p : Nat} {v : Validator}
    (ok : s.setValidatorAt p v = .ok t) : Same s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  exact ⟨rfl, rfl, rfl⟩

/-- Setting a validator keeps roots and slot. -/
private theorem setValidator {i : ValidatorIndex} {v : Validator}
    (ok : s.setValidator i v = .ok t) : Same s t :=
  setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

/-- Setting a balance keeps roots and slot. -/
private theorem setBalance {i : ValidatorIndex} {b : Gwei}
    (ok : s.setBalance i b = .ok t) : Same s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  exact ⟨rfl, rfl, rfl⟩

/-- Increasing a balance keeps roots and slot. -/
private theorem increase {i : ValidatorIndex} {d : Gwei}
    (ok : increaseBalance s i d = .ok t) : Same s t := by
  obtain ⟨_, set⟩ := increaseBalance_ok ok
  exact setBalance set

/-- Decreasing a balance keeps roots and slot. -/
private theorem decrease {i : ValidatorIndex} {d : Gwei}
    (ok : decreaseBalance s i d = .ok t) : Same s t := by
  obtain ⟨_, set⟩ := decreaseBalance_ok ok
  exact setBalance set

/-- Initiating a validator exit keeps roots and slot. -/
private theorem exit {i : ValidatorIndex}
    (ok : initiateValidatorExit config s i = .ok t) : Same s t := by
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
    (ok : addValidatorToRegistry s k c a = .ok t) : Same s t := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok ok
  exact ⟨rfl, rfl, rfl⟩

/-- Epoch frame laws for roots-and-slot preservation. -/
private theorem laws : EpochFrameLaws (@Same preset fork) where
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
    (ok : applyPendingDeposit config checks s d = .ok t) : Same s t := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact refl _
  · exact increase raised
  · exact addValidator added

/-- Every epoch stage keeps block roots, state roots and slot. -/
private theorem edge {k : EpochStage} (ok : EpochStage.action config checks k s = .ok t) :
    Same s t := by
  by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation ∧
      k ≠ .pendingDeposits
  · exact laws.toEpochStepLaws.epochEdge ordinary ok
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
    · exact processPendingDeposits_of Same refl (fun one two => one.trans two)
        (fun ok => pendingDeposit ok) (fun _ _ _ => ⟨rfl, rfl, rfl⟩) edge
    · exact edge ▸ refl _
  all_goals simp at ordinary

end Same

/-- The step also keeps the two historical lists. -/
private def Full (s t : BeaconState preset fork) : Prop :=
  Same s t ∧ t.historicalRoots = s.historicalRoots ∧
    t.historicalSummaries = s.historicalSummaries

namespace Full

variable {s t u : BeaconState preset fork}

/-- Reflexivity of full history preservation. -/
private theorem refl (s : BeaconState preset fork) : Full s s := ⟨.refl s, rfl, rfl⟩

/-- Transitivity of full history preservation. -/
private theorem trans (one : Full s t) (two : Full t u) : Full s u :=
  ⟨one.1.trans two.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩

/-- Setting a validator keeps roots, slot and both historical lists. -/
private theorem setValidator {i : ValidatorIndex} {v : Validator}
    (ok : s.setValidator i v = .ok t) : Full s t := by
  rw [setValidator_eq_setValidatorAt] at ok
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Setting a balance keeps roots, slot and both historical lists. -/
private theorem setBalance {i : ValidatorIndex} {b : Gwei}
    (ok : s.setBalance i b = .ok t) : Full s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Queueing excess active balance keeps roots, slot and both historical lists. -/
private theorem excess {electra : .pectra ≤ fork} {i : ValidatorIndex}
    (ok : queueExcessActiveBalance s electra i = .ok t) : Full s t := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩

end Full

/-- The historical roots of a state, then its historical summaries, as one list. -/
private def hist (x : ForkedBeaconState preset) : List (Root ⊕ HistoricalSummary) :=
  x.state.historicalRoots.data.toList.map .inl ++
    if capella : .shapella ≤ x.fork then
      (x.state.historicalSummaries capella).data.toList.map .inr
    else []

/-- The entry holds the roots of the block roots and the state roots of the state. -/
private def Rooted (x : ForkedBeaconState preset) : Root ⊕ HistoricalSummary → Prop
  | .inl root =>
    SszType.hashTreeRoot
      { blockRoots := x.state.blockRoots, stateRoots := x.state.stateRoots :
        HistoricalBatch preset } = .ok root
  | .inr entry =>
    SszType.hashTreeRoot x.state.blockRoots = .ok entry.blockSummaryRoot ∧
      SszType.hashTreeRoot x.state.stateRoots = .ok entry.stateSummaryRoot

/-- Two states at non-decreasing forks have the same history, roots and slot. -/
private def Carry {f h : Base.Fork} (s : BeaconState preset f) (t : BeaconState preset h) : Prop :=
  f ≤ h ∧ hist { fork := h, state := t } = hist { fork := f, state := s } ∧
    t.historicalRoots = s.historicalRoots ∧
    t.blockRoots = s.blockRoots ∧ t.stateRoots = s.stateRoots ∧ t.slot = s.slot

/-- A same-fork full preservation step carries history across forks. -/
private theorem Full.carry {s t : BeaconState preset fork} (full : Full s t) : Carry s t := by
  refine ⟨Nat.le_refl _, ?_, full.2.1, full.1⟩
  simp only [hist, full.2.1, full.2.2]

/-- Transitivity of cross-fork history preservation. -/
private theorem Carry.trans {f g h : Base.Fork}
    {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : Carry s t) (two : Carry t u) : Carry s u :=
  ⟨Nat.le_trans one.1 two.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    two.2.2.2.1.trans one.2.2.2.1, two.2.2.2.2.1.trans one.2.2.2.2.1,
    two.2.2.2.2.2.trans one.2.2.2.2.2⟩

/-- Every fork upgrade keeps the history, block roots, state roots and slot. -/
private theorem carry_upgrade {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) : Carry pre.state post.val.state := by
  refine ⟨Nat.le_of_lt post.property, ?_⟩
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case phase0 =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨_, folded, _, rfl⟩ := upgradeToAltair_ok upgraded
    have kept := (foldlM_ok_rel Full Full.refl (fun one two => one.trans two)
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
    have two := foldlM_ok_rel Full Full.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
        · exact Full.refl _
        · exact Full.excess queueOk) compounded
    have one := foldlM_ok_rel Full Full.refl (fun one two => one.trans two)
      (fun _ _ _ ok => by
        simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
          Except.ok.injEq] at ok
        obtain ⟨_, _, _, -, _, -, _, set₁, _, set₂, rfl⟩ := ok
        exact (Full.setBalance set₁).trans ((Full.setValidator set₂).trans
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

/-- An epoch adds one rooted entry when the next epoch starts a span, and else none. -/
private theorem epoch_hist {s t : BeaconState preset fork}
    (ok : processEpoch config checks s = .ok t) :
    Same s t ∧ (.shapella ≤ fork → t.historicalRoots = s.historicalRoots) ∧
      if ((getCurrentEpoch s).toNat + 1) % historyPeriod preset = 0 then
        ∃ e, hist { fork, state := t } = hist { fork, state := s } ++ [e] ∧
          Rooted { fork, state := t } e
      else hist { fork, state := t } = hist { fork, state := s } := by
  have whole : Same s t := (processEpoch_trace ok).transport Same .refl (fun a b => a.trans b)
    (fun _ _ _ _ ok => .edge ok)
  obtain ⟨before, mid, head, historyOk, tail⟩ := processEpoch_cut .history ok
  have one : Full s before := head.transport Full .refl (fun a b => a.trans b)
    fun stage member _ _ ok => by
      refine ⟨.edge ok, ?_⟩
      by_cases reset : stage = .slashingsReset
      · subst reset
        obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq (EpochStage.action_cases.mp ok)
        exact ⟨rfl, rfl⟩
      · exact ((EpochStage.action_cases.mp ok).slashingsHistory
          ⟨reset, ne_of_mem_of_not_mem member (by decide)⟩).2
  have two : Full mid t := tail.transport Full .refl (fun a b => a.trans b)
    fun stage member _ _ ok => ⟨.edge ok, ((EpochStage.action_cases.mp ok).slashingsHistory
      ⟨ne_of_mem_of_not_mem member (by decide), ne_of_mem_of_not_mem member (by decide)⟩).2⟩
  have epoch : getCurrentEpoch before = getCurrentEpoch s := by
    simp only [getCurrentEpoch, one.1.2.2]
  have last : Same before t := (Same.edge historyOk).trans two.1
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
    · change if _ % historyPeriod preset = 0 then _ else _ at kept
      split at kept
      · rename_i at_
        rw [ite_eq_left at_]
        obtain ⟨blocks, states, blocksOk, statesOk, pushed, same⟩ := kept
        refine ⟨.inr { blockSummaryRoot := blocks, stateSummaryRoot := states }, ?_, ?_⟩
        · have roots := congrArg (fun s => s.historicalRoots) same
          dsimp only at roots
          simp only [hist, capella, ↓reduceDIte, pushed, roots, Array.toList_push,
            List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        · simp only [Rooted]
          rw [last.1, last.2.1]
          exact ⟨blocksOk, statesOk⟩
      · rename_i off
        rw [ite_eq_right off, kept]
  · rename_i early
    obtain ⟨_, -, kept⟩ := processHistoricalRootsUpdate_eq (Nat.lt_of_not_le early) edge
    refine ⟨whole, fun capella => absurd capella early, ?_⟩
    change if _ % historyPeriod preset = 0 then _ else _ at kept
    split at kept
    · rename_i at_
      rw [ite_eq_left at_]
      obtain ⟨root, rootOk, pushed, -⟩ := kept
      refine ⟨.inl root, ?_, ?_⟩
      · simp only [hist, early, ↓reduceDIte, pushed, Array.toList_push,
          List.map_append, List.map_cons, List.map_nil, List.append_nil]
      · simp only [Rooted]
        rw [last.1, last.2.1]
        exact rootOk
    · rename_i off
      rw [ite_eq_right off, kept]

/-- The number of spans before the epoch of a state. -/
private def spans (x : ForkedBeaconState preset) : Nat :=
  (getCurrentEpoch x.state).toNat / historyPeriod preset

/-- A slot adds one entry when it starts a span, and else none. -/
private theorem slot_hist
    -- The states before and after the slot step across upgrades.
    {x y : ForkedBeaconState preset}
    -- The slot step succeeds.
    (ok : advanceSlotAcross config checks x = .ok y) :
    -- The fork does not go backwards.
    x.fork ≤ y.fork ∧
      -- From Capella, historical roots are unchanged.
      (.shapella ≤ x.fork → y.state.historicalRoots = x.state.historicalRoots) ∧
      -- Either no span boundary is crossed and history is unchanged, or one rooted entry is added.
      (spans y = spans x ∧ hist y = hist x ∨
        spans y = spans x + 1 ∧
          y.state.slot.toNat = preset.SLOTS_PER_EPOCH.toNat * (historyPeriod preset * spans y) ∧
          ∃ e, hist y = hist x ++ [e] ∧ Rooted y e) := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  have up : Carry advanced y.state :=
    processUpgrades_induction (forked := { fork := x.fork, state := advanced })
      (property := fun post => Carry advanced post.state)
      (fun before ok => before.trans (carry_upgrade ok)) (Full.refl advanced).carry upgrades
  obtain ⟨forward, sameHist, sameRoots, blocks, states, slots⟩ := up
  have rooted : ∀ e, Rooted { fork := x.fork, state := advanced } e → Rooted y e := by
    intro e held
    cases e <;> simpa only [Rooted, blocks, states] using held
  have spansEq : spans y = spans { fork := x.fork, state := advanced } := by
    simp only [spans, getCurrentEpoch, slots]
  have histEq : hist y = hist { fork := x.fork, state := advanced } := sameHist
  rw [spansEq, histEq, sameRoots, slots]
  refine ⟨forward, ?_⟩
  obtain ⟨run, rfl⟩ := advanceSlot_steps slotOk
  have next := run.next_toNat
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedHist : hist { fork := x.fork, state := run.cached } = hist x := by rw [cachedEq]; rfl
  have cachedRoots : run.cached.historicalRoots = x.state.historicalRoots := by rw [cachedEq]
  have cachedEpoch : getCurrentEpoch run.cached = getCurrentEpoch x.state := by rw [cachedEq]; rfl
  have epochX : (getCurrentEpoch x.state).toNat =
      x.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := UInt64.toNat_div ..
  have epochY : (getCurrentEpoch run.result).toNat =
      run.next.toNat / preset.SLOTS_PER_EPOCH.toNat := UInt64.toNat_div ..
  have resultHist :
      hist { fork := x.fork, state := run.result } =
        hist { fork := x.fork, state := run.epoched } := rfl
  rw [resultHist]
  obtain ⟨starts, ok⟩ | ⟨inside, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · have divides : preset.SLOTS_PER_EPOCH.toNat ∣ x.state.slot.toNat + 1 := by
      have zero := congrArg UInt64.toNat starts
      rw [UInt64.toNat_mod, next] at zero
      exact Nat.dvd_of_mod_eq_zero zero
    have epochs : (getCurrentEpoch run.result).toNat = (getCurrentEpoch x.state).toNat + 1 := by
      rw [epochY, epochX, next, Nat.succ_div_of_dvd divides]
    obtain ⟨-, frozen, entry⟩ := epoch_hist ok
    refine ⟨fun capella => (frozen capella).trans cachedRoots, ?_⟩
    rw [cachedEpoch, cachedHist] at entry
    split at entry
    · rename_i boundary
      have moved : spans { fork := x.fork, state := run.result } = spans x + 1 := by
        simp only [spans]
        rw [epochs, Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero boundary)]
      obtain ⟨e, added, held⟩ := entry
      refine .inr ⟨moved, ?_, e, added, rooted e held⟩
      have whole : historyPeriod preset * spans { fork := x.fork, state := run.result } =
          (getCurrentEpoch run.result).toNat := by
        simp only [spans]
        rw [epochs]
        exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero boundary)
      rw [whole, epochY, next]
      exact (Nat.mul_div_cancel' divides).symm
    · rename_i off
      refine .inl ⟨?_, entry⟩
      simp only [spans]
      rw [epochs, Nat.succ_div_of_not_dvd (fun d => off (Nat.mod_eq_zero_of_dvd d))]
  · refine ⟨fun _ => by rw [← cachedRoots, ← same], .inl ⟨?_, by rw [same, cachedHist]⟩⟩
    simp only [spans]
    rw [epochY, epochX, next]
    by_cases none : preset.SLOTS_PER_EPOCH.toNat = 0
    · simp only [none, Nat.div_zero]
    · rw [Nat.succ_div_of_not_dvd]
      intro d
      apply inside
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, next]
      exact Nat.mod_eq_zero_of_dvd d

/-- A slot of the run starts span `n` and roots the entry. -/
private def Made {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (n : Nat) (e : Root ⊕ HistoricalSummary) : Prop :=
  ∃ (x y : ForkedBeaconState preset) (ok : advanceSlotAcross config checks x = .ok y),
    run.Contains (.slot ok) ∧
      y.state.slot.toNat = preset.SLOTS_PER_EPOCH.toNat * (historyPeriod preset * n) ∧ Rooted y e

/-- Combined induction for history growth, span count and entry provenance along a run. -/
private theorem run_hist {first last : ForkedBeaconState preset}
    (run : Run config checks first last) :
    first.fork ≤ last.fork ∧
      (.shapella ≤ first.fork → last.state.historicalRoots = first.state.historicalRoots) ∧
      ∃ es, hist last = hist first ++ es ∧ spans last = spans first + es.length ∧
        ∀ i e, es[i]? = some e → Made run (spans first + i + 1) e := by
  induction run with
  | nil => exact ⟨Nat.le_refl _, fun _ => rfl, [], by simp, rfl, by simp⟩
  | snoc pre step ih =>
    obtain ⟨forward, frozen, es, listed, counted, made⟩ := ih
    have old : ∀ i e, es[i]? = some e → Made (pre.snoc step) (spans first + i + 1) e := by
      intro i e found
      obtain ⟨x, y, ok, inRun, rest⟩ := made i e found
      exact ⟨x, y, ok, .earlier inRun _, rest⟩
    cases step with
    | slot ok =>
      obtain ⟨more, kept, ⟨same, none⟩ | ⟨moved, starts, e, added, rooted⟩⟩ := slot_hist ok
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
      have histSame : hist { fork, state := after } = hist { fork, state := before } := by
        simp only [hist, kept.roots, kept.summaries]
      have spansSame : spans { fork, state := after } = spans { fork, state := before } := by
        simp only [spans, getCurrentEpoch, slot]
      exact ⟨forward, fun capella => kept.roots.trans (frozen capella), es,
        histSame.trans listed, spansSame.trans counted, old⟩

/-- Projecting the left entries recovers historical roots. -/
private theorem hist_roots (x : ForkedBeaconState preset) :
    (hist x).filterMap Sum.getLeft? = x.state.historicalRoots.data.toList := by
  unfold hist
  split <;> simp [List.filterMap_append, List.filterMap_map, Function.comp_def]

/-- Projecting the right entries from Capella recovers historical summaries. -/
private theorem hist_summaries (x : ForkedBeaconState preset) (capella : .shapella ≤ x.fork) :
    (hist x).filterMap Sum.getRight? = (x.state.historicalSummaries capella).data.toList := by
  simp [hist, capella, List.filterMap_append, List.filterMap_map, Function.comp_def]

/-- The combined history list length equals the combined entry count. -/
private theorem hist_length (x : ForkedBeaconState preset) :
    (hist x).length = historyCount x := by
  unfold hist historyCount historicalSummariesCount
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
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- The historical roots of `first` are a prefix of those of `last`.
    first.state.historicalRoots.data.toList <+: last.state.historicalRoots.data.toList := by
  obtain ⟨-, -, _, listed, -, -⟩ := run_hist run
  rw [← hist_roots, ← hist_roots, listed, List.filterMap_append]
  exact List.prefix_append _ _

/-- From Capella, the historical roots never change along any run. -/
theorem Run.historicalRoots_eq_of_shapella
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The run starts at Capella or later.
    (capella : .shapella ≤ first.fork)
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- The historical roots are unchanged.
    last.state.historicalRoots = first.state.historicalRoots :=
  (run_hist run).2.1 capella

/-- Along every run from Capella, the historical summaries of the first state stay as a prefix. -/
theorem Run.historicalSummaries_prefix
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The first state is at Capella or later.
    (firstCapella : .shapella ≤ first.fork)
    -- The last state is at Capella or later.
    (lastCapella : .shapella ≤ last.fork)
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- The historical summaries of `first` are a prefix of those of `last`.
    (first.state.historicalSummaries firstCapella).data.toList <+:
      (last.state.historicalSummaries lastCapella).data.toList := by
  obtain ⟨-, -, _, listed, -, -⟩ := run_hist run
  rw [← hist_summaries _ firstCapella, ← hist_summaries _ lastCapella, listed,
    List.filterMap_append]
  exact List.prefix_append _ _

/-- Both historical lists together grow by the number of spans that the run completes. -/
theorem Run.historyCount_add
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last) :
    -- The combined entry count grows by the difference in completed spans.
    historyCount last + (getCurrentEpoch first.state).toNat / historyPeriod preset =
      historyCount first + (getCurrentEpoch last.state).toNat / historyPeriod preset := by
  obtain ⟨-, -, es, listed, counted, -⟩ := run_hist run
  have total := congrArg List.length listed
  rw [List.length_append, hist_length, hist_length] at total
  simp only [spans] at counted
  omega

/-- Each historical root that a run adds comes from the slot step that completes its span.

Its position gives that slot, and it holds the hash tree root of the batch after that slot. -/
theorem Run.historicalRoots_mem_new
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last)
    -- The position and root in the ending state's historical roots.
    {i : Nat} {root : Root}
    -- That entry is present in the ending state.
    (found : last.state.historicalRoots.data[i]? = some root)
    -- That position is past the historical roots of the starting state.
    (added : first.state.historicalRoots.data.size ≤ i) :
    -- Some slot step of the run created that root at the closed-form slot.
    ∃ (x y : ForkedBeaconState preset) (ok : advanceSlotAcross config checks x = .ok y),
      -- The slot step occurs in the run.
      run.Contains (.slot ok) ∧
      -- The post-slot number is determined by the entry's position.
      y.state.slot.toNat + preset.SLOTS_PER_EPOCH.toNat *
          (historyPeriod preset * first.state.historicalRoots.data.size) =
        preset.SLOTS_PER_EPOCH.toNat *
          (historyPeriod preset *
            ((getCurrentEpoch first.state).toNat / historyPeriod preset + i + 1)) ∧
      -- The entry is the hash tree root of the block roots and state roots after that slot.
      SszType.hashTreeRoot
        { blockRoots := y.state.blockRoots, stateRoots := y.state.stateRoots :
          HistoricalBatch preset } = .ok root := by
  obtain ⟨-, frozen, es, listed, -, made⟩ := run_hist run
  have inside : i < last.state.historicalRoots.data.size :=
    (Array.getElem?_eq_some_iff.mp found).1
  have before : ¬ Base.Fork.shapella ≤ first.fork := fun capella => by
    rw [frozen capella] at inside
    omega
  have length : (hist first).length = first.state.historicalRoots.data.size := by
    rw [hist_length, historyCount, historicalSummariesCount, dite_eq_right before]
    rfl
  have read : (hist last)[i]? = some (.inl root) := by
    unfold hist
    rw [List.getElem?_append_left (by simpa using inside)]
    simp [found]
  rw [listed, List.getElem?_append_right (by omega)] at read
  obtain ⟨x, y, ok, inRun, slot, rooted⟩ := made _ _ read
  refine ⟨x, y, ok, inRun, ?_, rooted⟩
  rw [slot]
  exact slot_shift _ _ _ _ _ _ (by rw [length]) added

/-- Each historical summary that a run adds comes from the slot step that completes its span.

Its position gives that slot, and it holds the roots of the block roots and state roots after it. -/
theorem Run.historicalSummaries_mem_new
    -- The starting and ending forked beacon states of the run.
    {first last : ForkedBeaconState preset}
    -- The ending state is at Capella or later.
    (capella : .shapella ≤ last.fork)
    -- The sequence of slots, upgrades and accepted blocks from `first` to `last`.
    (run : Run config checks first last)
    -- The position and summary in the ending state's historical summaries.
    {i : Nat} {entry : HistoricalSummary}
    -- That summary is present in the ending state.
    (found : (last.state.historicalSummaries capella).data[i]? = some entry)
    -- That position is past the historical summaries of the starting state.
    (added : historicalSummariesCount first ≤ i) :
    -- Some slot step of the run created that summary at the closed-form slot.
    ∃ (x y : ForkedBeaconState preset) (ok : advanceSlotAcross config checks x = .ok y),
      -- The slot step occurs in the run.
      run.Contains (.slot ok) ∧
      -- The post-slot number is determined by the entry's position.
      y.state.slot.toNat + preset.SLOTS_PER_EPOCH.toNat *
          (historyPeriod preset * historyCount first) =
        preset.SLOTS_PER_EPOCH.toNat *
          (historyPeriod preset *
            ((getCurrentEpoch first.state).toNat / historyPeriod preset +
              last.state.historicalRoots.data.size + i + 1)) ∧
      -- The entry's block summary root is the hash tree root of the block roots after that slot.
      SszType.hashTreeRoot y.state.blockRoots = .ok entry.blockSummaryRoot ∧
      -- The entry's state summary root is the hash tree root of the state roots after that slot.
      SszType.hashTreeRoot y.state.stateRoots = .ok entry.stateSummaryRoot := by
  obtain ⟨-, -, es, listed, -, made⟩ := run_hist run
  have read : (hist last)[last.state.historicalRoots.data.size + i]? = some (.inr entry) := by
    simp only [hist, capella, ↓reduceDIte]
    rw [List.getElem?_append_right (by simp)]
    simp [found]
  have grown : first.state.historicalRoots.data.size ≤ last.state.historicalRoots.data.size := by
    simpa using (run.historicalRoots_prefix).length_le
  have length := hist_length first
  rw [listed, List.getElem?_append_right (by unfold historyCount at length; omega)] at read
  obtain ⟨x, y, ok, inRun, slot, rooted⟩ := made _ _ read
  refine ⟨x, y, ok, inRun, ?_, rooted⟩
  rw [slot, Nat.add_assoc (_ / _)]
  exact slot_shift _ _ _ _ _ _ (by rw [length]) (by unfold historyCount; omega)

end EthLib.Consensus
