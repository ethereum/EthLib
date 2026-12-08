module

public import EthLib.Consensus.Proofs.DirectSafety.LeakBudget
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.PreElectraFlag

/-!
# The loss budget at every fork

The losses charged to the keys active at `x` fit the loss budget with the Gloas flag.

It holds also past Gloas, where the payload of the parent runs before each sweep.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Classical

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

open EthLib.Consensus.DirectSafety.Internal

/-- The loss budget of a window from `x` through `high + 1`, with the Gloas flag.

A factor, 6 on mainnet, multiplies the slack, the penalties and the withdrawal budget.

The penalties and the withdrawal budget count once more, for escapes inside the downward band. -/
def lossBudgetWith (gloas : Bool) (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) *
      (Apriori.startSlack x +
        Apriori.windowPenaltiesWith (config := config) gloas x high (driftHorizon x high + 1) +
        Apriori.withdrawalBudgetWith (config := config) gloas x high) +
    (Apriori.windowPenaltiesWith (config := config) gloas x high (driftHorizon x high + 1) +
      Apriori.withdrawalBudgetWith (config := config) gloas x high)

/-- The loss budget is the loss budget with the Gloas flag off. -/
theorem lossBudget_eq_lossBudgetWith_false (x : ForkedBeaconState preset) (high : Nat) :
    lossBudget (config := config) x high = lossBudgetWith (config := config) false x high :=
  rfl

/-- A running drop with no debits is zero. -/
private theorem runningDrop_eq_zero {debit credit : BalanceEvent preset → Nat} :
    ∀ {events : List (BalanceEvent preset)}, (∀ e ∈ events, debit e = 0) →
      runningDrop debit credit events = 0
  | [], _ => rfl
  | e :: rest, zero => by
    have later := runningDrop_eq_zero (credit := credit)
      (fun d member => zero d (List.mem_cons_of_mem _ member))
    have first := zero e List.mem_cons_self
    simp only [runningDrop, later, first]
    omega

/-- Over linked events that keep the floor in a support never reentered, the debits pay the drop. -/
private theorem walk (i low : Nat) :
    ∀ (events : List (BalanceEvent preset)) (b c K : Nat), low ≤ b + K → Linked i b c events →
      events.Pairwise (fun a d => ¬ Recent i a.before → ¬ Recent i d.before) →
      (∀ e ∈ events, e.source ≠ .slashings → Recent i e.before →
        min low (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
          Apriori.Internal.floorPenaltyDebit i e +
            Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e) →
      escapeDrop i events ≤ (b + K - low) +
        (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
        (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum
  | [], _, _, _, _, _, _, _ => Nat.zero_le _
  | e :: rest, b, c, K, floor, linked, order, each => by
    obtain ⟨start, linkedRest⟩ := linked
    obtain ⟨later, orderRest⟩ := List.pairwise_cons.mp order
    have eachRest := fun d member => each d (List.mem_cons_of_mem _ member)
    rw [show escapeDrop i (e :: rest) =
      escapeDrop i rest + referenceDebit i e - escapeCredit i e from rfl]
    simp only [List.map_cons, List.sum_cons]
    by_cases slash : e.source = .slashings
    · -- A slashing credits the running value with its rise, and debits it nothing.
      obtain ⟨debit, credit⟩ := reference_zero i e (.inl slash)
      have paid : escapeCredit i e = actualBalanceAt e.after i - actualBalanceAt e.before i := by
        simp [escapeCredit, slashingCredit, slash, coverageDelta, credit]
      have rest := walk i low rest (actualBalanceAt e.after i) c
        (K + (actualBalanceAt e.before i - actualBalanceAt e.after i)) (by omega) linkedRest
        orderRest eachRest
      omega
    by_cases recent : Recent i e.before
    · -- An event in the support keeps the floor, less its debits.
      obtain ⟨debit, credit⟩ := reference_live i e slash recent
      have escape : escapeCredit i e = referenceCredit i e := by
        simp [escapeCredit, slashingCredit, slash]
      have kept := each e List.mem_cons_self slash recent
      have low_le : low ≤ actualBalanceAt e.after i +
          (K + (Apriori.Internal.floorPenaltyDebit i e +
            Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e)) := by
        rcases Nat.le_total low (actualBalanceAt e.before i) with le | le
        · rw [Nat.min_eq_left le] at kept
          omega
        · rw [Nat.min_eq_right le] at kept
          omega
      have rest := walk i low rest (actualBalanceAt e.after i) c
        (K + (Apriori.Internal.floorPenaltyDebit i e +
          Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e)) low_le linkedRest orderRest
        eachRest
      omega
    · -- Out of the support, this event and every later one charge nothing.
      obtain ⟨debit, credit⟩ := reference_zero i e (.inr recent)
      have none : escapeDrop i rest = 0 := runningDrop_eq_zero fun d member =>
        (reference_zero i d (.inr (later d member recent))).1
      omega

/-- A key active at an epoch before and after a stretch is active at it in between. -/
private theorem active_between {u w z : Validator} {epoch : Epoch}
    (first : ValidatorLifecycle u w) (last : ValidatorLifecycle w z)
    (start : isActiveValidator u epoch = true) (finish : isActiveValidator z epoch = true) :
    isActiveValidator w epoch = true := by
  have activation := first.activationEpoch (Consensus.Internal.assigned_of_active start)
  have bound := u.exitEpoch.toNat_lt
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt] at start finish ⊢
  rw [activation]
  refine ⟨start.1, ?_⟩
  by_cases unset : w.exitEpoch = FAR_FUTURE_EPOCH
  · rw [unset, far]
    omega
  · rw [← last.exitEpoch unset]
    exact finish.2

/-- Each event of an epoch replay starts at the slot of the replay input. -/
private theorem epochReplay_event_slot {fork : Fork} {s : BeaconState preset fork}
    {post : BalanceReplay preset fork}
    (ok : epochBalanceReplay (config := config) (checks := checks) s = .ok post) :
    ∀ e ∈ post.2, e.before.state.slot = s.slot := by
  let P : BalanceReplay preset fork → Prop := fun a =>
    a.1.slot = s.slot ∧ ∀ e ∈ a.2, e.before.state.slot = s.slot
  -- A recorded pass whose action keeps the slot records an event at that slot.
  have record {source : BalanceSource} {limits : BeaconState preset fork →
      Except TransitionError (Nat × Nat)}
      {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (keeps : ∀ a b, action a = .ok b → b.slot = a.slot) {pre next : BalanceReplay preset fork}
      (held : P pre) (step : recordBalance source limits action pre = .ok next) : P next := by
    simp only [recordBalance, bind_ok_iff, pure, Except.pure] at step
    obtain ⟨⟨credit, debit⟩, -, step⟩ := step
    simp only [Except.ok.injEq] at step
    obtain ⟨after, acted, rfl⟩ := step
    refine ⟨(keeps _ _ acted).trans held.1, fun e member => ?_⟩
    rcases List.mem_append.mp member with old | added
    · exact held.2 e old
    · obtain rfl := List.mem_singleton.mp added
      exact held.1
  -- A carried pass whose action keeps the slot records nothing.
  have carry {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
      (keeps : ∀ a b, action a = .ok b → b.slot = a.slot) {pre next : BalanceReplay preset fork}
      (held : P pre) (step : carryBalance action pre = .ok next) : P next := by
    simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
    obtain ⟨after, acted, rfl⟩ := step
    exact ⟨(keeps _ _ acted).trans held.1, held.2⟩
  have edge (k : EpochStage) {a b : BeaconState preset fork}
      (edge : EpochStage.Edge config checks k a b) : b.slot = a.slot := edge.slot_eq
  refine (epochBalanceReplay_trace ok).transport (fun a b => P a → P b) (fun _ => id)
    (fun one two held => two (one held)) ?_ ⟨rfl, by simp⟩ |>.2
  intro k _ a b step held
  cases k <;> simp only [epochReplayAction] at step
  case justification => exact carry (fun _ _ ok => edge .justification ok) held step
  case inactivity =>
    split at step
    · rename_i altair
      have keeps (a b : BeaconState preset fork)
          (ok : processInactivityUpdates config a altair = .ok b) : b.slot = a.slot := by
        apply edge .inactivity
        simpa only [EpochStage.Edge, altair, ↓reduceDIte] using ok
      exact carry keeps held step
    · cases step
      exact held
  case rewards =>
    refine replayRewards_induction P (fun held ok => record (fun _ _ ok => ?_) held ok)
      (fun _ held ok => record (fun _ _ ok => ?_) held ok) held step
    · exact (frame_increaseBalance (liftAccessor_ok.mp ok)).slot
    · exact (frame_decreaseBalance (liftAccessor_ok.mp ok)).slot
  case registry => exact carry (fun _ _ ok => edge .registry ok) held step
  case slashings =>
    exact record (fun _ _ ok => edge .slashings ok) held step
  case eth1Reset =>
    split at step
    · rename_i early
      have keeps (a b : BeaconState preset fork)
          (ok : processEth1DataReset early a = .ok b) : b.slot = a.slot := by
        apply edge .eth1Reset
        simpa only [EpochStage.Edge, early, ↓reduceDIte] using ok
      exact carry keeps held step
    · cases step
      exact held
  case pendingDeposits =>
    split at step
    · rename_i electra
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨after, acted, rfl⟩ := step
      have same := edge .pendingDeposits (by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using acted)
      refine ⟨same.trans held.1, fun e member => ?_⟩
      rcases List.mem_append.mp member with old | added
      · exact held.2 e old
      · obtain rfl := List.mem_singleton.mp added
        exact held.1
    · cases step
      exact held
  case pendingConsolidations =>
    split at step
    · rename_i electra
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
      obtain ⟨after, acted, rfl⟩ := step
      have same := edge .pendingConsolidations (by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using acted)
      refine ⟨same.trans held.1, fun e member => ?_⟩
      rcases List.mem_append.mp member with old | added
      · exact held.2 e old
      · obtain rfl := List.mem_singleton.mp added
        exact held.1
    · cases step
      exact held
  all_goals
    cases step
    exact held

/-- An event of a step that is not a fork crossing starts at the epoch of the step. -/
private theorem step_event_epoch {g m n : ForkedBeaconState preset}
    (reached : Run config checks g m) (genesis : Genesis (config := config) (checks := checks) g)
    (step : Step config checks m n)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    (e : BalanceEvent preset) (member : e ∈ events) (plain : e.source ≠ .crossing) :
    getCurrentEpoch e.before.state = getCurrentEpoch m.state := by
  obtain ⟨-, -, -, -, -, lower, upper⟩ := replay_event_provenance_any_fork reached
    (Run.nil.snoc step) genesis _ (Nat.le_succ _) events
    (Apriori.Internal.single_balanceEvents step replayed) e member
  cases step with
  | block engine signed due ok =>
    -- A block keeps the slot, so the event is squeezed into the epoch of the step.
    rename_i fork before after
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have slot := (frame_processBlock blockRun.processedOk).slot
    have same : getCurrentEpoch blockRun.result = getCurrentEpoch before :=
      congrArg (computeEpochAtSlot preset) slot
    apply UInt64.toNat_inj.mp
    dsimp only at lower upper ⊢
    rw [same] at upper
    omega
  | slot ok =>
    -- The epoch passes of a slot run at its start slot; its other events are crossings.
    obtain ⟨advanced, cached, crossings, -, -, cachedOk, crossingOk, split⟩ :=
      Step.balanceEvents_slot_any_fork ok replayed
    rcases split with ⟨-, rfl⟩ | ⟨middle, -, -, recorded, recordOk, -, -, -, -, -, -, -, rfl, -⟩
    · exact absurd (upgradeBalanceReplay_crossing crossingOk e member) plain
    rcases List.mem_append.mp member with old | crossed
    · have slot := (epochReplay_event_slot recordOk e old).trans (processSlot_slot cachedOk)
      exact congrArg (computeEpochAtSlot preset) slot
    · exact absurd (upgradeBalanceReplay_crossing crossingOk e crossed) plain

/-- An event of a step is in the recent support of a key exactly when the step start is. -/
private theorem step_recent {g x m n : ForkedBeaconState preset}
    (shared : Run config checks g x) (pre : Run config checks x m)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (step : Step config checks m n) (regime : .pectra ≤ m.fork ∨ n.fork < .pectra)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    ∀ e ∈ events, (Recent i e.before ↔ Recent i m) := by
  have holds := (run_justified_separated (shared.append pre) genesis).1
  intro e member
  have plain := Apriori.Internal.no_crossing_of_regime_any_fork shared pre genesis caps step
    regime replayed e member
  have epoch := step_event_epoch (shared.append pre) genesis step replayed e member plain
  have previous : getPreviousEpoch e.before.state = getPreviousEpoch m.state := by
    simp only [getPreviousEpoch, epoch]
  obtain ⟨-, -, -, -, -, -, -, -, toBefore, during, toEnd, -⟩ :=
    step.balanceEvents_sites_any_fork holds caps.compounding replayed e member
  obtain ⟨u, atM, vu⟩ := pre.registryLifecycle.validators i v found
  obtain ⟨w, atE, uw⟩ := toBefore.validators i u atM
  obtain ⟨z, atN, wz⟩ := (during.trans toEnd).validators i w atE
  have startEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  constructor
  · -- A key recent at the event was recent at the start of the step.
    rintro ⟨w', atE', recent⟩
    obtain rfl : w = w' := Option.some.inj (atE.symm.trans atE')
    exact ⟨u, atM, recent_between_of_active x.state m.state e.before.state v u w vu uw startEpoch
      (Nat.le_of_eq (by rw [epoch])) active recent⟩
  · -- A key active at an epoch up to the start stays active there through the step.
    rintro ⟨u', atM', recent⟩
    obtain rfl : u = u' := Option.some.inj (atM.symm.trans atM')
    have kept := step.chainStep.activeKept
    have lift (epoch : Epoch) (within : epoch.toNat ≤ (getCurrentEpoch m.state).toNat)
        (on : isActiveValidator u epoch = true) : isActiveValidator w epoch = true := by
      have atStart : isActiveAt m.state epoch i = true :=
        isActiveAt_eq_true_iff.mpr ⟨u, atM, on⟩
      have fixed : epoch ≤ activityFixedEpoch m.state := by
        have bound := (getCurrentEpoch m.state).toNat_lt
        rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
        exact Nat.le_min.mpr ⟨by omega, by omega⟩
      rw [← kept epoch fixed i] at atStart
      obtain ⟨z', atN', finish⟩ := isActiveAt_eq_true_iff.mp atStart
      obtain rfl : z = z' := Option.some.inj (atN.symm.trans atN')
      exact active_between uw wz on finish
    refine ⟨w, atE, ?_⟩
    rw [epoch, previous]
    rcases recent with current | prior
    · exact .inl (lift _ (Nat.le_refl _) current)
    · exact .inr (lift _ (by rw [getPreviousEpoch_toNat]; omega) prior)

/-- Recent at the start of a step, a key cannot withdraw before the epoch after next. -/
private theorem retained_of_recent {g m : ForkedBeaconState preset}
    (reached : Run config checks g m) (genesis : Genesis (config := config) (checks := checks) g)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : Nat} {u : Validator} (atM : m.state.validators.data[i]? = some u)
    (recentM : isActiveValidator u (getCurrentEpoch m.state) = true ∨
      isActiveValidator u (getPreviousEpoch m.state) = true) :
    (getCurrentEpoch m.state).toNat + 1 < u.withdrawableEpoch.toNat := by
  by_cases unset : u.exitEpoch = FAR_FUTURE_EPOCH
  · have order := reached.exitWithdrawableOrder genesis u (Array.mem_of_getElem? atM)
    rw [unset] at order
    have far := UInt64.le_iff_toNat_le.mp order
    have bound := getCurrentEpoch_succ_lt_farFuture twoSlots m.state
    omega
  · have wait := reached.exit_withdrawable_delay genesis i u atM unset
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat] at recentM
    omega

/-- An event of a step in the recent support of a key keeps its floor, less its debits. -/
private theorem step_floor {g x m n : ForkedBeaconState preset}
    (shared : Run config checks g x) (pre : Run config checks x m)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (step : Step config checks m n)
    (small : .glamsterdam ≤ n.fork → n.state.validators.data.size ≤ 2 ^ 40)
    (regime : .pectra ≤ m.fork ∨ n.fork < .pectra)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    (low : Nat) (lowCap : low ≤ (withdrawalMaxEffectiveBalance preset x.fork v).toNat) :
    ∀ e ∈ events, e.source ≠ .slashings → Recent i e.before →
      min low (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
        Apriori.Internal.floorPenaltyDebit i e +
          Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e := by
  intro e member ordinary recent
  have reached := shared.append pre
  have holds := (run_justified_separated reached genesis).1
  have plain := Apriori.Internal.no_crossing_of_regime_any_fork shared pre genesis caps step
    regime replayed e member
  have epoch := step_event_epoch reached genesis step replayed e member plain
  obtain ⟨u', atM', recentM⟩ :=
    (step_recent shared pre genesis caps step regime replayed i v found active e member).mp
      recent
  obtain ⟨u, atM, capLe⟩ := pre.validatorCap_mono caps i v found
  obtain rfl : u = u' := Option.some.inj (atM.symm.trans atM')
  obtain ⟨z, atN, -⟩ := (RegistryLifecycle.chainStep step.chainStep).validators i u atM
  -- The key is a validator index of the registry.
  have index : (UInt64.ofNat i).toNat = i :=
    toNat_toUInt64_of_indexable (run_justified_separated shared genesis).1.registryIndexable
      (Array.getElem?_eq_some_iff.mp found).1
  have retained := retained_of_recent reached genesis twoSlots delay atM recentM
  -- The floor is at most the cap of the key at the start of the step.
  have capped : max (min low (actualBalanceAt e.before (UInt64.ofNat i).toNat)) 0 ≤
      (withdrawalMaxEffectiveBalance preset m.fork u).toNat :=
    Nat.max_le.mpr ⟨(Nat.min_le_left _ _).trans (lowCap.trans (UInt64.le_iff_toNat_le.mp capLe)),
      Nat.zero_le _⟩
  have start : Apriori.Internal.FloorTrace
      (min low (actualBalanceAt e.before (UInt64.ofNat i).toNat)) 0 1
      ⟨actualBalanceAt e.before (UInt64.ofNat i).toNat, 0, 0, none⟩
      ⟨actualBalanceAt e.before (UInt64.ofNat i).toNat, 0, 0, none⟩ := .nil
  have trace := Apriori.Internal.FloorTrace.event_any_fork step caps small holds replayed e
    member ordinary plain (UInt64.ofNat i) u z (by rw [index]; exact atM)
    (by rw [index]; exact atN) (getCurrentEpoch m.state).toNat (by rw [epoch]; omega)
    (fun _ => by rw [epoch]) (.inr ⟨retained, by omega⟩) start rfl capped
  have floor := trace.balance_floor_general (Nat.le_add_right_of_le (Nat.min_le_right _ _))
  simp only [Option.elim] at floor
  rw [index] at floor
  omega

/-- An event in the recent support of a key keeps any floor at most the caps of its sweeps.

From Gloas the payload of the parent may raise the cap before the sweep. -/
private theorem step_floor_capped {g x m n : ForkedBeaconState preset}
    (shared : Run config checks g x) (pre : Run config checks x m)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (step : Step config checks m n)
    (small : .glamsterdam ≤ n.fork → n.state.validators.data.size ≤ 2 ^ 40)
    (regime : .pectra ≤ m.fork ∨ n.fork < .pectra)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) (low : Nat) :
    ∀ e ∈ events, e.source ≠ .slashings → Recent i e.before →
      ((e.source = .withdrawals ∨ e.source = .excess) →
        ∀ w, e.before.state.validators.data[i]? = some w →
          low ≤ (withdrawalMaxEffectiveBalance preset e.before.fork w).toNat) →
      min low (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
        Apriori.Internal.floorPenaltyDebit i e +
          Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e := by
  intro e member ordinary recent lowCap
  have reached := shared.append pre
  have holds := (run_justified_separated reached genesis).1
  have plain := Apriori.Internal.no_crossing_of_regime_any_fork shared pre genesis caps step
    regime replayed e member
  have epoch := step_event_epoch reached genesis step replayed e member plain
  obtain ⟨u, atM, recentM⟩ :=
    (step_recent shared pre genesis caps step regime replayed i v found active e member).mp
      recent
  obtain ⟨z, atN, -⟩ := (RegistryLifecycle.chainStep step.chainStep).validators i u atM
  -- The key is a validator index of the registry.
  have index : (UInt64.ofNat i).toNat = i :=
    toNat_toUInt64_of_indexable (run_justified_separated shared genesis).1.registryIndexable
      (Array.getElem?_eq_some_iff.mp found).1
  have retained := retained_of_recent reached genesis twoSlots delay atM recentM
  have sites := step.balanceEvents_sites_any_fork holds caps.compounding replayed e member
  have inside := (Array.getElem?_eq_some_iff.mp atM).1
  have floorLe := Nat.min_le_right low (actualBalanceAt e.before i)
  cases source : e.source with
  | slashings => exact absurd source ordinary
  | crossing => exact absurd source plain
  | withdrawals =>
    -- The sweep pays at most down to the cap of the key at the sweep.
    obtain ⟨w, read, -, floor⟩ := Apriori.Internal.withdrawal_site_floor step caps small holds
      replayed e member source (UInt64.ofNat i) u z (by rw [index]; exact atM)
      (by rw [index]; exact atN) (getCurrentEpoch m.state).toNat (by rw [epoch]; omega)
      (.inr ⟨retained, by omega⟩)
    rw [index] at read floor
    have lowW := lowCap (.inl source) w read
    have none : Apriori.Internal.floorPenaltyDebit i e = 0 := by
      simp [Apriori.Internal.floorPenaltyDebit, Apriori.Internal.penaltyDebit, source]
    omega
  | excess =>
    -- A capped request stops at the activation balance, at least the cap of the key.
    rcases step.balanceEvents_excess_cap holds replayed e member source i with
      unchanged | ⟨capped, bound⟩
    · omega
    · obtain ⟨w, read, -⟩ := recent
      have top := UInt64.le_iff_toNat_le.mp (bound w read)
      have lowW := lowCap (.inr source) w read
      rw [capped]
      omega
  | penalties | inactivity | sync =>
    -- The penalty debit pays the whole loss.
    simp only [Apriori.Internal.floorPenaltyDebit, Apriori.Internal.penaltyDebit, source]
    simp
    omega
  | rewards | deposits =>
    have rise := sites.2.2.2.1 (by simp [source]) i inside
    omega
  | consolidations =>
    -- A key that cannot withdraw next epoch keeps its balance through pending consolidations.
    obtain ⟨w, read, arm⟩ := step.consolidation_withdrawable holds (by omega) replayed member
      source i u atM
    have waiting : getCurrentEpoch e.before.state + 1 < w.withdrawableEpoch := by
      apply UInt64.lt_iff_toNat_lt.mpr
      rw [UInt64.toNat_add]
      simp only [UInt64.reduceToNat]
      refine (Nat.mod_le _ _).trans_lt ?_
      rcases arm with same | late
      · rw [same, epoch]
        omega
      · omega
    have rise := sites.2.2.2.2.1 source i w read (.inr waiting)
    omega

/-- A key recent at the end of a step was recent at its start. -/
private theorem run_recent_back {x m n : ForkedBeaconState preset}
    (pre : Run config checks x m) (step : Step config checks m n)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    Recent i n → Recent i m := by
  rintro ⟨z, atN, recent⟩
  obtain ⟨u, atM, vu⟩ := pre.registryLifecycle.validators i v found
  obtain ⟨z', atN', uz⟩ := (RegistryLifecycle.chainStep step.chainStep).validators i u atM
  obtain rfl : z = z' := Option.some.inj (atN.symm.trans atN')
  exact ⟨u, atM, recent_between_of_active x.state m.state n.state v u z vu uz
    (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps))
    (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le) active recent⟩

/-- The events of a run are linked, leave the support for good and keep the floor inside it. -/
private theorem run_walk {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (high : Nat)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    (low : Nat) (lowCap : low ≤ (withdrawalMaxEffectiveBalance preset x.fork v).toNat) :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      (.glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40) →
      (.pectra ≤ x.fork ∨ y.fork < .pectra) → (getCurrentEpoch y.state).toNat ≤ high + 1 →
      ∀ {events : List (BalanceEvent preset)}, tail.balanceEvents high = .ok events →
        Linked i (actualBalanceAt x i) (actualBalanceAt y i) events ∧
        events.Pairwise (fun a d => ¬ Recent i a.before → ¬ Recent i d.before) ∧
        (∀ e ∈ events, ¬ Recent i e.before → ¬ Recent i y) ∧
        (∀ e ∈ events, e.source ≠ .slashings → Recent i e.before →
          min low (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
            Apriori.Internal.floorPenaltyDebit i e +
              Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e) ∧
        -- A floor below the cap of each sweep at its start is kept too.
        ∀ low', ∀ e ∈ events, e.source ≠ .slashings → Recent i e.before →
          ((e.source = .withdrawals ∨ e.source = .excess) →
            ∀ w, e.before.state.validators.data[i]? = some w →
              low' ≤ (withdrawalMaxEffectiveBalance preset e.before.fork w).toNat) →
          min low' (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
            Apriori.Internal.floorPenaltyDebit i e +
              Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e := by
  intro y tail
  induction tail with
  | nil =>
    intro _ _ _ events replayed
    cases replayed
    exact ⟨rfl, .nil, by simp, by simp, by simp⟩
  | @snoc m n pre step ih =>
    intro small regime endEpoch events replayed
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    -- The registry room holds at the start of the step, since the registry only grows.
    have mSmall : .glamsterdam ≤ m.fork → m.state.validators.data.size ≤ 2 ^ 40 := fun later =>
      step.chainStep.registryGrows.trans (small (Nat.le_trans later step.chainStep.fork_le))
    obtain ⟨linked, order, gone, floors, capped⟩ := ih mSmall
      (regime.imp_right (Nat.lt_of_le_of_lt step.chainStep.fork_le)) selected priorOk
    have stepRegime : .pectra ≤ m.fork ∨ n.fork < .pectra :=
      regime.imp_left fun electra => Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    have recent := step_recent shared pre genesis caps step stepRegime addedOk i v found active
    have back := run_recent_back pre step i v found active
    refine ⟨linked.append (step_linked_any_fork step addedOk i), ?_, ?_, ?_, ?_⟩
    · refine List.pairwise_append.mpr ⟨order,
        List.pairwise_of_forall_mem_list fun a one d two out => ?_,
        fun a one d two out => ?_⟩
      · exact fun later => out ((recent a one).mpr ((recent d two).mp later))
      · exact fun later => gone a one out ((recent d two).mp later)
    · intro e member out later
      rcases List.mem_append.mp member with old | new
      · exact gone e old out (back later)
      · exact out ((recent e new).mpr (back later))
    · intro e member
      rcases List.mem_append.mp member with old | new
      · exact floors e old
      · exact step_floor shared pre genesis caps twoSlots delay step small stepRegime addedOk i v
          found active low lowCap e new
    · intro low' e member
      rcases List.mem_append.mp member with old | new
      · exact capped low' e old
      · exact step_floor_capped shared pre genesis caps twoSlots delay step small stepRegime
          addedOk i v found active low' e new

/-- Events linked over two lists are linked over each, through a common balance. -/
private theorem linked_split {i : Nat} :
    ∀ {b c : Nat} (first : List (BalanceEvent preset)) {second : List (BalanceEvent preset)},
      Linked i b c (first ++ second) → ∃ mid, Linked i b mid first ∧ Linked i mid c second
  | b, _, [], _, linked => ⟨b, rfl, linked⟩
  | _, _, _ :: rest, _, linked => by
    obtain ⟨mid, one, two⟩ := linked_split rest linked.2
    exact ⟨mid, ⟨linked.1, one⟩, two⟩

/-- Over linked events in the recent support, the running value stays at least the balance. -/
private theorem linked_value {i : Nat} :
    ∀ {b c : Nat} {events : List (BalanceEvent preset)}, Linked i b c events →
      (∀ e ∈ events, Recent i e.before) →
      c + (events.map (referenceDebit i)).sum ≤ b + (events.map (escapeCredit i)).sum
  | _, _, [], linked, _ => by
    change _ = _ at linked
    simp [linked]
  | _, _, e :: rest, linked, recent => by
    obtain ⟨start, linkedRest⟩ := linked
    have later := linked_value linkedRest fun d member => recent d (List.mem_cons_of_mem _ member)
    simp only [List.map_cons, List.sum_cons]
    by_cases slash : e.source = .slashings
    · -- A slashing credits the rise of the balance and debits nothing.
      obtain ⟨debit, credit⟩ := reference_zero i e (.inl slash)
      have paid : escapeCredit i e = actualBalanceAt e.after i - actualBalanceAt e.before i := by
        simp [escapeCredit, slashingCredit, slash, coverageDelta, credit]
      omega
    · -- Another event moves the running value with the balance.
      obtain ⟨debit, credit⟩ := reference_live i e slash (recent e List.mem_cons_self)
      have escape : escapeCredit i e = referenceCredit i e := by
        simp [escapeCredit, slashingCredit, slash]
      omega

/-- The net fall over a list is at most its running drop. -/
private theorem sum_le_runningDrop {debit credit : BalanceEvent preset → Nat} :
    ∀ events : List (BalanceEvent preset),
      (events.map debit).sum ≤ runningDrop debit credit events + (events.map credit).sum
  | [] => Nat.zero_le _
  | e :: rest => by
    have later := sum_le_runningDrop (debit := debit) (credit := credit) rest
    simp only [List.map_cons, List.sum_cons, runningDrop]
    omega

/-- Each cap of a key is a whole number of increments. -/
private theorem cap_aligned (aligned : MaxEffectiveBalancesAligned preset) (fork : Fork)
    (w : Validator) :
    (withdrawalMaxEffectiveBalance preset fork w).toNat %
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
  obtain ⟨one, two, three⟩ := aligned
  unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
  split
  · split
    · simpa [UInt64.toNat_mod] using congrArg UInt64.toNat three
    · simpa [UInt64.toNat_mod] using congrArg UInt64.toNat two
  · simpa [UInt64.toNat_mod] using congrArg UInt64.toNat one

/-- With the Gloas flag, the drop of a key active at `x` below its floor fits its debits. -/
theorem escapeDrop_le_floorWith {gloas : Bool} {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    -- An epoch has at least two slots, so no epoch of the window reaches the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    escapeDrop i events ≤
      (actualBalanceAt x i - min (effectiveAt x i) (actualBalanceAt x i)) +
        (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
        (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum := by
  have regime := Apriori.Internal.regime_of_supportedWith shared tail supported
  obtain ⟨genesis, -, caps, -, -, endEpoch, guard, small⟩ := supported
  obtain ⟨_, _, _, _, _, _, _, _, _, delay, _⟩ := guard
  -- The floor is at most the effective balance, so at most the cap of the key.
  have lowCap : min (effectiveAt x i) (actualBalanceAt x i) ≤
      (withdrawalMaxEffectiveBalance preset x.fork v).toNat :=
    (Nat.min_le_left _ _).trans
      (Apriori.Internal.effectiveAt_le_withdrawalMax shared genesis caps found)
  obtain ⟨linked, order, -, floors, -⟩ := run_walk shared genesis caps twoSlots delay high i v found
    active _ lowCap tail small regime endEpoch replayed
  simpa using walk i _ events (actualBalanceAt x i) (actualBalanceAt y i) 0
    (Nat.min_le_right _ _) linked order floors

/-- With the Gloas flag, an escape of a key active at `x` costs more than one increment. -/
theorem increment_lt_debits_of_escapesWith {gloas : Bool} {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    -- An epoch has at least two slots, so no epoch of the window reaches the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The preset keeps one increment within the upward band of hysteresis.
    (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    (escaped : Escapes x i events) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
        (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum := by
  have regime := Apriori.Internal.regime_of_supportedWith shared tail supported
  obtain ⟨genesis, -, caps, aligned, -, endEpoch, guard, small⟩ := supported
  obtain ⟨_, _, _, _, _, _, _, _, _, delay, _⟩ := guard
  obtain ⟨positive, within⟩ := bands
  have lowCap : min (effectiveAt x i) (actualBalanceAt x i) ≤
      (withdrawalMaxEffectiveBalance preset x.fork v).toNat :=
    (Nat.min_le_left _ _).trans
      (Apriori.Internal.effectiveAt_le_withdrawalMax shared genesis caps found)
  obtain ⟨linked, order, -, -, capped⟩ := run_walk shared genesis caps twoSlots delay high i v
    found active _ lowCap tail small regime endEpoch replayed
  obtain ⟨peak, trough, ordered, inside, top, bottom, sweeps⟩ := escaped
  -- The effective balance at `x` is a whole number of increments.
  have alignedE : effectiveAt x i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
    have whole := reachable_effective_alignment shared genesis aligned v
      (by simpa using Array.mem_of_getElem? found)
    simpa [effectiveAt, found] using whole
  -- The segment from the peak to the trough.
  let seg := (events.drop peak).take (trough + 1 - peak)
  have whole : events.take (trough + 1) = events.take peak ++ seg := by
    have split := List.take_add (l := events) (i := peak) (j := trough + 1 - peak)
    rwa [Nat.add_sub_cancel' (by omega)] at split
  have shape : events = events.take peak ++ (seg ++ events.drop (trough + 1)) := by
    rw [← List.append_assoc, ← whole, List.take_append_drop]
  have sub : seg.Sublist events := (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have segIndex : ∀ e ∈ seg, ∃ n, peak ≤ n ∧ n ≤ trough ∧ events[n]? = some e := by
    intro e member
    obtain ⟨k, bound, rfl⟩ := List.getElem_of_mem member
    simp only [seg, List.length_take, List.length_drop] at bound
    exact ⟨peak + k, by omega, by omega, by simp [seg]⟩
  -- The sums over the events split at the peak and after the trough.
  have sums (f : BalanceEvent preset → Nat) : (events.map f).sum =
      ((events.take peak).map f).sum + ((seg.map f).sum +
        ((events.drop (trough + 1)).map f).sum) := by
    conv_lhs => rw [shape]
    simp only [List.map_append, List.sum_append]
  have segSums (f : BalanceEvent preset → Nat) : ((events.take (trough + 1)).map f).sum =
      ((events.take peak).map f).sum + (seg.map f).sum := by
    rw [whole, List.map_append, List.sum_append]
  rw [segSums, segSums] at bottom
  rw [sums, sums]
  by_cases recent : Recent i events[peak].before
  · -- In the support at the peak, the key was in it before, so its value is at least its balance.
    have before : ∀ e ∈ events.take peak, Recent i e.before := by
      intro e member
      obtain ⟨k, bound, rfl⟩ := List.getElem_of_mem member
      simp only [List.length_take] at bound
      simp only [List.getElem_take]
      by_contra out
      exact List.pairwise_iff_getElem.mp order k peak (by omega) (by omega) (by omega) out recent
    rw [shape] at linked
    obtain ⟨mid, first, rest⟩ := linked_split _ linked
    obtain ⟨_, middle, -⟩ := linked_split seg rest
    have value := linked_value first before
    -- Each sweep of the segment stops at a cap at least one increment above the floor.
    have floors : ∀ e ∈ seg, e.source ≠ .slashings → Recent i e.before →
        min (effectiveAt x i + preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
          (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
            Apriori.Internal.floorPenaltyDebit i e +
              Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e := by
      intro e member ordinary live
      obtain ⟨n, lo, hi, read⟩ := segIndex e member
      refine capped _ e (List.mem_of_getElem? read) ordinary live fun kind w atW => ?_
      have above := sweeps n e lo hi read kind w atW
      have alignedCap := cap_aligned aligned e.before.fork w
      obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero alignedE
      obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero alignedCap
      rw [ha, hb] at above ⊢
      have lt := Nat.lt_of_mul_lt_mul_left above
      calc _ = preset.EFFECTIVE_BALANCE_INCREMENT.toNat * (a + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ lt
    have walked := walk i (effectiveAt x i + preset.EFFECTIVE_BALANCE_INCREMENT.toNat) seg mid _
      (effectiveAt x i + preset.EFFECTIVE_BALANCE_INCREMENT.toNat - mid) (by omega) middle
      (order.sublist sub) floors
    have lower : (seg.map (referenceDebit i)).sum ≤ escapeDrop i seg +
        (seg.map (escapeCredit i)).sum := sum_le_runningDrop seg
    generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat = inc at *
    omega
  · -- Out of the support at the peak, the segment debits nothing, so the value cannot fall.
    have none : (seg.map (referenceDebit i)).sum = 0 := by
      refine List.sum_eq_zero fun d member => ?_
      obtain ⟨e, kept, rfl⟩ := List.mem_map.mp member
      obtain ⟨n, lo, hi, read⟩ := segIndex e kept
      have bound : n < events.length := by omega
      obtain rfl : events[n] = e := by simpa [bound] using read
      refine (reference_zero i _ (.inr ?_)).1
      rcases Nat.lt_or_eq_of_le lo with later | rfl
      · exact List.pairwise_iff_getElem.mp order peak n (by omega) bound later recent
      · exact recent
    omega

/-- Two sums over lists commute. -/
private theorem sum_map_sum_comm {α β : Type} (l : List α) (m : List β) (f : α → β → Nat) :
    (l.map fun a => (m.map (f a)).sum).sum = (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction m with
  | nil => simp
  | cons b rest ih => simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]

/-- A sum over the indices active at `x` is a sum over their positions. -/
private theorem active_sum_eq (x : ForkedBeaconState preset) (indexable : x.state.RegistryIndexable)
    (f : Nat → Nat) :
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i => f i.toNat).sum =
      ∑ n ∈ ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map
        UInt64.toNat).toFinset, f n := by
  have sorted := getActiveValidatorIndices_sorted_of_indexable indexable (getCurrentEpoch x.state)
  -- Strictly increasing positions are distinct.
  have unique : ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map
      UInt64.toNat).Nodup :=
    (sorted.map UInt64.toNat fun _ _ less => UInt64.lt_iff_toNat_lt.mp less).imp
      fun less => Nat.ne_of_lt less
  rw [List.sum_toFinset _ unique, List.map_map]
  rfl

/-- A position of an index active at `x` holds a validator active at `x`. -/
private theorem active_position (x : ForkedBeaconState preset)
    (indexable : x.state.RegistryIndexable)
    {n : Nat} (member : n ∈ ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map
      UInt64.toNat).toFinset) :
    ∃ v, x.state.validators.data[n]? = some v ∧
      isActiveValidator v (getCurrentEpoch x.state) = true := by
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  exact (mem_getActiveValidatorIndices_of_indexable indexable).mp inside

/-- The penalty debit of a key that is unslashed at `x`, and zero for any other key. -/
private def unslashedPenaltyDebit (x : ForkedBeaconState preset) (n : Nat) :
    BalanceEvent preset → Nat := fun e =>
  if (x.state.validators.data[n]?.map (·.slashed)).getD true then 0
    else Apriori.Internal.floorPenaltyDebit n e

/-- For a key unslashed at `x`, it is the penalty debit. -/
private theorem unslashedPenaltyDebit_eq {x : ForkedBeaconState preset} {n : Nat} {v : Validator}
    (found : x.state.validators.data[n]? = some v) (unslashed : v.slashed = false) :
    unslashedPenaltyDebit x n = Apriori.Internal.floorPenaltyDebit n := by
  funext e
  simp [unslashedPenaltyDebit, found, unslashed]

/-- The charge of an active key: a multiple of its slack and debits, plus its debits. -/
private theorem keyLoss_le_debits {gloas : Bool} {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    keyLoss x i events ≤
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) *
          ((effectiveAt x i - actualBalanceAt x i) +
            (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
            (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum) +
        ((events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
          (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum) := by
  obtain ⟨-, -, -, -, -, -, guard, -⟩ := id supported
  have positive : 0 < preset.downwardBand := guard.2.2.2.2.2.1
  have floor := escapeDrop_le_floorWith shared tail supported twoSlots replayed i v found active
  have paid := increment_lt_debits_of_escapesWith shared tail supported twoSlots bands replayed i
    v found active
  -- One increment is less than the multiple of the band above it.
  have above := Nat.lt_mul_div_succ preset.EFFECTIVE_BALANCE_INCREMENT.toNat positive
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand = q at above ⊢
  generalize (events.map (Apriori.Internal.floorPenaltyDebit i)).sum = P at paid floor ⊢
  generalize (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum = Q
    at paid floor ⊢
  -- The deficit is at most the slack and the debits.
  have deficit : effectiveAt x i + escapeDrop i events - actualBalanceAt x i ≤
      (effectiveAt x i - actualBalanceAt x i) + P + Q := by
    omega
  unfold keyLoss
  generalize effectiveAt x i + escapeDrop i events - actualBalanceAt x i = d at deficit ⊢
  generalize (effectiveAt x i - actualBalanceAt x i) + P + Q = S at deficit ⊢
  have spread : (q + 2) * S = (q + 1) * S + S := by ring
  rw [spread]
  dsimp only
  split_ifs with zero band
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · by_cases low : d ≤ preset.downwardBand
    · -- Inside the downward band, the key escaped, and its debits pay the increment.
      have escaped : Escapes x i events := Classical.byContradiction fun calm => band ⟨low, calm⟩
      have more := paid escaped
      omega
    · -- Below the downward band, the multiple of the deficit covers the increment.
      have grows : preset.downwardBand * (q + 1) ≤ (q + 1) * S := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      omega

/-- From Electra, the penalties of the unslashed keys active at `x` fit the window. -/
private theorem active_penalties_le {gloas : Bool} {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (electra : .pectra ≤ x.fork)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      (events.map (unslashedPenaltyDebit x i.toNat)).sum).sum ≤
      Apriori.windowPenaltiesWith (config := config) gloas x high (driftHorizon x high + 1) := by
  obtain ⟨-, -, -, -, -, endEpoch, -, -⟩ := id supported
  rw [sum_map_sum_comm _ events fun (i : ValidatorIndex) => unslashedPenaltyDebit x i.toNat]
  have horizon : Apriori.Internal.ix x y + 1 ≤ driftHorizon x high + 1 := by
    unfold Apriori.Internal.ix driftHorizon
    omega
  exact (Apriori.Internal.penaltyProducer_electraWith shared tail high gloas supported twoSlots
    electra events replayed).trans (Apriori.Internal.penalties_monotoneWith gloas x high horizon)

/-- From Electra, the pending partials of the keys active at `x` fit the withdrawal budget. -/
private theorem active_partials_le {gloas : Bool} {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (electra : .pectra ≤ x.fork)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    ((getActiveValidatorIndices x.state (getCurrentEpoch x.state)).map fun i =>
      (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i.toNat))).sum).sum ≤
      Apriori.withdrawalBudgetWith (config := config) gloas x high := by
  obtain ⟨genesis, parameters, caps, aligned, flag, endEpoch, guard, small⟩ := id supported
  have xIndexable := (run_justified_separated shared genesis).1.registryIndexable
  rw [active_sum_eq x xIndexable fun n =>
    (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat n))).sum]
  refine (Apriori.Internal.stopped_partial_occurrences_any_fork shared genesis tail endEpoch
    replayed _ (fun _ => events) (fun n member => ?_) fun _ _ => List.prefix_refl _).trans ?_
  · obtain ⟨v, found, _⟩ := active_position x xIndexable member
    exact (Array.getElem?_eq_some_iff.mp found).1
  have unit := Apriori.Internal.ceiling_unit_of_guardWith shared genesis aligned electra guard
  exact Apriori.Internal.run_partials_le_paid_of_endpoint_floorOn shared genesis tail electra
    gloas flag high endEpoch guard aligned unit
    (fun head headFlag within found read =>
      Apriori.Internal.otherCredit_le_allowanceWith_electra shared genesis head caps aligned
        electra gloas headFlag twoSlots high within guard read)
    (fun head rest headFlag before total read =>
      Apriori.Internal.floor_all_runs_electraWith shared genesis parameters caps aligned gloas
        guard electra twoSlots head headFlag
        (fun later => (registryGrows_of_chainSteps rest.chainSteps).trans
          (small (Nat.le_trans later (fork_le_of_chainSteps rest.chainSteps))))
        (by omega) total read)
    replayed

/-- With the Gloas flag, the losses of the unslashed keys active at `x` fit the budget. -/
theorem lossCorrection_le_lossBudgetWith {gloas : Bool} {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    -- An epoch has at least two slots, so no epoch of the window reaches the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The preset keeps one increment within the upward band of hysteresis.
    (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    lossCorrection x events ≤ lossBudgetWith (config := config) gloas x high := by
  obtain ⟨genesis, parameters, caps, aligned, -, endEpoch, guard, -⟩ := id supported
  by_cases pre : x.fork < .pectra
  · -- Before Electra the branch ends before Electra, and the budget does not read the flag.
    have early : y.fork < .pectra :=
      (Apriori.Internal.regime_of_supportedWith shared tail supported).resolve_left
        (Nat.not_le_of_gt pre)
    have bound := lossCorrection_le_lossBudget shared tail
      ⟨genesis, parameters, caps, aligned, Nat.lt_trans early (by decide), endEpoch,
        (Apriori.aprioriGuardAtWith_iff_false_of_pre gloas pre).mp guard⟩ twoSlots bands replayed
    unfold lossBudgetWith
    rw [Apriori.windowPenaltiesWith_eq_false_of_pre gloas pre guard,
      Apriori.withdrawalBudgetWith_eq_false_of_pre gloas pre guard]
    exact bound
  have electra : .pectra ≤ x.fork := Nat.le_of_not_lt pre
  have xIndexable := (run_justified_separated shared genesis).1.registryIndexable
  let paid : Nat → Nat := fun n =>
    (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat n))).sum
  -- Each charge fits the slack and debits of its key.
  have each : ∀ i ∈ getActiveValidatorIndices x.state (getCurrentEpoch x.state),
      (match x.state.validators.data[i.toNat]? with
        | none => 0
        | some v => if v.slashed then 0 else keyLoss x i.toNat events) ≤
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat / preset.downwardBand + 2) *
          ((effectiveAt x i.toNat - actualBalanceAt x i.toNat) +
            (events.map (unslashedPenaltyDebit x i.toNat)).sum + paid i.toNat) +
        ((events.map (unslashedPenaltyDebit x i.toNat)).sum + paid i.toNat) := by
    intro i member
    obtain ⟨v, found, active⟩ :=
      (mem_getActiveValidatorIndices_of_indexable xIndexable).mp member
    cases slashed : v.slashed
    · have bound := keyLoss_le_debits shared tail supported twoSlots bands replayed i.toNat v
        found active
      rw [unslashedPenaltyDebit_eq found slashed]
      simpa only [paid, found, slashed, Option.map_some, Option.getD_some,
        Bool.false_eq_true, ↓reduceIte] using bound
    · simp only [found, slashed, ↓reduceIte]
      exact Nat.zero_le _
  have penalties := active_penalties_le shared tail supported twoSlots electra replayed
  have partials := active_partials_le shared tail supported twoSlots electra replayed
  -- Sum the charges of the keys and split the sum by budget.
  unfold lossCorrection
  refine (List.sum_le_sum each).trans ?_
  simp only [List.sum_map_add, List.sum_map_mul_left]
  unfold lossBudgetWith Apriori.startSlack
  gcongr

/-- A run from `x` has a prefix that ends by epoch `high + 2`.

It is no later in fork and its registry is no larger.

The events of the run up to `high` are those of the prefix up to `high + 1`. -/
private theorem exists_cut_balanceEvents {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (high : Nat)
    (start : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    ∃ (m : ForkedBeaconState preset) (pre : Run config checks x m),
      m.fork ≤ y.fork ∧ m.state.validators.data.size ≤ y.state.validators.data.size ∧
        (getCurrentEpoch m.state).toNat ≤ high + 2 ∧
        pre.balanceEvents (high + 1) = tail.balanceEvents high := by
  induction tail with
  | nil => exact ⟨x, .nil, Nat.le_refl _, Nat.le_refl _, by omega, rfl⟩
  | @snoc m n pre step ih =>
    by_cases inside : (getCurrentEpoch m.state).toNat ≤ high + 1
    · -- The step starts by epoch `high + 1`, so both horizons read it.
      refine ⟨n, pre.snoc step, Nat.le_refl _, Nat.le_refl _,
        step.chainStep.epoch_le_succ.trans (by omega), ?_⟩
      have later : (getCurrentEpoch m.state).toNat ≤ high + 1 + 1 := by omega
      have same := Apriori.Internal.balanceEvents_eq_of_endpoint_le pre inside later
      simp only [Run.balanceEvents, ← same, inside, later, ↓reduceIte]
    · -- The step starts after epoch `high + 1`, so the horizon `high` drops it.
      obtain ⟨k, cut, forkLe, sizeLe, endEpoch, same⟩ := ih
      refine ⟨k, cut, Nat.le_trans forkLe step.chainStep.fork_le,
        sizeLe.trans step.chainStep.registryGrows, endEpoch, ?_⟩
      simp only [same, Run.balanceEvents, inside, ↓reduceIte, bind_pure]

/-- Under the flagged guard, the losses read up to `high` fit the budget at `high + 1`. -/
theorem lossCorrection_le_lossBudgetWith_of_guard {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (genesis : Genesis (config := config) (checks := checks) g) (parameters : Parameters preset)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    -- With the Gloas flag off, the run ends before Gloas.
    (gloas : Bool) (flag : gloas = false → y.fork < .glamsterdam)
    -- From Gloas, the registry at `y` has at most `2^40` keys, the flag of a builder index.
    (room : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The run starts by epoch `high + 1`.
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1)
    -- The guard of the window, one epoch longer than the events read.
    (guard : Apriori.aprioriGuardAtWith config gloas x (high + 1))
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    lossCorrection x events ≤ lossBudgetWith (config := config) gloas x (high + 1) := by
  -- Cut the run after its last step that starts by epoch `high + 1`.
  obtain ⟨m, pre, forkLe, sizeLe, endEpoch, same⟩ :=
    exists_cut_balanceEvents tail high startEpoch
  exact lossCorrection_le_lossBudgetWith shared pre
    ⟨genesis, parameters, caps, aligned, fun off => Nat.lt_of_le_of_lt forkLe (flag off),
      endEpoch, guard, fun later => sizeLe.trans (room (Nat.le_trans later forkLe))⟩
    twoSlots bands (same.trans replayed)

end

end EthLib.Consensus.DirectSafety
