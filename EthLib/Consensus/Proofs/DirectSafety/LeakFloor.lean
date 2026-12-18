module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Common
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Ceiling
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Contracts.Cohorts

/-!
# The floor of a reference key

A key active at `x` has a floor: the smaller of its balance and its effective balance at `x`.

Its running value falls below that floor by at most its penalties and pending partial withdrawals.

An escape of the key costs those debits more than one increment.

Both hold at every fork with the Gloas flag, also past Gloas.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Classical

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

open EthLib.Consensus.DirectSafety.Internal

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
    -- The events, the balances `b` and `c` of the key at their ends, and a slack `K`.
    ∀ (events : List (BalanceEvent preset)) (b c K : Nat),
      -- The floor `low` is at most `b + K`.
      low ≤ b + K →
      -- The events link the balances of the key from `b` to `c`.
      Linked i b c events →
      -- Once an event starts out of the recent support of the key, every later one does too.
      events.Pairwise (fun a d => ¬ Recent i a.before → ¬ Recent i d.before) →
      -- Each event in the support and not a slashing keeps the floor, less its debits.
      (∀ e ∈ events, e.source ≠ .slashings → Recent i e.before →
        min low (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
          Apriori.Internal.floorPenaltyDebit i e +
            Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e) →
      -- The escape drop of the key is at most `b + K - low` plus its debits.
      escapeDrop i events ≤ (b + K - low) +
        -- It adds the penalty debits of the key over the events.
        (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
        -- It adds the partial withdrawal debits of the key over the events.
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
    -- The step does not cross the upgrade to PQ.
    (within : PqUncrossed m.fork n.fork)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    (e : BalanceEvent preset) (member : e ∈ events) (plain : e.source ≠ .crossing) :
    getCurrentEpoch e.before.state = getCurrentEpoch m.state := by
  obtain ⟨-, -, -, -, -, lower, upper⟩ := replay_event_provenance_any_fork reached
    (Run.nil.snoc step) genesis within _ (Nat.le_succ _) events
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
    -- A run from `g` to `x`, and a run from `x` to `m`.
    (shared : Run config checks g x) (pre : Run config checks x m)
    -- The run starts at a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- A step from `m` to `n`.
    (step : Step config checks m n)
    -- The step does not cross into Electra: it starts from Electra, or ends before it.
    (regime : .pectra ≤ m.fork ∨ n.fork < .pectra)
    -- The run does not cross the upgrade to PQ.
    (within : PqUncrossed x.fork n.fork)
    -- The step replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The index `i` holds the validator `v` at `x`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- That validator is active at the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    -- Each event starts in the recent support of the key exactly when the step does.
    ∀ e ∈ events, (Recent i e.before ↔ Recent i m) := by
  have holds := (run_justified_separated (shared.append pre) genesis).1
  have stepWithin := within.suffix (fork_le_of_chainSteps pre.chainSteps)
  intro e member
  have plain := Apriori.Internal.no_crossing_of_regime_any_fork shared pre genesis caps step
    regime stepWithin replayed e member
  have epoch := step_event_epoch (shared.append pre) genesis step stepWithin replayed e member
    plain
  have previous : getPreviousEpoch e.before.state = getPreviousEpoch m.state := by
    simp only [getPreviousEpoch, epoch]
  obtain ⟨-, -, -, -, -, -, -, -, toBefore, during, toEnd, -⟩ :=
    step.balanceEvents_sites_any_fork stepWithin holds caps.compounding replayed e member
  obtain ⟨u, atM, vu⟩ :=
    (pre.registryLifecycle (within.prefix step.chainStep.fork_le)).validators i v found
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
    have kept := step.chainStep.activeKept stepWithin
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
    -- A run from `g` to `m`.
    (reached : Run config checks g m)
    -- The run starts at a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The withdrawability delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From PQ the two withdrawal delays are in order.
    (delays : .pq ≤ m.fork → config.WithdrawalDelaysOrdered)
    -- The index `i` holds the validator `u` at `m`.
    {i : Nat} {u : Validator} (atM : m.state.validators.data[i]? = some u)
    -- That validator is active at the current or the previous epoch of `m`.
    (recentM : isActiveValidator u (getCurrentEpoch m.state) = true ∨
      isActiveValidator u (getPreviousEpoch m.state) = true) :
    -- Its withdrawable epoch is after the epoch after the current one.
    (getCurrentEpoch m.state).toNat + 1 < u.withdrawableEpoch.toNat := by
  by_cases unset : u.exitEpoch = FAR_FUTURE_EPOCH
  · have order := reached.exitWithdrawableOrder genesis u (Array.mem_of_getElem? atM)
    rw [unset] at order
    have far := UInt64.le_iff_toNat_le.mp order
    have bound := getCurrentEpoch_succ_lt_farFuture twoSlots m.state
    omega
  · have wait := reached.exit_withdrawable_delay genesis delays i u atM unset
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat] at recentM
    omega

/-- An event of a step in the recent support of a key keeps its floor, less its debits. -/
private theorem step_floor {g x m n : ForkedBeaconState preset}
    -- A run from `g` to `x`, and a run from `x` to `m`.
    (shared : Run config checks g x) (pre : Run config checks x m)
    -- The run starts at a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The withdrawability delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- A step from `m` to `n`.
    (step : Step config checks m n)
    -- From Gloas, the registry at `n` has at most `2^40` entries.
    (small : .glamsterdam ≤ n.fork → n.state.validators.data.size ≤ 2 ^ 40)
    -- The step does not cross into Electra: it starts from Electra, or ends before it.
    (regime : .pectra ≤ m.fork ∨ n.fork < .pectra)
    -- The run does not cross into PQ, and from PQ the two withdrawal delays are in order.
    (within : PqUncrossed x.fork n.fork) (delays : .pq ≤ m.fork → config.WithdrawalDelaysOrdered)
    -- The step replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The index `i` holds the validator `v` at `x`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- That validator is active at the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    -- The floor `low` is at most the cap on the effective balance of that validator at `x`.
    (low : Nat) (lowCap : low ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat) :
    -- Take an event that is not a slashing and starts in the recent support of the key.
    ∀ e ∈ events, e.source ≠ .slashings → Recent i e.before →
      -- The balance after it plus its debits is at least the floor, or the balance before if lower.
      min low (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
        Apriori.Internal.floorPenaltyDebit i e +
          Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e := by
  intro e member ordinary recent
  have stepWithin := within.suffix (fork_le_of_chainSteps pre.chainSteps)
  have reached := shared.append pre
  have holds := (run_justified_separated reached genesis).1
  have plain := Apriori.Internal.no_crossing_of_regime_any_fork shared pre genesis caps step
    regime stepWithin replayed e member
  have epoch := step_event_epoch reached genesis step stepWithin replayed e member plain
  obtain ⟨u', atM', recentM⟩ :=
    (step_recent shared pre genesis caps step regime within replayed i v found active e
      member).mp
      recent
  obtain ⟨u, atM, capLe⟩ := pre.validatorCap_mono caps i v found
  obtain rfl : u = u' := Option.some.inj (atM.symm.trans atM')
  obtain ⟨z, atN, -⟩ :=
    (RegistryLifecycle.chainStep step.chainStep stepWithin).validators i u atM
  -- The key is a validator index of the registry.
  have index : (UInt64.ofNat i).toNat = i :=
    toNat_toUInt64_of_indexable (run_justified_separated shared genesis).1.registryIndexable
      (Array.getElem?_eq_some_iff.mp found).1
  have retained := retained_of_recent reached genesis twoSlots delay
    delays atM recentM
  -- The floor is at most the cap of the key at the start of the step.
  have capped : max (min low (actualBalanceAt e.before (UInt64.ofNat i).toNat)) 0 ≤
      (maxEffectiveBalanceAtFork preset m.fork u).toNat :=
    Nat.max_le.mpr ⟨(Nat.min_le_left _ _).trans (lowCap.trans (UInt64.le_iff_toNat_le.mp capLe)),
      Nat.zero_le _⟩
  have start : Apriori.Internal.FloorTrace
      (min low (actualBalanceAt e.before (UInt64.ofNat i).toNat)) 0 1
      ⟨actualBalanceAt e.before (UInt64.ofNat i).toNat, 0, 0, none⟩
      ⟨actualBalanceAt e.before (UInt64.ofNat i).toNat, 0, 0, none⟩ := .nil
  have trace := Apriori.Internal.FloorTrace.event_any_fork step caps small stepWithin holds
    replayed e member ordinary plain (UInt64.ofNat i) u z (by rw [index]; exact atM)
    (by rw [index]; exact atN) (getCurrentEpoch m.state).toNat (by rw [epoch]; omega)
    (fun _ => by rw [epoch]) (.inr ⟨retained, by omega⟩) start rfl capped
  have floor := trace.balance_floor_general (Nat.le_add_right_of_le (Nat.min_le_right _ _))
  simp only [Option.elim] at floor
  rw [index] at floor
  omega

/-- An event in the recent support of a key keeps any floor at most the caps of its sweeps. -/
private theorem step_floor_capped {g x m n : ForkedBeaconState preset}
    -- A run from `g` to `x`, and a run from `x` to `m`.
    (shared : Run config checks g x) (pre : Run config checks x m)
    -- The run starts at a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The withdrawability delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- A step from `m` to `n`.
    (step : Step config checks m n)
    -- From Gloas, the registry at `n` has at most `2^40` entries.
    (small : .glamsterdam ≤ n.fork → n.state.validators.data.size ≤ 2 ^ 40)
    -- The step does not cross into Electra: it starts from Electra, or ends before it.
    (regime : .pectra ≤ m.fork ∨ n.fork < .pectra)
    -- The run does not cross into PQ, and from PQ the two withdrawal delays are in order.
    (within : PqUncrossed x.fork n.fork) (delays : .pq ≤ m.fork → config.WithdrawalDelaysOrdered)
    -- The step replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    -- The index `i` holds the validator `v` at `x`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- That validator is active at the current epoch of `x`, and `low` is any floor.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) (low : Nat) :
    -- Take an event that is not a slashing and starts in the recent support of the key.
    ∀ e ∈ events, e.source ≠ .slashings → Recent i e.before →
      -- For a withdrawal or excess event, `low` is at most the cap of the key before it.
      ((e.source = .withdrawals ∨ e.source = .excess) →
        -- The cap is read before the event, since from Gloas the parent payload may raise it.
        ∀ w, e.before.state.validators.data[i]? = some w →
          low ≤ (maxEffectiveBalanceAtFork preset e.before.fork w).toNat) →
      -- The balance after it plus its debits is at least the floor, or the balance before if lower.
      min low (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
        Apriori.Internal.floorPenaltyDebit i e +
          Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e := by
  intro e member ordinary recent lowCap
  have stepWithin := within.suffix (fork_le_of_chainSteps pre.chainSteps)
  have reached := shared.append pre
  have holds := (run_justified_separated reached genesis).1
  have plain := Apriori.Internal.no_crossing_of_regime_any_fork shared pre genesis caps step
    regime stepWithin replayed e member
  have epoch := step_event_epoch reached genesis step stepWithin replayed e member plain
  obtain ⟨u, atM, recentM⟩ :=
    (step_recent shared pre genesis caps step regime within replayed i v found active e
      member).mp
      recent
  obtain ⟨z, atN, -⟩ :=
    (RegistryLifecycle.chainStep step.chainStep stepWithin).validators i u atM
  -- The key is a validator index of the registry.
  have index : (UInt64.ofNat i).toNat = i :=
    toNat_toUInt64_of_indexable (run_justified_separated shared genesis).1.registryIndexable
      (Array.getElem?_eq_some_iff.mp found).1
  have retained := retained_of_recent reached genesis twoSlots delay
    delays atM recentM
  have sites := step.balanceEvents_sites_any_fork stepWithin holds caps.compounding replayed e
    member
  have inside := (Array.getElem?_eq_some_iff.mp atM).1
  have floorLe := Nat.min_le_right low (actualBalanceAt e.before i)
  cases source : e.source with
  | slashings => exact absurd source ordinary
  | crossing => exact absurd source plain
  | withdrawals =>
    -- The sweep pays at most down to the cap of the key at the sweep.
    obtain ⟨w, read, -, floor⟩ :=
      Apriori.Internal.withdrawal_site_floor step caps small stepWithin
      holds replayed e member source (UInt64.ofNat i) u z (by rw [index]; exact atM)
      (by rw [index]; exact atN) (getCurrentEpoch m.state).toNat (by rw [epoch]; omega)
      (.inr ⟨retained, by omega⟩)
    rw [index] at read floor
    have lowW := lowCap (.inl source) w read
    have none : Apriori.Internal.floorPenaltyDebit i e = 0 := by
      simp [Apriori.Internal.floorPenaltyDebit, Apriori.Internal.penaltyDebit, source]
    omega
  | excess =>
    -- A capped request stops at the activation balance, at least the cap of the key.
    rcases step.balanceEvents_excess_cap stepWithin holds replayed e member
        source i with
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
    obtain ⟨w, read, arm⟩ := step.consolidation_withdrawable stepWithin holds (by omega)
      replayed member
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
    -- The run does not cross the upgrade to PQ.
    (within : PqUncrossed x.fork n.fork)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    Recent i n → Recent i m := by
  rintro ⟨z, atN, recent⟩
  obtain ⟨u, atM, vu⟩ :=
    (pre.registryLifecycle (within.prefix step.chainStep.fork_le)).validators i v found
  obtain ⟨z', atN', uz⟩ := (RegistryLifecycle.chainStep step.chainStep
    (within.suffix (fork_le_of_chainSteps pre.chainSteps))).validators i u atM
  obtain rfl : z = z' := Option.some.inj (atN.symm.trans atN')
  exact ⟨u, atM, recent_between_of_active x.state m.state n.state v u z vu uz
    (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps))
    (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le) active recent⟩

/-- The events of a run are linked, leave the support for good and keep the floor inside it. -/
private theorem run_walk {g x : ForkedBeaconState preset} (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The withdrawability delay is at least two epochs.
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (high : Nat)
    -- The validator at index `i` of `x` is `v`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator `v` is active at the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    -- The floor `low` is at most the effective-balance cap of `v` at the fork of `x`.
    (low : Nat) (lowCap : low ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat) :
    -- The facts below hold for every run `tail` from `x` to a state `y`.
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      -- From Gloas, the registry at `y` has at most `2^40` entries.
      (.glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40) →
      (.pectra ≤ x.fork ∨ y.fork < .pectra) → Apriori.Internal.PqGuard shared tail →
      -- The current epoch of `y` is at most `high + 1`.
      (getCurrentEpoch y.state).toNat ≤ high + 1 →
      -- The tail records `events` for its steps that start by the epoch `high + 1`.
      ∀ {events : List (BalanceEvent preset)}, tail.balanceEvents high = .ok events →
        -- The events link the balance of key `i` at `x` to its balance at `y`.
        Linked i (actualBalanceAt x i) (actualBalanceAt y i) events ∧
        -- Each event after one that starts outside the recent support of the key starts outside.
        events.Pairwise (fun a d => ¬ Recent i a.before → ¬ Recent i d.before) ∧
        -- An event that starts outside the recent support leaves the key outside it at `y`.
        (∀ e ∈ events, ¬ Recent i e.before → ¬ Recent i y) ∧
        -- Take an event other than a slashing that starts in the recent support of the key.
        (∀ e ∈ events, e.source ≠ .slashings → Recent i e.before →
          -- The smaller of `low` and the balance before is at most the balance after plus debits.
          min low (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
            Apriori.Internal.floorPenaltyDebit i e +
              Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e) ∧
        -- Take a floor `low'` and an event other than a slashing in the recent support of the key.
        ∀ low', ∀ e ∈ events, e.source ≠ .slashings → Recent i e.before →
          -- For a withdrawal or excess event, `low'` is at most the cap of the key before it.
          ((e.source = .withdrawals ∨ e.source = .excess) →
            ∀ w, e.before.state.validators.data[i]? = some w →
              low' ≤ (maxEffectiveBalanceAtFork preset e.before.fork w).toNat) →
          -- The smaller of `low'` and the balance before is at most the balance after plus debits.
          min low' (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
            Apriori.Internal.floorPenaltyDebit i e +
              Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e := by
  intro y tail
  induction tail with
  | nil =>
    intro _ _ _ _ events replayed
    cases replayed
    exact ⟨rfl, .nil, by simp, by simp, by simp⟩
  | @snoc m n pre step ih =>
    intro small regime pq endEpoch events replayed
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    -- The registry room holds at the start of the step, since the registry only grows.
    have mSmall : .glamsterdam ≤ m.fork → m.state.validators.data.size ≤ 2 ^ 40 := fun later =>
      step.chainStep.registryGrows.trans (small (Nat.le_trans later step.chainStep.fork_le))
    obtain ⟨linked, order, gone, floors, capped⟩ := ih mSmall
      (regime.imp_right (Nat.lt_of_le_of_lt step.chainStep.fork_le))
      (pq.before pre (Run.nil.snoc step)) selected priorOk
    -- Either `x` is at Electra or later, or `y` is before Electra.
    have stepRegime : .pectra ≤ m.fork ∨ n.fork < .pectra :=
      regime.imp_left fun electra => Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    have stepDelays : .pq ≤ m.fork → config.WithdrawalDelaysOrdered := fun late =>
      pq.2.2.1 (Nat.le_trans late step.chainStep.fork_le)
    have recent := step_recent shared pre genesis caps step stepRegime pq.1 addedOk i v
      found active
    have back := run_recent_back pre step pq.1 i v found active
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
      · exact step_floor shared pre genesis caps twoSlots delay step small stepRegime pq.1
          stepDelays addedOk i v found active low lowCap e new
    · intro low' e member
      rcases List.mem_append.mp member with old | new
      · exact capped low' e old
      · exact step_floor_capped shared pre genesis caps twoSlots delay step small stepRegime
          pq.1 stepDelays addedOk i v found active low' e new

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
    (maxEffectiveBalanceAtFork preset fork w).toNat %
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
  obtain ⟨one, two, three⟩ := aligned
  unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance
  split
  · split
    · simpa [UInt64.toNat_mod] using congrArg UInt64.toNat three
    · simpa [UInt64.toNat_mod] using congrArg UInt64.toNat two
  · simpa [UInt64.toNat_mod] using congrArg UInt64.toNat one

/-- With the Gloas flag, the drop of a key active at `x` below its floor fits its debits. -/
theorem escapeDrop_le_floorWith {gloas : Bool} {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The branch is supported up to `high`, with the Gloas flag `gloas`.
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    -- An epoch has at least two slots, so no epoch of the window reaches the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {events : List (BalanceEvent preset)}
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The validator at index `i` of `x` is `v`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator `v` is active at the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    -- The running value falls below the floor by at most its penalties and its pending partials.
    escapeDrop i events ≤
      -- Its balance at `x` less its floor, the smaller of balance and effective balance, counts.
      (actualBalanceAt x i - min (effectiveAt x i) (actualBalanceAt x i)) +
        -- The penalty debits of the key over the events count.
        (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
        -- The pending partial debits of the key over the events count.
        (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum := by
  have regime := Apriori.Internal.regime_of_supportedWith shared tail supported
  obtain ⟨genesis, -, caps, -, -, endEpoch, guard, small, pq⟩ := supported
  obtain ⟨_, _, _, _, _, _, _, _, _, delay, _⟩ := guard
  -- The floor is at most the effective balance, so at most the cap of the key.
  have lowCap : min (effectiveAt x i) (actualBalanceAt x i) ≤
      (maxEffectiveBalanceAtFork preset x.fork v).toNat :=
    (Nat.min_le_left _ _).trans
      (Apriori.Internal.effectiveAt_le_withdrawalMax shared genesis caps found)
  obtain ⟨linked, order, -, floors, -⟩ := run_walk shared genesis caps twoSlots delay high i v found
    active _ lowCap tail small regime pq endEpoch replayed
  simpa using walk i _ events (actualBalanceAt x i) (actualBalanceAt y i) 0
    (Nat.min_le_right _ _) linked order floors

/-- With the Gloas flag, an escape of a key active at `x` costs more than one increment. -/
theorem increment_lt_debits_of_escapesWith {gloas : Bool} {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The branch is supported up to `high`, with the Gloas flag `gloas`.
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    -- An epoch has at least two slots, so no epoch of the window reaches the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The increment of the preset is positive and at most its upward band.
    (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)}
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The validator at index `i` of `x` is `v`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator `v` is active at the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    -- The key escapes from over its upward threshold to under its effective balance at `x`.
    (escaped : Escapes x i events) :
    -- Its penalties and pending partials pay more than one increment.
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
        (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum := by
  have regime := Apriori.Internal.regime_of_supportedWith shared tail supported
  obtain ⟨genesis, -, caps, aligned, -, endEpoch, guard, small, pq⟩ := supported
  obtain ⟨_, _, _, _, _, _, _, _, _, delay, _⟩ := guard
  obtain ⟨positive, within⟩ := bands
  have lowCap : min (effectiveAt x i) (actualBalanceAt x i) ≤
      (maxEffectiveBalanceAtFork preset x.fork v).toNat :=
    (Nat.min_le_left _ _).trans
      (Apriori.Internal.effectiveAt_le_withdrawalMax shared genesis caps found)
  obtain ⟨linked, order, -, -, capped⟩ := run_walk shared genesis caps twoSlots delay high i v
    found active _ lowCap tail small regime pq endEpoch replayed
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

/-- On a supported branch, the escape drop of a key active at `x` fits its debits. -/
theorem escapeDrop_le_floor {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The branch is supported up to `high`, so its end is before Gloas.
    (supported : Apriori.Internal.Supported shared tail high)
    -- An epoch has at least two slots, so no epoch of the window reaches the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {events : List (BalanceEvent preset)}
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The validator at index `i` of `x` is `v`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator `v` is active at the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    -- The running value falls below the floor by at most its penalties and its pending partials.
    escapeDrop i events ≤
      -- Its balance at `x` less its floor, the smaller of balance and effective balance, counts.
      (actualBalanceAt x i - min (effectiveAt x i) (actualBalanceAt x i)) +
        -- The penalty debits of the key over the events count.
        (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
        -- The pending partial debits of the key over the events count.
        (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum :=
  escapeDrop_le_floorWith shared tail supported.toWith twoSlots replayed i v found active

/-- On a supported branch, an escape of a key active at `x` costs more than one increment. -/
theorem increment_lt_debits_of_escapes {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The branch is supported up to `high`, so its end is before Gloas.
    (supported : Apriori.Internal.Supported shared tail high)
    -- An epoch has at least two slots, so no epoch of the window reaches the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The increment of the preset is positive and at most its upward band.
    (bands : preset.IncrementWithinUpwardBand)
    {events : List (BalanceEvent preset)}
    -- The tail records `events` for its steps that start by the epoch `high + 1`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The validator at index `i` of `x` is `v`.
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The validator `v` is active at the current epoch of `x`.
    (active : isActiveValidator v (getCurrentEpoch x.state) = true)
    -- The key escapes from over its upward threshold to under its effective balance at `x`.
    (escaped : Escapes x i events) :
    -- Its penalties and pending partials pay more than one increment.
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
        (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum :=
  -- In the escape, a sweep stops at a cap above the effective balance at `x`.
  increment_lt_debits_of_escapesWith shared tail supported.toWith twoSlots bands replayed i v found
    active escaped

end

end EthLib.Consensus.DirectSafety
