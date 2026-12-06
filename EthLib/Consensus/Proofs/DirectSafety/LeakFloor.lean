module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Common

/-!
# The floor of a reference key

A key active at `x` has a floor: the smaller of its balance and its effective balance at `x`.

Its reference fall goes below that floor by at most its penalties and pending partial withdrawals.

Its slashing rewards are added, since the reference fall leaves slashing events out.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Classical

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

/-- The credit of key `i` at a slashing event, and zero at any other event. -/
def slashingCredit (i : Nat) (event : BalanceEvent preset) : Nat :=
  if event.source = .slashings then coverageDelta false event.before event.after i else 0

/-- A key is in the recent support of a state: active at its current or previous epoch. -/
private def Recent (i : Nat) (s : ForkedBeaconState preset) : Prop :=
  ∃ v, s.state.validators.data[i]? = some v ∧
    (isActiveValidator v (getCurrentEpoch s.state) = true ∨
      isActiveValidator v (getPreviousEpoch s.state) = true)

/-- A slashing event, or an event out of the recent support, charges a key nothing. -/
private theorem reference_zero (i : Nat) (e : BalanceEvent preset)
    (quiet : e.source = .slashings ∨ ¬ Recent i e.before) :
    referenceDebit i e = 0 ∧ referenceCredit i e = 0 := by
  unfold referenceDebit referenceCredit
  by_cases slash : e.source = .slashings
  · simp [slash]
  · have absent := quiet.resolve_left slash
    cases found : e.before.state.validators.data[i]? with
    | none => simp [slash]
    | some v =>
      have off : ¬ (isActiveValidator v (getCurrentEpoch e.before.state) = true ∨
          isActiveValidator v (getPreviousEpoch e.before.state) = true) :=
        fun on => absent ⟨v, found, on⟩
      simp only [not_or, Bool.not_eq_true] at off
      simp [slash, off.1, off.2]

/-- Another event in the recent support charges a key its balance change. -/
private theorem reference_live (i : Nat) (e : BalanceEvent preset)
    (slash : e.source ≠ .slashings) (recent : Recent i e.before) :
    referenceDebit i e = actualBalanceAt e.before i - actualBalanceAt e.after i ∧
      referenceCredit i e = actualBalanceAt e.after i - actualBalanceAt e.before i := by
  obtain ⟨v, found, on⟩ := recent
  unfold referenceDebit referenceCredit
  simp [slash, found, on]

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

/-- The balances of a key along events from `b` to `c`, each event starting where the last ends. -/
private def Linked (i : Nat) : Nat → Nat → List (BalanceEvent preset) → Prop
  | b, c, [] => c = b
  | b, c, e :: rest => actualBalanceAt e.before i = b ∧ Linked i (actualBalanceAt e.after i) c rest

/-- Two linked lists of events join at their common balance. -/
private theorem Linked.append {i : Nat} :
    ∀ {b c d : Nat} {first second : List (BalanceEvent preset)},
      Linked i b c first → Linked i c d second → Linked i b d (first ++ second)
  | _, _, _, [], _, one, two => by
    change _ = _ at one
    subst one
    exact two
  | _, _, _, _ :: _, _, one, two => ⟨one.1, Linked.append one.2 two⟩

/-- A chain of events, by its ends and its consecutive pairs, is linked for each key. -/
private theorem Linked.of_chain (i : Nat) :
    ∀ {b c : Nat} {events : List (BalanceEvent preset)},
      (events = [] → c = b) → (∀ e ∈ events.head?, actualBalanceAt e.before i = b) →
      (∀ e ∈ events.getLast?, actualBalanceAt e.after i = c) →
      events.IsChain (fun e e' => ∀ j, actualBalanceAt e.after j = actualBalanceAt e'.before j) →
      Linked i b c events
  | _, _, [], empty, _, _, _ => empty rfl
  | _, _, [e], _, head, last, _ => ⟨head e (by simp), (last e (by simp)).symm⟩
  | _, _, e :: e' :: rest, _, head, last, chain => by
    refine ⟨head e (by simp), Linked.of_chain i nofun ?_ ?_ (List.isChain_cons_cons.mp chain).2⟩
    · intro d member
      obtain rfl : e' = d := by simpa using member
      exact ((List.isChain_cons_cons.mp chain).1 i).symm
    · intro d member
      exact last d (by simpa [List.getLast?_cons_cons] using member)

/-- The events of a step are linked from its start to its end, for each key. -/
private theorem step_linked {m n : ForkedBeaconState preset} (step : Step config checks m n)
    (early : n.fork < .glamsterdam) {events : List (BalanceEvent preset)}
    (replayed : step.balanceEvents = .ok events) (i : Nat) :
    Linked i (actualBalanceAt m i) (actualBalanceAt n i) events := by
  obtain ⟨p, first, second, -, rfl, nilOne, headOne, lastOne, chainOne, nilTwo, headTwo, lastTwo,
    chainTwo, -⟩ := step.balanceChain early replayed
  exact (Linked.of_chain i (fun h => nilOne h i) (fun e h => headOne e h i)
    (fun e h => lastOne e h i) chainOne).append (Linked.of_chain i (fun h => nilTwo h i)
      (fun e h => headTwo e h i) (fun e h => lastTwo e h i) chainTwo)

/-- A list is pairwise related when each two of its members are. -/
private theorem pairwise_of_mem {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, R a b) → l.Pairwise R
  | [], _ => .nil
  | a :: _, all => List.pairwise_cons.mpr
      ⟨fun b member => all a List.mem_cons_self b (List.mem_cons_of_mem _ member),
        pairwise_of_mem fun c one d two =>
          all c (List.mem_cons_of_mem _ one) d (List.mem_cons_of_mem _ two)⟩

/-- Over linked events that keep the floor in a support never reentered, the debits pay the drop. -/
private theorem walk (i low : Nat) :
    ∀ (events : List (BalanceEvent preset)) (b c K : Nat), low ≤ b + K → Linked i b c events →
      events.Pairwise (fun a d => ¬ Recent i a.before → ¬ Recent i d.before) →
      (∀ e ∈ events, e.source ≠ .slashings → Recent i e.before →
        min low (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
          Apriori.Internal.floorPenaltyDebit i e +
            Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e) →
      referenceDrop i events ≤ (b + K - low) +
        (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
        (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum +
        (events.map (slashingCredit i)).sum
  | [], _, _, _, _, _, _, _ => Nat.zero_le _
  | e :: rest, b, c, K, floor, linked, order, each => by
    obtain ⟨start, linkedRest⟩ := linked
    obtain ⟨later, orderRest⟩ := List.pairwise_cons.mp order
    have eachRest := fun d member => each d (List.mem_cons_of_mem _ member)
    rw [show referenceDrop i (e :: rest) =
      referenceDrop i rest + referenceDebit i e - referenceCredit i e from rfl]
    simp only [List.map_cons, List.sum_cons]
    by_cases slash : e.source = .slashings
    · -- A slashing moves the balance by its credit or its debit, and charges nothing.
      obtain ⟨debit, credit⟩ := reference_zero i e (.inl slash)
      have paid : slashingCredit i e = actualBalanceAt e.after i - actualBalanceAt e.before i := by
        simp [slashingCredit, slash, coverageDelta]
      have rest := walk i low rest (actualBalanceAt e.after i) c
        (K + (actualBalanceAt e.before i - actualBalanceAt e.after i)) (by omega) linkedRest
        orderRest eachRest
      omega
    by_cases recent : Recent i e.before
    · -- An event in the support keeps the floor, less its debits.
      obtain ⟨debit, credit⟩ := reference_live i e slash recent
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
      have none : referenceDrop i rest = 0 := runningDrop_eq_zero fun d member =>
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
    (step : Step config checks m n) (early : n.fork < .glamsterdam)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    (e : BalanceEvent preset) (member : e ∈ events) (plain : e.source ≠ .crossing) :
    getCurrentEpoch e.before.state = getCurrentEpoch m.state := by
  obtain ⟨-, -, -, -, -, lower, upper⟩ := replay_event_provenance reached (Run.nil.snoc step)
    genesis early _ (Nat.le_succ _) events (Apriori.Internal.single_balanceEvents step replayed)
    e member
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
      Step.balanceEvents_slot ok early replayed
    rcases split with ⟨-, rfl⟩ | ⟨middle, -, recorded, recordOk, -, -, -, rfl, -⟩
    · exact absurd (upgradeBalanceReplay_crossing crossingOk e member) plain
    rcases List.mem_append.mp member with old | crossed
    · have slot := (epochReplay_event_slot recordOk e old).trans (processSlot_slot cachedOk)
      exact congrArg (computeEpochAtSlot preset) slot
    · exact absurd (upgradeBalanceReplay_crossing crossingOk e crossed) plain

/-- An event of a step is in the recent support of a key exactly when the step start is. -/
private theorem step_recent {g x m n : ForkedBeaconState preset}
    (shared : Run config checks g x) (pre : Run config checks x m)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (step : Step config checks m n) (early : n.fork < .glamsterdam)
    (regime : .pectra ≤ m.fork ∨ n.fork < .pectra)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    ∀ e ∈ events, (Recent i e.before ↔ Recent i m) := by
  have holds := (run_justified_separated (shared.append pre) genesis).1
  intro e member
  have plain := Apriori.Internal.no_crossing_of_regime shared pre genesis caps step early regime
    replayed e member
  have epoch := step_event_epoch (shared.append pre) genesis step early replayed e member plain
  have previous : getPreviousEpoch e.before.state = getPreviousEpoch m.state := by
    simp only [getPreviousEpoch, epoch]
  obtain ⟨-, -, -, -, -, -, -, -, toBefore, during, toEnd, -⟩ :=
    step.balanceEvents_sites early holds caps.compounding replayed e member
  obtain ⟨u, atM, vu⟩ := (pre.registryLifecycle (.inl (Nat.lt_trans
    (Nat.lt_of_le_of_lt step.chainStep.fork_le early) (by decide)))).validators i v found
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
    have kept := step.chainStep.activeKept (.inl (Nat.lt_trans early (by decide)))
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

/-- An event of a step in the recent support of a key keeps its floor, less its debits. -/
private theorem step_floor {g x m n : ForkedBeaconState preset}
    (shared : Run config checks g x) (pre : Run config checks x m)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (step : Step config checks m n) (early : n.fork < .glamsterdam)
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
  have plain := Apriori.Internal.no_crossing_of_regime shared pre genesis caps step early regime
    replayed e member
  have epoch := step_event_epoch reached genesis step early replayed e member plain
  obtain ⟨u', atM', recentM⟩ :=
    (step_recent shared pre genesis caps step early regime replayed i v found active e member).mp
      recent
  obtain ⟨u, atM, capLe⟩ := pre.validatorCap_mono caps i v found
  obtain rfl : u = u' := Option.some.inj (atM.symm.trans atM')
  obtain ⟨z, atN, -⟩ := (RegistryLifecycle.chainStep step.chainStep
    (.inl (Nat.lt_trans early (by decide)))).validators i u atM
  -- The key is a validator index of the registry.
  have xEarly : x.fork < .glamsterdam := Nat.lt_of_le_of_lt (fork_le_of_chainSteps pre.chainSteps)
    (Nat.lt_of_le_of_lt step.chainStep.fork_le early)
  have index : (UInt64.ofNat i).toNat = i :=
    toNat_toUInt64_of_lt (x.state.validators.bound xEarly) (Array.getElem?_eq_some_iff.mp found).1
  -- Recent at the start, the key cannot withdraw before the epoch after next.
  have retained : (getCurrentEpoch m.state).toNat + 1 < u.withdrawableEpoch.toNat := by
    by_cases unset : u.exitEpoch = FAR_FUTURE_EPOCH
    · have order := reached.exitWithdrawableOrder genesis u (Array.mem_of_getElem? atM)
      rw [unset] at order
      have far := UInt64.le_iff_toNat_le.mp order
      have bound := getCurrentEpoch_succ_lt_farFuture twoSlots m.state
      omega
    · have wait := reached.exit_withdrawable_delay genesis
        (Nat.lt_of_le_of_lt step.chainStep.fork_le (Nat.lt_trans early (by decide))) i u atM unset
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
        UInt64.lt_iff_toNat_lt, getPreviousEpoch_toNat] at recentM
      omega
  -- The floor is at most the cap of the key at the start of the step.
  have capped : max (min low (actualBalanceAt e.before (UInt64.ofNat i).toNat)) 0 ≤
      (withdrawalMaxEffectiveBalance preset m.fork u).toNat :=
    Nat.max_le.mpr ⟨(Nat.min_le_left _ _).trans (lowCap.trans (UInt64.le_iff_toNat_le.mp capLe)),
      Nat.zero_le _⟩
  have start : Apriori.Internal.FloorTrace
      (min low (actualBalanceAt e.before (UInt64.ofNat i).toNat)) 0 1
      ⟨actualBalanceAt e.before (UInt64.ofNat i).toNat, 0, 0, none⟩
      ⟨actualBalanceAt e.before (UInt64.ofNat i).toNat, 0, 0, none⟩ := .nil
  have trace := Apriori.Internal.FloorTrace.event step caps early holds replayed e member ordinary
    plain (UInt64.ofNat i) u z (by rw [index]; exact atM) (by rw [index]; exact atN)
    (getCurrentEpoch m.state).toNat (by rw [epoch]; omega) (fun _ => by rw [epoch])
    (.inr ⟨retained, by omega⟩) start rfl capped
  have floor := trace.balance_floor_general (Nat.le_add_right_of_le (Nat.min_le_right _ _))
  simp only [Option.elim] at floor
  rw [index] at floor
  omega

/-- A key recent at the end of a step was recent at its start. -/
private theorem run_recent_back {x m n : ForkedBeaconState preset}
    (pre : Run config checks x m) (step : Step config checks m n) (early : n.fork < .pq)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    Recent i n → Recent i m := by
  rintro ⟨z, atN, recent⟩
  obtain ⟨u, atM, vu⟩ := (pre.registryLifecycle
    (.inl (Nat.lt_of_le_of_lt step.chainStep.fork_le early))).validators i v found
  obtain ⟨z', atN', uz⟩ :=
    (RegistryLifecycle.chainStep step.chainStep (.inl early)).validators i u atM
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
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y), y.fork < .glamsterdam →
      (.pectra ≤ x.fork ∨ y.fork < .pectra) → (getCurrentEpoch y.state).toNat ≤ high + 1 →
      ∀ {events : List (BalanceEvent preset)}, tail.balanceEvents high = .ok events →
        Linked i (actualBalanceAt x i) (actualBalanceAt y i) events ∧
        events.Pairwise (fun a d => ¬ Recent i a.before → ¬ Recent i d.before) ∧
        (∀ e ∈ events, ¬ Recent i e.before → ¬ Recent i y) ∧
        ∀ e ∈ events, e.source ≠ .slashings → Recent i e.before →
          min low (actualBalanceAt e.before i) ≤ actualBalanceAt e.after i +
            Apriori.Internal.floorPenaltyDebit i e +
              Apriori.Internal.floorPartialDebit (UInt64.ofNat i) e := by
  intro y tail
  induction tail with
  | nil =>
    intro _ _ _ events replayed
    cases replayed
    exact ⟨rfl, .nil, by simp, by simp⟩
  | @snoc m n pre step ih =>
    intro early regime endEpoch events replayed
    have selected := (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le).trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    have mEarly := Nat.lt_of_le_of_lt step.chainStep.fork_le early
    obtain ⟨linked, order, gone, floors⟩ := ih mEarly
      (regime.imp_right (Nat.lt_of_le_of_lt step.chainStep.fork_le)) selected priorOk
    have stepRegime : .pectra ≤ m.fork ∨ n.fork < .pectra :=
      regime.imp_left fun electra => Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
    have recent := step_recent shared pre genesis caps step early stepRegime addedOk i v found
      active
    have back := run_recent_back pre step (Nat.lt_trans early (by decide)) i v found active
    refine ⟨linked.append (step_linked step early addedOk i), ?_, ?_, ?_⟩
    · refine List.pairwise_append.mpr ⟨order, pairwise_of_mem fun a one d two out => ?_,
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
      · exact step_floor shared pre genesis caps twoSlots delay step early stepRegime addedOk i v
          found active low lowCap e new

/-- On a supported branch, the reference fall of a key active at `x` fits its debits and rewards.

The floor is the smaller of its balance and its effective balance at `x`.

The fall below the floor is at most its penalties, its pending partials and its slashing rewards. -/
theorem referenceDrop_le_floor {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.Supported shared tail high)
    -- An epoch has at least two slots, so no epoch of the window reaches the far future.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) :
    referenceDrop i events ≤
      (actualBalanceAt x i - min (effectiveAt x i) (actualBalanceAt x i)) +
        (events.map (Apriori.Internal.floorPenaltyDebit i)).sum +
        (events.map (Apriori.Internal.floorPartialDebit (UInt64.ofNat i))).sum +
        (events.map (slashingCredit i)).sum := by
  have regime := Apriori.Internal.regime_of_supported shared tail supported
  obtain ⟨genesis, -, caps, -, early, endEpoch, guard⟩ := supported
  obtain ⟨_, _, _, _, _, _, _, _, _, delay, _⟩ := guard
  -- The floor is at most the effective balance, so at most the cap of the key.
  have lowCap : min (effectiveAt x i) (actualBalanceAt x i) ≤
      (withdrawalMaxEffectiveBalance preset x.fork v).toNat :=
    (Nat.min_le_left _ _).trans
      (Apriori.Internal.effectiveAt_le_withdrawalMax shared genesis caps found)
  obtain ⟨linked, order, -, floors⟩ := run_walk shared genesis caps twoSlots delay high i v found
    active _ lowCap tail early regime endEpoch replayed
  simpa using walk i _ events (actualBalanceAt x i) (actualBalanceAt y i) 0
    (Nat.min_le_right _ _) linked order floors

end

end EthLib.Consensus.DirectSafety
