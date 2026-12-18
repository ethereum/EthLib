module

public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Transition.StateTransition

/-!
# Equation-bearing stage schedules of the epoch transition

The fixed stage schedule records each epoch operation.

A stage that a fork does not run is the identity at that fork.

A successful trace retains the intermediate states and the equation of each operation.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The operations of an epoch, in specification order. -/
inductive EpochStage where
  | justification | inactivity | rewards | registry | slashings | eth1Reset
  | pendingDeposits | pendingConsolidations | payments | effectiveBalances
  | slashingsReset | randaoReset | history | participation | syncCommittees
  | proposerLookahead | ptcWindow | aggregationWindow
  deriving DecidableEq

namespace EpochStage

/-- The operations before builder payments. -/
def prefixStages : List EpochStage :=
  [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset,
    .pendingDeposits, .pendingConsolidations]

/-- Payments and balance updates, followed by the resets and history update. -/
def middleStages : List EpochStage :=
  [.payments, .effectiveBalances, .slashingsReset, .randaoReset, .history]

/-- Participation rotation and the committee updates. -/
def tailStages : List EpochStage :=
  [.participation, .syncCommittees, .proposerLookahead, .ptcWindow, .aggregationWindow]

/-- The complete fixed stage schedule of the epoch transition. -/
def epochStages : List EpochStage := prefixStages ++ middleStages ++ tailStages

/-- The stages before a stage, in the order of the stage schedule. -/
def stagesBefore (stage : EpochStage) : List EpochStage :=
  epochStages.takeWhile (· != stage)

/-- The stages after a stage, in the order of the stage schedule. -/
def stagesAfter (stage : EpochStage) : List EpochStage :=
  (epochStages.dropWhile (· != stage)).drop 1

/-- The stages after a first stage and before a last stage, in the order of the stage schedule.

They are every later stage when the last stage does not follow the first. -/
def stagesBetween (first last : EpochStage) : List EpochStage :=
  (stagesAfter first).takeWhile (· != last)

/-- The stage schedule is the stages before a stage, then that stage, then the stages after it. -/
theorem epochStages_eq_cut (stage : EpochStage) :
    epochStages = stagesBefore stage ++ stage :: stagesAfter stage := by
  cases stage <;> rfl

/-- The stages after a stage are the stages up to a later stage, that stage, and the rest. -/
theorem stagesAfter_eq_cut {first last : EpochStage} (later : last ∈ stagesAfter first) :
    stagesAfter first = stagesBetween first last ++ last :: stagesAfter last := by
  cases first <;> cases last <;> first | rfl | exact absurd later (by decide)

/-- One epoch operation, with an identity at forks where it is absent. -/
def action (config : Config) (checks : SignatureChecks) (stage : EpochStage)
    (state : BeaconState preset fork) : Except TransitionError (BeaconState preset fork) :=
  match stage with
  | .justification => processJustificationAndFinalization config state
  | .inactivity =>
    if altair : .altair ≤ fork then processInactivityUpdates config state altair else pure state
  | .rewards => processRewardsAndPenalties config state
  | .registry => processRegistryUpdates config state
  | .slashings => processSlashings state
  | .eth1Reset =>
    if before : fork < .hegota then processEth1DataReset before state else pure state
  | .pendingDeposits =>
    if electra : .pectra ≤ fork then processPendingDeposits config checks state electra
    else pure state
  | .pendingConsolidations =>
    if electra : .pectra ≤ fork then processPendingConsolidations state electra else pure state
  | .payments =>
    if gloas : .glamsterdam ≤ fork then liftAccessor (processBuilderPendingPayments state gloas)
    else pure state
  | .effectiveBalances => processEffectiveBalanceUpdates state
  | .slashingsReset => processSlashingsReset state
  | .randaoReset => processRandaoMixesReset state
  | .history =>
    if capella : .shapella ≤ fork then processHistoricalSummariesUpdate state capella
    else processHistoricalRootsUpdate state (Nat.lt_of_not_le capella)
  | .participation =>
    if altair : .altair ≤ fork then pure (processParticipationFlagUpdates state altair)
    else processParticipationRecordUpdates state (Nat.lt_of_not_le altair)
  | .syncCommittees =>
    if during : .altair ≤ fork ∧ fork < .pq then processSyncCommitteeUpdates state during
    else pure state
  | .proposerLookahead =>
    if fulu : .fusaka ≤ fork then liftAccessor (processProposerLookahead state fulu)
    else pure state
  | .ptcWindow =>
    if gloas : .glamsterdam ≤ fork then liftAccessor (processPtcWindow config state gloas)
    else pure state
  | .aggregationWindow =>
    if pq : .pq ≤ fork then liftAccessor (processAggregationCommitteeWindow config state pq)
    else pure state

/-- A stage equation in the operation's native error type, or an identity when disabled. -/
def Edge (config : Config) (checks : SignatureChecks) (stage : EpochStage)
    (s t : BeaconState preset fork) : Prop :=
  match stage with
  | .justification => processJustificationAndFinalization config s = .ok t
  | .inactivity =>
    if h : .altair ≤ fork then processInactivityUpdates config s h = .ok t else s = t
  | .rewards => processRewardsAndPenalties config s = .ok t
  | .registry => processRegistryUpdates config s = .ok t
  | .slashings => processSlashings s = .ok t
  | .eth1Reset =>
    if h : fork < .hegota then processEth1DataReset h s = .ok t else s = t
  | .pendingDeposits =>
    if h : .pectra ≤ fork then processPendingDeposits config checks s h = .ok t else s = t
  | .pendingConsolidations =>
    if h : .pectra ≤ fork then processPendingConsolidations s h = .ok t else s = t
  | .payments =>
    if h : .glamsterdam ≤ fork then processBuilderPendingPayments s h = .ok t else s = t
  | .effectiveBalances => processEffectiveBalanceUpdates s = .ok t
  | .slashingsReset => processSlashingsReset s = .ok t
  | .randaoReset => processRandaoMixesReset s = .ok t
  | .history =>
    if h : .shapella ≤ fork then processHistoricalSummariesUpdate s h = .ok t
    else processHistoricalRootsUpdate s (Nat.lt_of_not_le h) = .ok t
  | .participation =>
    if h : .altair ≤ fork then processParticipationFlagUpdates s h = t
    else processParticipationRecordUpdates s (Nat.lt_of_not_le h) = .ok t
  | .syncCommittees =>
    if h : .altair ≤ fork ∧ fork < .pq then processSyncCommitteeUpdates s h = .ok t else s = t
  | .proposerLookahead =>
    if h : .fusaka ≤ fork then processProposerLookahead s h = .ok t else s = t
  | .ptcWindow =>
    if h : .glamsterdam ≤ fork then processPtcWindow config s h = .ok t else s = t
  | .aggregationWindow =>
    if h : .pq ≤ fork then processAggregationCommitteeWindow config s h = .ok t else s = t

/-- The lower fork bound of a stage, before which the stage keeps the state.

A stage with no lower fork bound starts at the first fork.

A stage can stop at a later fork, as the reset of the deposit votes stops at Heze.

The update of the sync committees stops at PQ. -/
def startsAt : EpochStage → Fork
  | .justification | .rewards | .registry | .slashings | .eth1Reset | .effectiveBalances
  | .slashingsReset | .randaoReset | .history | .participation => .frontier
  | .inactivity | .syncCommittees => .altair
  | .pendingDeposits | .pendingConsolidations => .pectra
  | .proposerLookahead => .fusaka
  | .payments | .ptcWindow => .glamsterdam
  | .aggregationWindow => .pq

/-- Before the fork at which it starts, a stage keeps the state. -/
theorem action_of_lt_startsAt {config : Config} {checks : SignatureChecks} {stage : EpochStage}
    (early : fork < stage.startsAt) (state : BeaconState preset fork) :
    action config checks stage state = .ok state := by
  have off : ¬ stage.startsAt ≤ fork := Nat.not_le_of_lt early
  cases stage <;> simp only [startsAt] at early off
  all_goals first
    | exact absurd early (Nat.not_lt_zero _)
    | simp only [action, off, false_and, ↓reduceDIte, pure, Except.pure]

/-- Remove accessor lifting and resolve each stage's fork guard. -/
theorem action_cases {config : Config} {checks : SignatureChecks} {stage : EpochStage}
    {s t : BeaconState preset fork} :
    action config checks stage s = .ok t ↔ Edge config checks stage s t := by
  cases stage <;> simp only [action, Edge]
  all_goals first
    | rfl
    | split <;> simp only [liftAccessor_ok, pure, Except.pure, Except.ok.injEq]

end EpochStage

/-- The successful equations of a stage schedule, with its input and output states. -/
inductive EpochTrace {σ ε : Type} (action : EpochStage → σ → Except ε σ) :
    List EpochStage → σ → σ → Prop where
  | nil : EpochTrace action [] s s
  | cons : action k s = .ok u → EpochTrace action ks u t → EpochTrace action (k :: ks) s t

namespace EpochTrace

variable {σ ε : Type} {action : EpochStage → σ → Except ε σ}
  {ks xs ys : List EpochStage} {s t : σ}

/-- Run a stage schedule with the ordinary monadic left fold. -/
def run (action : EpochStage → σ → Except ε σ) (ks : List EpochStage) (s : σ) :
    Except ε σ := ks.foldlM (fun s k => action k s) s

/-- Success of the fold is exactly an equation-bearing trace. -/
theorem run_ok_iff : run action ks s = .ok t ↔ EpochTrace action ks s t := by
  induction ks generalizing s with
  | nil =>
    simp only [run, List.foldlM_nil, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons k ks ih =>
    simp only [run, List.foldlM_cons, bind_ok_iff]
    constructor
    · rintro ⟨u, first, rest⟩
      exact .cons first (ih.mp rest)
    · intro h
      cases h with
      | cons first rest => exact ⟨_, first, ih.mpr rest⟩

/-- Splitting a stage schedule retains the state at the cut. -/
theorem append_iff : EpochTrace action (xs ++ ys) s t ↔
    ∃ m, EpochTrace action xs s m ∧ EpochTrace action ys m t := by
  simp only [← run_ok_iff, run, List.foldlM_append, bind_ok_iff]

/-- Transport an invariant indexed by the unconsumed part of the stage schedule. -/
theorem induction_on (Q : List EpochStage → σ → Prop)
    (trace : EpochTrace action ks s t) (start : Q ks s)
    (step : ∀ k rest a b, action k a = .ok b → Q (k :: rest) a → Q rest b) :
    Q [] t := by
  induction trace with
  | nil => exact start
  | cons first rest ih => exact ih (step _ _ _ _ first start)

/-- Compose the relation proved by each equation in a trace. -/
theorem transport (R : σ → σ → Prop) (refl : ∀ a, R a a)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (step : ∀ k ∈ ks, ∀ a b, action k a = .ok b → R a b)
    (trace : EpochTrace action ks s t) : R s t := by
  apply trace.induction_on (fun rest b => (∀ k ∈ rest, k ∈ ks) ∧ R s b)
    ⟨fun _ h => h, refl s⟩ (fun k rest a b eq held =>
      ⟨fun j h => held.1 j (List.mem_cons_of_mem k h),
        trans held.2 (step k (held.1 k List.mem_cons_self) a b eq)⟩) |>.2

/-- A trace whose stages all keep the state ends where it starts. -/
theorem eq_of_forall_ok_self (keeps : ∀ k ∈ ks, ∀ a, action k a = .ok a)
    (trace : EpochTrace action ks s t) : t = s :=
  trace.transport (fun a b => b = a) (fun _ => rfl) (fun one two => two.trans one)
    fun k member a _ step => (Except.ok.inj ((keeps k member a).symm.trans step)).symm

/-- A stage schedule whose stages all keep the state has a trace from each state to itself. -/
theorem of_forall_ok_self (keeps : ∀ k ∈ ks, ∀ a, action k a = .ok a) :
    EpochTrace action ks s s := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    exact .cons (keeps k List.mem_cons_self s)
      (ih fun j member => keeps j (List.mem_cons_of_mem _ member))

/-- A trace of some stages, then one more stage, is a trace of all of them. -/
theorem snoc {k : EpochStage} {u : σ} (head : EpochTrace action ks s t)
    (step : action k t = .ok u) : EpochTrace action (ks ++ [k]) s u := by
  induction head with
  | nil => exact .cons step .nil
  | cons first _ ih => exact .cons first (ih step)

/-- A trace of a stage schedule with one stage in it names the states before and after it. -/
theorem cut {k : EpochStage} :
    EpochTrace action (xs ++ k :: ys) s t ↔
      ∃ a b, EpochTrace action xs s a ∧ action k a = .ok b ∧ EpochTrace action ys b t := by
  rw [append_iff]
  constructor
  · rintro ⟨a, head, rest⟩
    cases rest with
    | cons step tail => exact ⟨a, _, head, step, tail⟩
  · rintro ⟨a, b, head, step, tail⟩
    exact ⟨a, head, .cons step tail⟩

end EpochTrace

open EpochStage EpochTrace

/-- The state that the epoch transition reaches before the step of the payments.

It runs the steps of the epoch transition that come before that step, in their order.

Before Altair it skips the inactivity scores, as the epoch transition does. -/
def epochBeforePayments (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) : Except TransitionError (BeaconState preset fork) := do
  let state ← processJustificationAndFinalization config state
  let state ← (if altair : .altair ≤ fork then processInactivityUpdates config state altair
    else pure state)
  let state ← processRewardsAndPenalties config state
  let state ← processRegistryUpdates config state
  let state ← processSlashings state
  let state ← (if before : fork < .hegota then processEth1DataReset before state else pure state)
  processPendingBalances config checks state

/-- The payment prefix is the first eight stages, including its error results. -/
theorem epochBeforePayments_eq_run (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) :
    epochBeforePayments config checks state = run (action config checks) prefixStages state := by
  by_cases electra : Fork.pectra ≤ fork <;>
    simp [epochBeforePayments, processPendingBalances, run, prefixStages,
      List.foldlM_cons, action, electra]

/-- The Altair transition is the fixed stage schedule, including its error results. -/
theorem processEpochAltair_eq_run (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (altair : .altair ≤ fork) :
    processEpochAltair config checks state altair =
      run (action config checks) epochStages state := by
  by_cases pq : Fork.pq ≤ fork
  · -- From PQ every earlier fork has started.
    have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
    have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) pq
    have fulu : Fork.fusaka ≤ fork := Nat.le_trans (by decide) pq
    have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
    have late : ¬fork < Fork.pq := Nat.not_lt.mpr pq
    simp [processEpochAltair, processPendingBalances, run, epochStages, prefixStages,
      middleStages, tailStages, List.foldlM_cons, action, altair, electra, capella, fulu, gloas,
      pq, late, bind_assoc]
  · have early : fork < Fork.pq := Nat.lt_of_not_le pq
    by_cases electra : Fork.pectra ≤ fork <;> by_cases capella : Fork.shapella ≤ fork <;>
      simp [processEpochAltair, processPendingBalances, run, epochStages, prefixStages,
        middleStages, tailStages, List.foldlM_cons, action, altair, electra, capella, pq, early,
        bind_assoc]

/-- From Altair, the epoch transition is the one of Altair and later forks. -/
theorem processEpoch_of_altair {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset fork} (altair : .altair ≤ fork) :
    processEpoch config checks state = processEpochAltair config checks state altair := by
  simp only [processEpoch, altair, ↓reduceDIte]

/-- The stage schedule computes the epoch transition at every fork, with the same error results. -/
theorem processEpoch_eq_run (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) :
    processEpoch config checks state = run (action config checks) epochStages state := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processEpoch_of_altair altair]
    exact processEpochAltair_eq_run config checks state altair
  · have electra : ¬ Fork.pectra ≤ fork :=
      fun h => altair (Nat.le_trans (by decide) h)
    have gloas : ¬ Fork.glamsterdam ≤ fork :=
      fun h => altair (Nat.le_trans (by decide) h)
    have fulu : ¬ Fork.fusaka ≤ fork :=
      fun h => altair (Nat.le_trans (by decide) h)
    have capella : ¬ Fork.shapella ≤ fork :=
      fun h => altair (Nat.le_trans (by decide) h)
    have before : fork < .hegota := Nat.lt_trans (Nat.lt_of_not_le altair) (by decide)
    have pq : ¬ Fork.pq ≤ fork := fun h => altair (Nat.le_trans (by decide) h)
    simp [processEpoch, run, epochStages, prefixStages, middleStages, tailStages,
      List.foldlM_cons, action, altair, electra, gloas, fulu, capella, before, pq]

/-- A successful epoch exposes the equations of all its stages. -/
theorem processEpoch_trace {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after) :
    EpochTrace (action config checks) epochStages state after :=
  run_ok_iff.mp ((processEpoch_eq_run config checks state).symm.trans computed)

/-- The stages before the builder payments are the first eight stages of the stage schedule. -/
theorem stagesBefore_payments : stagesBefore .payments = prefixStages := rfl

/-- Before a fork, a trace of stages that all start at that fork or later ends where it starts. -/
theorem EpochTrace.eq_of_lt_startsAt {config : Config} {checks : SignatureChecks}
    {stages : List EpochStage} {state after : BeaconState preset fork} {first : Fork}
    (early : fork < first) (late : ∀ stage ∈ stages, first ≤ stage.startsAt)
    (trace : EpochTrace (action config checks) stages state after) : after = state :=
  trace.eq_of_forall_ok_self fun stage member =>
    action_of_lt_startsAt (Nat.lt_of_lt_of_le early (late stage member))

/-- Before a fork, stages that start at that fork or later have a trace that keeps the state. -/
theorem EpochTrace.of_lt_startsAt {config : Config} {checks : SignatureChecks}
    {stages : List EpochStage} {state : BeaconState preset fork} {first : Fork}
    (early : fork < first) (late : ∀ stage ∈ stages, first ≤ stage.startsAt) :
    EpochTrace (action config checks) stages state state :=
  EpochTrace.of_forall_ok_self fun stage member =>
    action_of_lt_startsAt (Nat.lt_of_lt_of_le early (late stage member))

/-- A successful epoch runs the stages before a stage, that stage, then the stages after it. -/
theorem processEpoch_cut {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork} (stage : EpochStage)
    (computed : processEpoch config checks state = .ok after) :
    ∃ before next, EpochTrace (action config checks) (stagesBefore stage) state before ∧
      action config checks stage before = .ok next ∧
      EpochTrace (action config checks) (stagesAfter stage) next after := by
  have trace := processEpoch_trace computed
  rw [epochStages_eq_cut stage] at trace
  exact EpochTrace.cut.mp trace

/-- A successful epoch transition has an epoch of slots that fits in the buffer of roots. -/
theorem processEpoch_slotsPerEpoch_le {config : Config} {checks : SignatureChecks}
    {fork : Fork} {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after) :
    preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat := by
  obtain ⟨_, _, -, historyOk, -⟩ := processEpoch_cut .history computed
  rw [EpochStage.action_cases] at historyOk
  -- A span of no epoch fails the update of the history, which the epoch runs.
  refine Nat.le_of_not_lt fun small => ?_
  have zero : preset.SLOTS_PER_HISTORICAL_ROOT / preset.SLOTS_PER_EPOCH = 0 := by
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_div, Nat.div_eq_of_lt small]
  simp only [EpochStage.Edge] at historyOk
  split at historyOk
  · unfold processHistoricalSummariesUpdate at historyOk
    simp only [zero, ↓reduceIte, bind_ok_iff] at historyOk
    obtain ⟨_, _, failed⟩ := historyOk
    cases failed
  · unfold processHistoricalRootsUpdate at historyOk
    simp only [zero, ↓reduceIte, bind_ok_iff] at historyOk
    obtain ⟨_, _, failed⟩ := historyOk
    cases failed

/-- A trace of the stages after a stage cuts at a later stage. -/
theorem EpochTrace.cut_after {config : Config} {checks : SignatureChecks}
    {first last : EpochStage} {state after : BeaconState preset fork}
    (later : last ∈ stagesAfter first)
    (trace : EpochTrace (action config checks) (stagesAfter first) state after) :
    ∃ before next, EpochTrace (action config checks) (stagesBetween first last) state before ∧
      action config checks last before = .ok next ∧
      EpochTrace (action config checks) (stagesAfter last) next after := by
  rw [stagesAfter_eq_cut later] at trace
  exact EpochTrace.cut.mp trace

/-- The stages before a stage, that stage and the stages after it make a successful epoch. -/
theorem processEpoch_of_cut {config : Config} {checks : SignatureChecks}
    {state before next after : BeaconState preset fork} {stage : EpochStage}
    (head : EpochTrace (action config checks) (stagesBefore stage) state before)
    (step : action config checks stage before = .ok next)
    (tail : EpochTrace (action config checks) (stagesAfter stage) next after) :
    processEpoch config checks state = .ok after := by
  rw [processEpoch_eq_run, run_ok_iff, epochStages_eq_cut stage]
  exact EpochTrace.cut.mpr ⟨before, next, head, step, tail⟩

/-- The six stages of an epoch before the pending deposits, with the state after each one.

They run from the state `s` to the state `reset`. -/
structure EpochPrefix (config : Config) (checks : SignatureChecks)
    (s reset : BeaconState preset fork) where
  /-- The state after justification and finalization. -/
  justified : BeaconState preset fork
  /-- The state after the inactivity score updates. -/
  scored : BeaconState preset fork
  /-- The state after the rewards and penalties. -/
  rewarded : BeaconState preset fork
  /-- The state after the registry updates. -/
  registered : BeaconState preset fork
  /-- The state after the slashings. -/
  slashed : BeaconState preset fork
  justifiedOk : Edge config checks .justification s justified
  scoredOk : Edge config checks .inactivity justified scored
  rewardedOk : processRewardsAndPenalties config scored = .ok rewarded
  registeredOk : processRegistryUpdates config rewarded = .ok registered
  slashedOk : processSlashings registered = .ok slashed
  -- The reset of the votes on the deposit contract, before Heze.
  resetOk : Edge config checks .eth1Reset slashed reset

/-- The six stages of an epoch before the pending deposits form one trace. -/
theorem EpochPrefix.trace {config : Config} {checks : SignatureChecks}
    {s reset : BeaconState preset fork} (epoch : EpochPrefix config checks s reset) :
    EpochTrace (action config checks)
      [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset] s reset :=
  .cons (action_cases.mpr epoch.justifiedOk) <| .cons (action_cases.mpr epoch.scoredOk) <|
    .cons (action_cases.mpr epoch.rewardedOk) <| .cons (action_cases.mpr epoch.registeredOk) <|
    .cons (action_cases.mpr epoch.slashedOk) <| .cons (action_cases.mpr epoch.resetOk) .nil

/-- The six stages, then the pending deposits, form one trace. -/
theorem EpochPrefix.depositTrace {config : Config} {checks : SignatureChecks}
    {s reset deposited : BeaconState preset fork} (epoch : EpochPrefix config checks s reset)
    (depositsOk : Edge config checks .pendingDeposits reset deposited) :
    EpochTrace (action config checks)
      [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset,
        .pendingDeposits] s deposited :=
  (append_iff (xs := [.justification, .inactivity, .rewards, .registry, .slashings,
    .eth1Reset]) (ys := [.pendingDeposits])).mpr
    ⟨reset, epoch.trace, .cons (action_cases.mpr depositsOk) .nil⟩

/-- The six stages, then the pending deposits and consolidations, reach the payments. -/
theorem EpochPrefix.epochBeforePayments {config : Config} {checks : SignatureChecks}
    {s reset deposited consolidated : BeaconState preset fork}
    (epoch : EpochPrefix config checks s reset)
    (depositsOk : Edge config checks .pendingDeposits reset deposited)
    (consolidationsOk : Edge config checks .pendingConsolidations deposited consolidated) :
    epochBeforePayments config checks s = .ok consolidated := by
  rw [epochBeforePayments_eq_run]
  exact run_ok_iff.mpr ((append_iff (xs := [.justification, .inactivity, .rewards, .registry,
    .slashings, .eth1Reset, .pendingDeposits]) (ys := [.pendingConsolidations])).mpr
    ⟨deposited, epoch.depositTrace depositsOk,
      .cons (action_cases.mpr consolidationsOk) .nil⟩)

/-- A trace of the six stages of an epoch before the pending deposits names its states. -/
theorem EpochPrefix.of_trace {config : Config} {checks : SignatureChecks}
    {s reset : BeaconState preset fork}
    (trace : EpochTrace (action config checks)
      [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset] s reset) :
    Nonempty (EpochPrefix config checks s reset) := by
  cases trace; rename_i justified justifiedOk trace
  cases trace; rename_i scored scoredOk trace
  cases trace; rename_i rewarded rewardedOk trace
  cases trace; rename_i registered registeredOk trace
  cases trace; rename_i slashed slashedOk trace
  cases trace; rename_i resetOk trace
  cases trace
  exact ⟨⟨justified, scored, rewarded, registered, slashed, action_cases.mp justifiedOk,
    action_cases.mp scoredOk, action_cases.mp rewardedOk, action_cases.mp registeredOk,
    action_cases.mp slashedOk, action_cases.mp resetOk⟩⟩

/-- Split an epoch trace after the effective balance updates. -/
theorem EpochTrace.through_effectiveBalances {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork}
    -- The stages of the epoch transition take `state` to `after`.
    (trace : EpochTrace (action config checks) epochStages state after) :
    -- The first ten stages pass through ten named states.
    ∃ justified scored rewarded registered slashed reset deposited consolidated settled updated,
      -- Justification and finalization give `justified`.
      action config checks .justification state = .ok justified ∧
      -- The inactivity scores give `scored`.
      action config checks .inactivity justified = .ok scored ∧
      -- The rewards and penalties give `rewarded`.
      action config checks .rewards scored = .ok rewarded ∧
      -- The registry updates give `registered`.
      action config checks .registry rewarded = .ok registered ∧
      -- The slashings give `slashed`.
      action config checks .slashings registered = .ok slashed ∧
      -- The reset of the eth1 votes gives `reset`.
      action config checks .eth1Reset slashed = .ok reset ∧
      -- The pending deposits give `deposited`.
      action config checks .pendingDeposits reset = .ok deposited ∧
      -- The pending consolidations give `consolidated`.
      action config checks .pendingConsolidations deposited = .ok consolidated ∧
      -- The builder payments give `settled`.
      action config checks .payments consolidated = .ok settled ∧
      -- The effective balance updates give `updated`.
      action config checks .effectiveBalances settled = .ok updated ∧
      -- The seven later stages take `updated` to `after`.
      EpochTrace (action config checks)
        [.slashingsReset, .randaoReset, .history, .participation, .syncCommittees,
          .proposerLookahead, .ptcWindow, .aggregationWindow] updated
        after := by
  change EpochTrace _ (.justification :: .inactivity :: .rewards :: .registry :: .slashings ::
    .eth1Reset :: .pendingDeposits :: .pendingConsolidations :: .payments ::
    .effectiveBalances :: [.slashingsReset, .randaoReset, .history, .participation,
      .syncCommittees, .proposerLookahead, .ptcWindow, .aggregationWindow]) _ _ at trace
  obtain _ | ⟨justifiedOk, trace⟩ := trace
  obtain _ | ⟨scoredOk, trace⟩ := trace
  obtain _ | ⟨rewardedOk, trace⟩ := trace
  obtain _ | ⟨registeredOk, trace⟩ := trace
  obtain _ | ⟨slashedOk, trace⟩ := trace
  obtain _ | ⟨resetOk, trace⟩ := trace
  obtain _ | ⟨depositedOk, trace⟩ := trace
  obtain _ | ⟨consolidatedOk, trace⟩ := trace
  obtain _ | ⟨settledOk, trace⟩ := trace
  obtain _ | ⟨updatedOk, trace⟩ := trace
  exact ⟨_, _, _, _, _, _, _, _, _, _, justifiedOk, scoredOk, rewardedOk, registeredOk,
    slashedOk, resetOk, depositedOk, consolidatedOk, settledOk, updatedOk, trace⟩

/-- The stages of an epoch from one state to another, cut after the builder payments.

It names the state after each of the first nine stages, with the equation of each stage.

Then come the stages between the payments and the effective balance updates, as a trace.

That update and a trace of the stages after it follow. -/
structure EpochPaymentsRun (config : Config) (checks : SignatureChecks)
    (state after : BeaconState preset fork) where
  /-- The state after justification and finalization. -/
  justified : BeaconState preset fork
  /-- Justification and finalization lead from the first state to the state after them. -/
  justifiedOk : action config checks .justification state = .ok justified
  /-- The state after the inactivity score updates. -/
  scored : BeaconState preset fork
  /-- The inactivity score updates lead from the state after justification. -/
  scoredOk : action config checks .inactivity justified = .ok scored
  /-- The state after the rewards and penalties. -/
  rewarded : BeaconState preset fork
  /-- The rewards and penalties lead from the state after the scores. -/
  rewardedOk : action config checks .rewards scored = .ok rewarded
  /-- The state after the registry updates. -/
  registered : BeaconState preset fork
  /-- The registry updates lead from the state after the rewards. -/
  registeredOk : action config checks .registry rewarded = .ok registered
  /-- The state after the slashings. -/
  slashed : BeaconState preset fork
  /-- The slashings lead from the state after the registry updates. -/
  slashedOk : action config checks .slashings registered = .ok slashed
  /-- The state after the reset of the votes on the deposit contract. -/
  reset : BeaconState preset fork
  /-- The reset of the votes leads from the state after the slashings. -/
  resetOk : action config checks .eth1Reset slashed = .ok reset
  /-- The state after the pending deposits. -/
  deposited : BeaconState preset fork
  /-- The pending deposits lead from the state after the reset. -/
  depositedOk : action config checks .pendingDeposits reset = .ok deposited
  /-- The state after the pending consolidations. -/
  consolidated : BeaconState preset fork
  /-- The pending consolidations lead from the state after the deposits. -/
  consolidatedOk : action config checks .pendingConsolidations deposited = .ok consolidated
  /-- The state after the builder payments. -/
  paid : BeaconState preset fork
  /-- The builder payments lead from the state after the consolidations. -/
  paidOk : action config checks .payments consolidated = .ok paid
  /-- The state before the effective balance updates. -/
  settled : BeaconState preset fork
  /-- A trace of the stages between the payments and the effective balance updates. -/
  settledOk : EpochTrace (action config checks) (stagesBetween .payments .effectiveBalances) paid
    settled
  /-- The state after the effective balance updates. -/
  updated : BeaconState preset fork
  /-- The effective balance updates lead from the state before them. -/
  updatedOk : action config checks .effectiveBalances settled = .ok updated
  /-- A trace of the stages after the effective balance updates, to the last state. -/
  laterOk : EpochTrace (action config checks) (stagesAfter .effectiveBalances) updated after

/-- A trace of the whole stage schedule cuts after the builder payments. -/
theorem EpochTrace.through_payments {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork}
    (trace : EpochTrace (action config checks) epochStages state after) :
    Nonempty (EpochPaymentsRun config checks state after) := by
  rw [epochStages_eq_cut .payments] at trace
  obtain ⟨consolidated, paid, head, paidOk, tail⟩ := EpochTrace.cut.mp trace
  obtain ⟨settled, updated, between, updatedOk, tail⟩ :=
    tail.cut_after (last := .effectiveBalances) (by decide)
  -- The stages before the payments are the first eight stages of the stage schedule.
  change EpochTrace _ [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset,
    .pendingDeposits, .pendingConsolidations] _ _ at head
  obtain _ | ⟨justifiedOk, head⟩ := head
  obtain _ | ⟨scoredOk, head⟩ := head
  obtain _ | ⟨rewardedOk, head⟩ := head
  obtain _ | ⟨registeredOk, head⟩ := head
  obtain _ | ⟨slashedOk, head⟩ := head
  obtain _ | ⟨resetOk, head⟩ := head
  obtain _ | ⟨depositedOk, head⟩ := head
  obtain _ | ⟨consolidatedOk, head⟩ := head
  cases head
  exact ⟨⟨_, justifiedOk, _, scoredOk, _, rewardedOk, _, registeredOk, _, slashedOk, _, resetOk,
    _, depositedOk, _, consolidatedOk, paid, paidOk, settled, between, updated, updatedOk, tail⟩⟩

/-- An epoch splits at its registry updates. -/
theorem processEpoch_registryCut {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork}
    -- The epoch transition takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after) :
    -- It passes through `ready` and `registered`.
    ∃ ready registered,
      -- The three stages before the registry updates take `state` to `ready`.
      EpochTrace (action config checks) [.justification, .inactivity, .rewards] state ready ∧
      -- The registry updates take `ready` to `registered`.
      processRegistryUpdates config ready = .ok registered ∧
      -- The rest of the epoch takes `registered` to `after`.
      EpochTrace (action config checks)
        ([.slashings, .eth1Reset, .pendingDeposits, .pendingConsolidations] ++
          middleStages ++ tailStages) registered after := by
  have trace := processEpoch_trace computed
  change EpochTrace _ ([.justification, .inactivity, .rewards] ++
    (.registry :: ([.slashings, .eth1Reset, .pendingDeposits, .pendingConsolidations] ++
      middleStages ++ tailStages))) state after at trace
  obtain ⟨ready, before, rest⟩ := append_iff.mp trace
  cases rest with
  | cons registry suffix => exact ⟨ready, _, before, action_cases.mp registry, suffix⟩

/-- The RANDAO reset separates the balance updates from history and rotation. -/
theorem processEpoch_randaoCut {config : Config} {checks : SignatureChecks}
    {state after : BeaconState preset fork}
    -- The epoch transition takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after) :
    ∃ cleared mixed rooted rotated synced looked windowed,
      EpochTrace (action config checks)
        (prefixStages ++ [.payments, .effectiveBalances, .slashingsReset]) state cleared ∧
      -- The RANDAO reset takes `cleared` to `mixed`.
      processRandaoMixesReset cleared = .ok mixed ∧
      -- The history stage takes `mixed` to `rooted`.
      Edge config checks .history mixed rooted ∧
      -- The rotation of participation takes `rooted` to `rotated`.
      Edge config checks .participation rooted rotated ∧
      -- The sync committee stage takes `rotated` to `synced`.
      Edge config checks .syncCommittees rotated synced ∧
      -- The proposer lookahead stage takes `synced` to `looked`.
      Edge config checks .proposerLookahead synced looked ∧
      -- The PTC window stage takes `looked` to `after`.
      Edge config checks .ptcWindow looked windowed ∧
      Edge config checks .aggregationWindow windowed after := by
  have trace := processEpoch_trace computed
  change EpochTrace _ ((prefixStages ++ [.payments, .effectiveBalances, .slashingsReset]) ++
    (.randaoReset :: .history :: tailStages)) _ _ at trace
  obtain ⟨cleared, head, tail⟩ := append_iff.mp trace
  cases tail; rename_i reset tail
  cases tail; rename_i history tail
  cases tail; rename_i rotation tail
  cases tail; rename_i sync tail
  cases tail; rename_i lookahead tail
  cases tail; rename_i window tail
  cases tail; rename_i aggregation tail
  cases tail
  exact ⟨cleared, _, _, _, _, _, _, head, reset, action_cases.mp history,
    action_cases.mp rotation, action_cases.mp sync, action_cases.mp lookahead,
    action_cases.mp window, action_cases.mp aggregation⟩

/-- From Altair, the epoch transition first runs the steps that come before the payments. -/
theorem processEpochAltair_eq_epochBeforePayments_bind (config : Config) (checks : SignatureChecks)
    -- A state at Altair or later.
    (state : BeaconState preset fork) (altair : .altair ≤ fork) :
    -- The epoch transition is these steps, run in order.
    processEpochAltair config checks state altair = (do
      -- The steps that come before the payments run first.
      let state ← epochBeforePayments config checks state
      -- From Gloas, the builder pending payments run.
      let state ← (if gloas : .glamsterdam ≤ fork then
          liftAccessor (processBuilderPendingPayments state gloas)
        else pure state)
      -- The effective balances update.
      let state ← processEffectiveBalanceUpdates state
      -- The slashings reset.
      let state ← processSlashingsReset state
      -- The RANDAO mixes reset.
      let state ← processRandaoMixesReset state
      -- From Capella the historical summaries update, and before it the historical roots.
      let state ← if capella : .shapella ≤ fork then processHistoricalSummariesUpdate state capella
        else processHistoricalRootsUpdate state (Nat.lt_of_not_le capella)
      -- The participation flags rotate, and the sync committees update.
      let state := processParticipationFlagUpdates state altair
      let state ← if during : .altair ≤ fork ∧ fork < .pq then
          processSyncCommitteeUpdates state during
        else pure state
      -- From Fulu, the proposer lookahead updates.
      let state ← (if fulu : .fusaka ≤ fork then liftAccessor (processProposerLookahead state fulu)
        else pure state)
      let state ← if gloas : .glamsterdam ≤ fork then
          -- From Gloas, the PTC window updates last.
          liftAccessor (processPtcWindow config state gloas)
        else pure state
      if pq : .pq ≤ fork then liftAccessor (processAggregationCommitteeWindow config state pq)
      else pure state) := by
  rw [processEpochAltair_eq_run, epochBeforePayments_eq_run]
  by_cases pq : Fork.pq ≤ fork
  · have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) pq
    have fulu : Fork.fusaka ≤ fork := Nat.le_trans (by decide) pq
    have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
    have late : ¬fork < Fork.pq := Nat.not_lt.mpr pq
    simp [epochStages, run, List.foldlM_append, middleStages, tailStages,
      List.foldlM_cons, action, altair, capella, fulu, gloas, pq, late]
  · have early : fork < Fork.pq := Nat.lt_of_not_le pq
    by_cases capella : Fork.shapella ≤ fork <;>
      simp [epochStages, run, List.foldlM_append, middleStages, tailStages,
        List.foldlM_cons, action, altair, capella, pq, early]

end EthLib.Consensus
