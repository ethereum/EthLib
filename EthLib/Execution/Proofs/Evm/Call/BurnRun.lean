module

public import EthLib.Execution.Proofs.Evm.Call.Burn

/-!
# Proofs: the log of burns of a run of a frame, a call or a creation

A certificate of a run gives its log of burns, and follows the interpreter.

The supply at the end plus the total of the log is the supply at the start.

A run from a given start has one end, so every certificate from that start has the same total.

Every successful call and creation has a certificate.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- Where a certified run starts.

It starts from a frame, or from the frame of a message that may run a precompile.

It may also start from a call or a creation. -/
inductive BurnStart (fork : Fork) (Meter : Type) where
  | frame (evm : Evm fork Meter)
  | body (evm : Evm fork Meter)
  | call (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
  | create (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)

/-- The state at the start of the run. -/
def BurnStart.state : BurnStart fork Meter → TransactionState
  | .frame evm | .body evm => evm.state
  | .call _ state _ _ | .create _ state _ _ => state

/-- The message of the start of the run. -/
def BurnStart.message : BurnStart fork Meter → Message fork
  | .frame evm | .body evm => evm.message
  | .call message _ _ _ | .create message _ _ _ => message

/-- The start of a message that a caller sends: a call when it has a target, else a creation.

It starts from the state of the caller, a child of its substate and a new meter. -/
def BurnStart.child (caller : Evm fork Meter) (message : Message fork) : BurnStart fork Meter :=
  match message.target with
  | some _ => .call message caller.state caller.substate.child
      (GasMeter.start message.gas message.reservoir)
  | none => .create message caller.state caller.substate.child
      (GasMeter.start message.gas message.reservoir)

/-- A message starts with the message that the caller sends. -/
theorem BurnStart.message_child (caller : Evm fork Meter) (message : Message fork) :
    (BurnStart.child caller message).message = message := by
  unfold BurnStart.child
  split <;> rfl

/-- A message with a target starts as a call. -/
theorem BurnStart.child_eq_call {caller : Evm fork Meter} {message : Message fork}
    (target : message.target ≠ none) :
    BurnStart.child caller message = .call message caller.state caller.substate.child
      (GasMeter.start message.gas message.reservoir) := by
  obtain ⟨_, ht⟩ := Option.ne_none_iff_exists'.mp target
  unfold BurnStart.child
  rw [ht]

/-- A message with no target starts as a creation. -/
theorem BurnStart.child_eq_create {caller : Evm fork Meter} {message : Message fork}
    (target : message.target = none) :
    BurnStart.child caller message = .create message caller.state caller.substate.child
      (GasMeter.start message.gas message.reservoir) := by
  unfold BurnStart.child
  rw [target]

/-- A message starts with the state of the caller that sends it. -/
theorem BurnStart.state_child (caller : Evm fork Meter) (message : Message fork) :
    (BurnStart.child caller message).state = caller.state := by
  unfold BurnStart.child
  split <;> rfl

/-- A certificate that a run from `start` ends in a frame, with a log of its burns.

Each rule takes one step of the interpreter from a running frame, or stops the run. -/
inductive RunBurns (fork : Fork) (Meter : Type) [GasMeter Meter] :
    BurnStart fork Meter → Evm fork Meter → BurnLog → Prop
  -- A frame that is not running ends the run.
  | stopped (evm : Evm fork Meter) (h : evm.running = false) :
      RunBurns fork Meter (.frame evm) evm .empty
  -- A running frame halts when its step fails with an error that does not abort.
  --
  -- A step that halts with an error adds nothing.
  | halt {evm : Evm fork Meter} {error : EvmError} (running : evm.running = true)
      (h : step fork evm = .error error) (notAborts : error.aborts = false) :
      RunBurns fork Meter (.frame evm) (exceptionalHalt evm error) .empty
  -- A step that gives the next frame adds its log, and the run goes on from that frame.
  | next {evm after ended : Evm fork Meter} {rest : BurnLog} (running : evm.running = true)
      (h : step fork evm = .ok (.next after))
      (tail : RunBurns fork Meter (.frame after) ended rest) :
      RunBurns fork Meter (.frame evm) ended (.append (stepBurnLog evm after) rest)
  -- A step that sends a message adds the log of the run of the message, once the caller resumes.
  | child {evm caller child after ended : Evm fork Meter} {message : Message fork}
      {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} {middle rest : BurnLog}
      (running : evm.running = true) (h : step fork evm = .ok (.child caller message resume))
      (run : RunBurns fork Meter (BurnStart.child caller message) child middle)
      (resumed : resume child = .ok after)
      (tail : RunBurns fork Meter (.frame after) ended rest) :
      RunBurns fork Meter (.frame evm) ended (.append middle rest)
  -- A resume that fails with an error that does not abort halts the frame, and rolls back that log.
  | failedResume {evm caller child : Evm fork Meter} {message : Message fork}
      {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} {middle : BurnLog}
      {error : EvmError}
      (running : evm.running = true) (h : step fork evm = .ok (.child caller message resume))
      (run : RunBurns fork Meter (BurnStart.child caller message) child middle)
      (resumed : resume child = .error error) (notAborts : error.aborts = false) :
      RunBurns fork Meter (.frame evm) (exceptionalHalt evm error) (.rollback middle)
  -- A message that selects no precompile and calls no protocol verifier runs its frame.
  | bodyFrame {evm ended : Evm fork Meter} {log : BurnLog}
      (selected : precompileAddress fork evm.message = none)
      (plain : evm.message.codeAddress.filter (isProtocolVerifier fork) = none)
      (run : RunBurns fork Meter (.frame evm) ended log) :
      RunBurns fork Meter (.body evm) ended log
  -- The frame stops when the message disables precompiles, or when no precompile runs.
  --
  -- A message to a protocol verifier selects no precompile.
  | skipPrecompile (evm : Evm fork Meter) (address : Nat)
      (selected : precompileAddress fork evm.message = some address)
      (plain : evm.message.codeAddress.filter (isProtocolVerifier fork) = none)
      (skipped : evm.message.disablePrecompiles = true ∨
        runPrecompile fork address evm = .ok none) :
      RunBurns fork Meter (.body evm) { evm with running := false } .empty
  -- The frame of a message to a protocol verifier stops when the message disables precompiles.
  | verifierSkip {address : Base.Address} (evm : Evm fork Meter)
      (selected : evm.message.codeAddress.filter (isProtocolVerifier fork) = some address)
      (skipped : evm.message.disablePrecompiles = true) :
      RunBurns fork Meter (.body evm) { evm with running := false } .empty
  -- Otherwise that frame halts in the verifier.
  | verifierHalt {address : Base.Address} (evm : Evm fork Meter)
      (selected : evm.message.codeAddress.filter (isProtocolVerifier fork) = some address)
      (enabled : evm.message.disablePrecompiles = false) :
      RunBurns fork Meter (.body evm) (exceptionalHalt evm (.protocolVerifierCall address)) .empty
  -- A precompile runs when the message does not disable precompiles.
  | precompile {address : Nat} {evm after : Evm fork Meter}
      (selected : precompileAddress fork evm.message = some address)
      (plain : evm.message.codeAddress.filter (isProtocolVerifier fork) = none)
      (enabled : evm.message.disablePrecompiles = false)
      (h : runPrecompile fork address evm = .ok (some after)) :
      RunBurns fork Meter (.body evm) after .empty
  -- A call runs its code, or a precompile, from the state it enters.
  --
  -- It rolls back when it ends with an error, and its log then counts for nothing.
  | call {message : Message fork} {state entry : TransactionState}
      {substate entrySubstate : Substate} {meter : Meter} {ended : Evm fork Meter} {log : BurnLog}
      (entered : Entered fork message state substate entry entrySubstate)
      (run : RunBurns fork Meter (.body (startFrame message entry entrySubstate meter)) ended log)
      (sameBlockState : ended.state.blockState = state.blockState) :
      RunBurns fork Meter (.call message state substate meter) (rollbackOnError state ended)
        (if ended.error.isSome then .rollback log else log)
  -- A creation prepares its account, runs as a call, and deposits its code.
  --
  -- A creation whose deposit rolls back the state, as when it fails, counts nothing of its log.
  | createRollback {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {evm after : Evm fork Meter} {log : BurnLog}
      (preparation : prepareCreation fork state message.currentTarget = .ok prepared)
      (run : RunBurns fork Meter (.call message prepared substate meter) evm log)
      (deposit : depositCode fork state evm = .ok after)
      (rolled : after.state = evm.state.restoreTxState state)
      (sameBlockState : evm.state.blockState = state.blockState) :
      RunBurns fork Meter (.create message state substate meter) after (.rollback log)
  -- When that rollback leaves the state as it was, this rule, which keeps the log, applies too.
  --
  -- That log then has a total of 0, as the supply is unchanged.
  | createKeep {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {evm after : Evm fork Meter} {log : BurnLog}
      (preparation : prepareCreation fork state message.currentTarget = .ok prepared)
      (run : RunBurns fork Meter (.call message prepared substate meter) evm log)
      (deposit : depositCode fork state evm = .ok after)
      (kept : after.state = evm.state ∨
        evm.state.setCode fork evm.message.currentTarget evm.output = .ok after.state ∨
        ∃ codeHash, after.state =
          (evm.state.adoptCode evm.message.currentTarget codeHash).clearPendingCode
            evm.message.currentTarget) :
      RunBurns fork Meter (.create message state substate meter) after log

/-- The frames that a run from `start` reaches, by the same steps as a certificate. -/
inductive RunReaches (fork : Fork) (Meter : Type) [GasMeter Meter] :
    BurnStart fork Meter → Evm fork Meter → Prop
  -- A run of a frame reaches that frame.
  | here (evm : Evm fork Meter) : RunReaches fork Meter (.frame evm) evm
  -- A running frame reaches what the frame after its step reaches.
  | next {evm after reached : Evm fork Meter} (running : evm.running = true)
      (h : step fork evm = .ok (.next after))
      (tail : RunReaches fork Meter (.frame after) reached) :
      RunReaches fork Meter (.frame evm) reached
  -- A step that sends a message reaches what the run of that message reaches.
  | childRun {evm caller reached : Evm fork Meter} {message : Message fork}
      {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} (running : evm.running = true)
      (h : step fork evm = .ok (.child caller message resume))
      (run : RunReaches fork Meter (BurnStart.child caller message) reached) :
      RunReaches fork Meter (.frame evm) reached
  -- If a certified run of the message ends and the caller resumes, it reaches what that frame does.
  | childTail {evm caller child after reached : Evm fork Meter} {message : Message fork}
      {resume : Evm fork Meter → Except EvmError (Evm fork Meter)} {middle : BurnLog}
      (running : evm.running = true) (h : step fork evm = .ok (.child caller message resume))
      (run : RunBurns fork Meter (BurnStart.child caller message) child middle)
      (resumed : resume child = .ok after) (tail : RunReaches fork Meter (.frame after) reached) :
      RunReaches fork Meter (.frame evm) reached
  -- A message that selects no precompile reaches what its frame reaches.
  | body {evm reached : Evm fork Meter} (selected : precompileAddress fork evm.message = none)
      (run : RunReaches fork Meter (.frame evm) reached) :
      RunReaches fork Meter (.body evm) reached
  -- A call reaches what the frame of the state it enters reaches.
  | call {message : Message fork} {state entry : TransactionState}
      {substate entrySubstate : Substate} {meter : Meter} {reached : Evm fork Meter}
      (entered : Entered fork message state substate entry entrySubstate)
      (run : RunReaches fork Meter (.body (startFrame message entry entrySubstate meter)) reached) :
      RunReaches fork Meter (.call message state substate meter) reached
  -- A creation reaches what the call of its init code reaches, after the account is prepared.
  | create {message : Message fork} {state prepared : TransactionState}
      {substate : Substate} {meter : Meter} {reached : Evm fork Meter}
      (preparation : prepareCreation fork state message.currentTarget = .ok prepared)
      (run : RunReaches fork Meter (.call message prepared substate meter) reached) :
      RunReaches fork Meter (.create message state substate meter) reached

/-- The frames reached from a reached frame are reached. -/
theorem RunReaches.trans {start : BurnStart fork Meter} {evm reached : Evm fork Meter}
    (h : RunReaches fork Meter start evm) (tail : RunReaches fork Meter (.frame evm) reached) :
    RunReaches fork Meter start reached := by
  induction h with
  | here _ => exact tail
  | next running hs _ ih => exact .next running hs (ih tail)
  | childRun running hs _ ih => exact .childRun running hs (ih tail)
  | childTail running hs run resumed _ ih => exact .childTail running hs run resumed (ih tail)
  | body selected _ ih => exact .body selected (ih tail)
  | call entered _ ih => exact .call entered (ih tail)
  | create preparation _ ih => exact .create preparation (ih tail)

/-- Every frame that a run from `start` reaches meets `P`. -/
def ReachesAll (P : Evm fork Meter → Prop) (start : BurnStart fork Meter) : Prop :=
  ∀ reached, RunReaches fork Meter start reached → P reached

/-- No frame that a run from `start` reaches runs at `address`.

A precompile runs no frame. -/
def RunsAway (address : Address) (start : BurnStart fork Meter) : Prop :=
  ReachesAll (fun reached => reached.message.currentTarget ≠ address) start

/-- A certified run of a frame that ends with no error ends in a frame that it reaches. -/
theorem RunBurns.reaches_of_frame {start : BurnStart fork Meter} {ended : Evm fork Meter}
    {log : BurnLog} (h : RunBurns fork Meter start ended log) :
    ∀ evm, start = .frame evm → ended.error = none → RunReaches fork Meter (.frame evm) ended := by
  induction h with
  | stopped evm _ =>
    intro e he _
    cases he
    exact .here _
  | next running hstep _ ih =>
    intro e he herr
    cases he
    exact .next running hstep (ih _ rfl herr)
  | child running hstep run resumed _ _ ihTail =>
    intro e he herr
    cases he
    exact .childTail running hstep run resumed (ihTail _ rfl herr)
  -- An exceptional halt ends with an error.
  | halt | failedResume => intro _ _ herr; simp [exceptionalHalt] at herr
  | _ => intro _ he; cases he

/-- A certified call that selects no precompile and ends with no error ends in a frame it reaches.

The code address must not be a protocol verifier, whose frame stops without running its code.
-/
theorem RunBurns.reaches_of_call {message : Message fork} {state : TransactionState}
    {substate : Substate} {meter : Meter} {ended : Evm fork Meter} {log : BurnLog}
    (h : RunBurns fork Meter (.call message state substate meter) ended log)
    (selected : precompileAddress fork message = none)
    (plain : message.codeAddress.filter (isProtocolVerifier fork) = none)
    (herr : ended.error = none) :
    RunReaches fork Meter (.call message state substate meter) ended := by
  cases h with
  | @call _ _ _ _ _ _ ended _ entered run _ =>
    -- With no error, the call ends in the frame of its code, with nothing rolled back.
    have hnone : ended.error = none := by
      unfold rollbackOnError at herr
      split at herr <;> exact herr
    rw [show rollbackOnError state ended = ended by simp [rollbackOnError, hnone]]
    cases run with
    | bodyFrame _ _ run => exact .call entered (.body selected (run.reaches_of_frame _ rfl hnone))
    | skipPrecompile _ _ selected' _ _ => simp [startFrame, selected] at selected'
    | precompile selected' _ _ _ => simp [startFrame, selected] at selected'
    | verifierSkip _ selected' _ => simp [startFrame, plain] at selected'
    | verifierHalt _ selected' _ => simp [startFrame, plain] at selected'

/-- A certified run ends with the start supply, less the total of its log.

The fork must be before Hegotá, or the frame of the transaction must not approve payment.

From Hegotá, an APPROVE with payment debits the payer by the maximal cost, by EIP-8141.

That drop is not in the log, and an approval without payment keeps the state. -/
theorem RunBurns.supply {start : BurnStart fork Meter} {ended : Evm fork Meter} {log : BurnLog}
    (h : RunBurns fork Meter start ended log)
    (nopay : fork < .hegota ∨ NoPayment start.message.txEnv) :
    ended.state.supply + log.total = start.state.supply := by
  induction h with
  | stopped => rfl
  | halt => rfl
  | next _ step _ ih =>
    have := supply_of_step_eq_next nopay step
    -- The step keeps the message, so the next frame approves no payment too.
    have ih := ih (by
      simp only [BurnStart.message]
      rw [(StepRules.step_keepsMessageCode step).1]
      exact nopay)
    simp only [BurnLog.total, BurnStart.state] at *
    omega
  | child _ step _ resumed _ ihChild ihTail =>
    have hw := supply_of_step_eq_child step
    have hc := sameContext_of_step_eq_child step resumed
    -- The message and the caller that resumes have the transaction of the frame.
    have ihChild := ihChild (by
      rw [BurnStart.message_child, (env_of_step_eq_child step).2]
      exact nopay)
    have ihTail := ihTail (by
      simp only [BurnStart.message]
      rw [hc.message, message_incorporateChild, (StepRules.step_keepsMessageCode step).1.1]
      exact nopay)
    simp only [BurnStart.state] at ihTail
    rw [hc.state, state_incorporateChild] at ihTail
    rw [BurnStart.state_child] at ihChild
    simp only [BurnLog.total, BurnStart.state] at *
    omega
  | failedResume => rfl
  | bodyFrame _ _ _ ih => exact ih nopay
  | skipPrecompile => rfl
  | verifierSkip => rfl
  | verifierHalt => rfl
  | precompile _ _ _ h =>
    exact TransactionState.supply_eq_of_sameOutside (staticStep_runPrecompile h).state
  | @call message state entry substate entrySubstate meter ended log entered _ hp ih =>
    have entrySupply := supply_entered entered
    have ih := ih nopay
    unfold rollbackOnError
    split
    · simp only [BurnLog.total, BurnStart.state, Nat.add_zero]
      exact TransactionState.supply_restoreTxState hp
    · change ended.state.supply + log.total = entry.supply at ih
      simp only [BurnStart.state]
      omega
  | createRollback _ _ _ rolled hp _ =>
    rw [rolled]
    exact TransactionState.supply_restoreTxState hp
  | @createKeep message state preparedState substate meter evm after log prepared _ _ kept ih =>
    have startSupply := supply_prepareCreation prepared
    have ih := ih nopay
    rcases kept with kept | coded | ⟨codeHash, adopted⟩
    · rw [kept]
      exact ih.trans startSupply
    · rw [TransactionState.supply_setCode coded]
      exact ih.trans startSupply
    · have hsupply : ((evm.state.adoptCode evm.message.currentTarget codeHash).clearPendingCode
          evm.message.currentTarget).supply = evm.state.supply :=
        TransactionState.supply_adoptCode _ _ _
      rw [adopted, hsupply]
      exact ih.trans startSupply

/-- Two certified runs from the same start end in the same frame. -/
theorem RunBurns.ended_eq {start : BurnStart fork Meter} {ended ended' : Evm fork Meter}
    {log log' : BurnLog} (h : RunBurns fork Meter start ended log)
    (h' : RunBurns fork Meter start ended' log') : ended' = ended := by
  induction h generalizing ended' log' with
  | stopped | halt | skipPrecompile | precompile | verifierSkip | verifierHalt =>
    cases h' <;> simp_all
  | next _ _ _ ih | bodyFrame _ _ _ ih =>
    cases h' <;> simp_all
    exact ih ‹_›
  | child _ hs _ resumed _ ihRun ihTail =>
    cases h' with
    | child _ hs' run' resumed' tail' =>
      rw [hs] at hs'
      cases hs'
      cases ihRun run'
      rw [resumed] at resumed'
      cases resumed'
      exact ihTail tail'
    | failedResume _ hs' run' resumed' =>
      rw [hs] at hs'
      cases hs'
      cases ihRun run'
      rw [resumed] at resumed'
      cases resumed'
    | _ => simp_all
  | failedResume _ hs _ resumed _ ihRun =>
    cases h' with
    | child _ hs' run' resumed' =>
      rw [hs] at hs'
      cases hs'
      cases ihRun run'
      rw [resumed] at resumed'
      cases resumed'
    | failedResume _ hs' run' resumed' =>
      rw [hs] at hs'
      cases hs'
      cases ihRun run'
      rw [resumed] at resumed'
      cases resumed'
      rfl
    | _ => simp_all
  | call entered _ _ ih =>
    cases h' with
    | call entered' run' =>
      obtain ⟨rfl, rfl⟩ := entered.unique entered'
      rw [ih run']
  | createRollback preparation _ deposit _ _ ih | createKeep preparation _ deposit _ ih =>
    cases h' with
    | createRollback preparation' run' deposit' | createKeep preparation' run' deposit' =>
      rw [preparation] at preparation'
      cases preparation'
      cases ih run'
      rw [deposit] at deposit'
      cases deposit'
      rfl

/-- Each burn that a certified log counts is the burn of a step of SELFDESTRUCT that the run takes.

The run reaches a running frame whose step runs SELFDESTRUCT, in the account the burn is from.

The burn is the burn of that step, and it is above 0. -/
theorem RunBurns.counted {start : BurnStart fork Meter} {ended : Evm fork Meter} {log : BurnLog}
    {originator beneficiary : Address} {amount : Nat} (h : RunBurns fork Meter start ended log)
    (counted : log.Counted originator beneficiary amount) :
    ∃ evm after : Evm fork Meter, RunReaches fork Meter start evm ∧ evm.running = true ∧
      step fork evm = .ok (.next after) ∧ RunsSelfdestruct evm ∧
      originator = evm.message.currentTarget ∧
      amount = selfdestructBurn fork evm.state originator beneficiary ∧ amount ≠ 0 := by
  induction h with
  | stopped => exact counted.elim
  | halt => exact counted.elim
  | next running step _ ih =>
    rcases counted with c | c
    · obtain ⟨runs, o, a, nonzero⟩ := counted_stepBurnLog (Meter := Meter) c
      exact ⟨_, _, .here _, running, step, runs, o, a, nonzero⟩
    · obtain ⟨evm, after, reached, rest⟩ := ih c
      exact ⟨evm, after, .next running step reached, rest⟩
  | child running step run resumed _ ihChild ihTail =>
    rcases counted with c | c
    · obtain ⟨evm, after, reached, rest⟩ := ihChild c
      exact ⟨evm, after, .childRun running step reached, rest⟩
    · obtain ⟨evm, after, reached, rest⟩ := ihTail c
      exact ⟨evm, after, .childTail running step run resumed reached, rest⟩
  | failedResume => exact counted.elim
  | bodyFrame selected _ _ ih =>
    obtain ⟨evm, after, reached, rest⟩ := ih counted
    exact ⟨evm, after, .body selected reached, rest⟩
  | skipPrecompile => exact counted.elim
  | verifierSkip => exact counted.elim
  | verifierHalt => exact counted.elim
  | precompile => exact counted.elim
  | call entered _ _ ih =>
    split at counted
    · exact counted.elim
    · obtain ⟨evm, after, reached, rest⟩ := ih counted
      exact ⟨evm, after, .call entered reached, rest⟩
  | createRollback => exact counted.elim
  | createKeep preparation _ _ _ ih =>
    obtain ⟨evm, after, reached, rest⟩ := ih counted
    exact ⟨evm, after, .create preparation reached, rest⟩

/-- From Glamsterdam, a certified log counts no burn, so its total is 0. -/
theorem RunBurns.total_eq_zero_of_glamsterdam {start : BurnStart fork Meter}
    {ended : Evm fork Meter} {log : BurnLog} (hfork : .glamsterdam ≤ fork)
    (h : RunBurns fork Meter start ended log) : log.total = 0 := by
  refine BurnLog.total_eq_zero_of_not_counted fun originator beneficiary amount counted => ?_
  obtain ⟨_, _, _, _, _, _, _, hamount, nonzero⟩ := h.counted counted
  have early := (of_selfdestructBurn_ne_zero fun zero => nonzero (hamount.trans zero)).2
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le early hfork)

/-- Two numbers are equal when both are 0 from Glamsterdam and they are equal before Hegotá. -/
theorem eq_of_glamsterdam_of_lt_hegota {a b : Nat} (late : .glamsterdam ≤ fork → a = 0 ∧ b = 0)
    (early : fork < .hegota → a = b) : a = b := by
  by_cases hfork : .glamsterdam ≤ fork
  · rw [(late hfork).1, (late hfork).2]
  -- Glamsterdam comes before Hegotá.
  exact early (Nat.lt_of_lt_of_le (Nat.not_le.mp hfork)
    (by decide : Fork.glamsterdam.ctorIdx ≤ Fork.hegota.ctorIdx))

/-- Two certified runs from the same start have the same total.

So the total is a function of the run, whatever the certificate. -/
theorem RunBurns.total_eq {start : BurnStart fork Meter} {ended ended' : Evm fork Meter}
    {log log' : BurnLog} (h : RunBurns fork Meter start ended log)
    (h' : RunBurns fork Meter start ended' log') : log'.total = log.total := by
  -- From Glamsterdam, no log counts a burn.
  refine eq_of_glamsterdam_of_lt_hegota (fun hfork =>
    ⟨h'.total_eq_zero_of_glamsterdam hfork, h.total_eq_zero_of_glamsterdam hfork⟩) fun early => ?_
  -- Before Hegotá, APPROVE is no instruction, so both totals are the drop of the supply.
  have same := h.ended_eq h'
  subst same
  have := h.supply (.inl early)
  have := h'.supply (.inl early)
  omega

/-- Every successful run of a frame has a certificate.

The runner of its messages must give a certificate of each message that it runs. -/
theorem runBurns_runFrame [LawfulGasMeter Meter] {bound : Nat}
    {runChild : MessageRunner fork Meter bound}
    (runs : RunnerEnsures (fun caller message child =>
      ∃ log, RunBurns fork Meter (BurnStart.child caller message) child log) runChild)
    {evm ended : Evm fork Meter} {within : GasMeter.gasHeld evm.gas ≤ bound}
    (h : runFrame (step fork) (step_decreases fork) bound runChild evm within = .ok ended) :
    ∃ log, RunBurns fork Meter (.frame evm) ended log := by
  revert h
  refine runFrame_induct
    (motive := fun evm _ r => r = .ok ended → ∃ log, RunBurns fork Meter (.frame evm) ended log)
    ?case1 ?case2 ?case3 ?case4 ?case5 ?case6 ?case7 ?case8 evm within
  all_goals (intros; rename_i h)
  case case1 => cases h
  case case2 =>
    cases h
    exact ⟨.empty, .halt (by assumption) (by assumption) (Bool.eq_false_iff.mpr (by assumption))⟩
  case case3 =>
    rename_i result _ ih
    obtain ⟨rest, tail⟩ := ih h
    exact ⟨_, .next (by assumption) result tail⟩
  case case4 => cases h
  case case5 => cases h
  case case6 =>
    rename_i hstep _ _ _ hchild _ resumed _
    cases h
    obtain ⟨middle, run⟩ := runs _ _ _ _ hchild
    exact ⟨.rollback middle,
      .failedResume (by assumption) hstep run resumed (Bool.eq_false_iff.mpr (by assumption))⟩
  case case7 =>
    rename_i hstep _ _ _ hchild _ resumed _ ih
    obtain ⟨middle, run⟩ := runs _ _ _ _ hchild
    obtain ⟨rest, tail⟩ := ih h
    exact ⟨.append middle rest, .child (by assumption) hstep run resumed tail⟩
  case case8 =>
    cases h
    exact ⟨.empty, .stopped _ (Bool.eq_false_iff.mpr (by assumption))⟩

private theorem childRelByKind_burns
    -- The caller, the message it sends and the frame the message ends in.
    {caller : Evm fork Meter} {message : Message fork} {child : Evm fork Meter}
    -- The caller and the ended frame are related by the kind of the message.
    (c : ChildRelByKind
      -- For a call, a certified run from the call ends in the frame, and the block state stays.
      (fun (message : Message fork) state substate (meter : Meter) ended =>
        (∃ log, RunBurns fork Meter (.call message state substate meter) ended log) ∧
          ended.state.blockState = state.blockState)
      -- For a creation, a certified run from it ends in the frame, and the block state stays.
      (fun (message : Message fork) state substate (meter : Meter) ended =>
        (∃ log, RunBurns fork Meter (.create message state substate meter) ended log) ∧
          ended.state.blockState = state.blockState) caller message child) :
    -- A certificate of the run from the start of the message ends in the frame `child`.
    (∃ log, RunBurns fork Meter (BurnStart.child caller message) child log) ∧
      -- The state of that frame has the block state of the caller.
      child.state.blockState = caller.state.blockState := by
  unfold ChildRelByKind ChildRel at c
  unfold BurnStart.child
  split at c <;> rename_i h <;> simp only [h] <;> exact c

/-- Every successful call and creation has a certificate of its run. -/
theorem processMessage_runBurns [LawfulGasMeter Meter]
    -- The gas of the message.
    (n : Nat) :
    -- The first part covers every call, with any message, state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message.
      (held : GasMeter.gasHeld meter ≤ message.gas),
      -- The message has the gas `n`.
      message.gas = n →
      -- The call succeeds and ends with `ended`.
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        -- A certificate of the run from the call ends in that frame, with some log of burns.
        ∃ log, RunBurns fork Meter (.call message state substate meter) ended.val log) ∧
    -- The second part covers every creation, with any message, state, substate and meter.
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      -- The meter holds at most the gas of the message.
      (held : GasMeter.gasHeld meter ≤ message.gas),
      -- The message has the gas `n`.
      message.gas = n →
      -- The creation succeeds and ends with `ended`.
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        -- A certificate of the run from the creation ends in that frame, with some log of burns.
        ∃ log, RunBurns fork Meter (.create message state substate meter) ended.val log) := by
  -- The proof is by strong induction on the gas of the message, for calls and creations together.
  have key := processMessage_frame_byKind (fork := fork) (Meter := Meter)
    (F := fun a b => (∃ log, RunBurns fork Meter (.body a) b log) ∧
      b.state.blockState = a.state.blockState)
    (Mcall := fun message state substate meter ended =>
      (∃ log, RunBurns fork Meter (.call message state substate meter) ended log) ∧
        ended.state.blockState = state.blockState)
    (Mcreate := fun message state substate meter ended =>
      (∃ log, RunBurns fork Meter (.create message state substate meter) ended log) ∧
        ended.state.blockState = state.blockState)
    (by
      intro _ _ _ _ _ runs selected plain h
      have both := fun caller message lt ended hran =>
        childRelByKind_burns (runs caller message lt ended hran)
      obtain ⟨log, run⟩ := runBurns_runFrame (fun c m lt e hr => (both c m lt e hr).1) h
      exact ⟨⟨log, .bodyFrame selected plain run⟩,
        blockState_runFrame (fun c m lt e hr => (both c m lt e hr).2) h⟩)
    (fun evm selected plain skipped => ⟨⟨_, .skipPrecompile evm _ selected plain skipped⟩, rfl⟩)
    (fun selected plain enabled h =>
      ⟨⟨_, .precompile selected plain enabled h⟩, (staticStep_runPrecompile h).blockState⟩)
    (fun evm selected skipped => ⟨⟨_, .verifierSkip evm selected skipped⟩, rfl⟩)
    (fun evm selected enabled => ⟨⟨_, .verifierHalt evm selected enabled⟩, rfl⟩)
    (by
      intro message state entry substate entrySubstate meter ended hentry hrun
      obtain ⟨⟨log, run⟩, hp⟩ := hrun
      have hp' : ended.state.blockState = state.blockState := hp.trans (blockState_entered hentry)
      exact ⟨⟨_, .call hentry run hp'⟩, (blockState_rollbackOnError state ended).trans hp'⟩)
    (by
      intro message state prepared substate meter evm after hprep hm hd
      obtain ⟨⟨log, run⟩, hp⟩ := hm
      have hp' := hp.trans (blockState_prepareCreation hprep)
      refine ⟨?_, (blockState_depositCode hd).trans hp'⟩
      rcases (depositCode_cases hd).2.2 with rolled | kept | coded | ⟨codeHash, -, adopted⟩
      · exact ⟨_, .createRollback hprep run hd rolled hp'⟩
      · exact ⟨_, .createKeep hprep run hd (.inl kept)⟩
      · exact ⟨_, .createKeep hprep run hd (.inr (.inl coded))⟩
      · exact ⟨_, .createKeep hprep run hd (.inr (.inr ⟨codeHash, adopted⟩))⟩)
    n
  exact ⟨fun message state substate meter held hn ended h =>
      (key.1 message state substate meter held hn ended h).1,
    fun message state substate meter held hn ended h =>
      (key.2 message state substate meter held hn ended h).1⟩

end EthLib.Execution.Evm
