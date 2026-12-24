module

public import EthLib.Execution.Proofs.Evm.Logic.FailsOn
public import EthLib.Execution.Proofs.Evm.Logic.MeterReach
public import EthLib.Execution.Proofs.Evm.Logic.Message
public import Mathlib.Logic.Relation

/-!
# Proofs: runs that send messages under the state gas meter

A triple under an assumption on the frames that end messages carries to the state gas meter.

Under one counter, each message ends with the frame of the runner of the state gas meter.

That frame keeps at most the gas of the message under one counter.

Source: the reservoir of [EIP-8037][eip8037].

[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Fork U256)

variable {fork : Fork}

/-! ## A frame under the state gas meter seen under one counter -/

/-- A frame under the state gas meter, seen under one counter as the frame that ends `message`.

Its execution gas is capped by the gas of `message`.

It carries `message`, with the current target of the frame, which its caller reads. -/
def lowerMeter (evm : Evm fork StateGasMeter) (message : Message fork) : Evm fork Nat :=
  { pc := evm.pc
    stack := evm.stack
    memory := evm.memory
    code := evm.code
    validJumpDestinations := evm.validJumpDestinations
    gas := min evm.gas.gasLeft message.gas
    running := evm.running
    message := { message with currentTarget := evm.message.currentTarget }
    output := evm.output
    returnData := evm.returnData
    state := evm.state
    substate := evm.substate
    error := evm.error }

/-- A frame follows itself seen under one counter, with the message that it carries there. -/
theorem followsMeter_lowerMeter (evm : Evm fork StateGasMeter) (message : Message fork) :
    FollowsMeter (lowerMeter evm message)
      { evm with message := (lowerMeter evm message).message } :=
  ⟨evm.gas, Nat.min_le_left _ _, rfl⟩

/-- A frame seen under one counter holds at most the gas of its message. -/
theorem gasHeld_lowerMeter_le (evm : Evm fork StateGasMeter) (message : Message fork) :
    GasMeter.gasHeld (lowerMeter evm message).gas ≤ message.gas :=
  Nat.min_le_right _ _

/-! ## The gas of a call or a creation that sends a message -/

section Child

variable {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]

/-- A call that has paid more than the gas of its message sends it, from a frame that has paid. -/
private theorem finishCall_child_pays {kind : CallKind} {call : CallOperands} {callee : Callee}
    -- Take the gas passed on, the state gas of a new account, the growth, the payment and frames.
    {subCall newAccount expandBy cost : Nat} {before evm caller : Evm fork Meter}
    -- Take the message and the resume of the caller.
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The frame `evm` holds at least `cost` less gas than `before`, and runs as it does.
    (paid : Pays cost before evm)
    -- The gas of the message is less than that payment.
    (lt : subCall < cost)
    -- The end of the call sends `message` from `caller`.
    (h : finishCall kind call callee subCall newAccount expandBy evm =
      .ok (.child caller message resume)) :
    -- The caller holds more than the message's gas less than `before` holds, and runs as it does.
    Pays (message.gas + 1) before caller ∧
      -- The resume is that of a call from `caller`, for some output range.
      ∃ newAccount outputStart outputSize,
        resume = resumeCall fork caller newAccount outputStart outputSize := by
  rcases finishCall_eq_ok h with ⟨-, ⟨_, hc, -⟩ | ⟨-, -, hc⟩⟩
  · cases hc
  · cases hc
    exact ⟨(paid.callerFrame expandBy).mono (by simp only [callMessage]; omega), _, _, _, rfl⟩

/-- A call that has paid more than the gas of its message sends it, and resumes its caller. -/
theorem finishCall_child_lt {kind : CallKind} {call : CallOperands} {callee : Callee}
    -- Take the gas passed on, the state gas of a new account, the growth, the payment and frames.
    {subCall newAccount expandBy cost : Nat} {before evm caller : Evm fork Meter}
    -- Take the message and the resume of the caller.
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The frame `evm` holds at least `cost` less gas than `before`, and runs as it does.
    (paid : Pays cost before evm)
    -- The gas of the message is less than that payment.
    (lt : subCall < cost)
    -- The end of the call sends `message` from `caller`.
    (h : finishCall kind call callee subCall newAccount expandBy evm =
      .ok (.child caller message resume)) :
    -- The caller and the message hold less gas than the frame before the payment.
    GasMeter.gasHeld caller.gas + message.gas < GasMeter.gasHeld before.gas ∧
      -- The resume is that of a call from `caller`, for some output range.
      ∃ newAccount outputStart outputSize,
        resume = resumeCall fork caller newAccount outputStart outputSize := by
  obtain ⟨paidCaller, resumes⟩ := finishCall_child_pays paid lt h
  have := paidCaller.gasHeld
  exact ⟨by omega, resumes⟩

/-- A call that sends a message sends it from a frame that has paid more than its gas. -/
private theorem callStep_child_pays {kind : CallKind} {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : callStep kind evm = .ok (.child caller message resume)) :
    Pays (message.gas + 1) evm caller ∧
      ∃ newAccount outputStart outputSize,
        resume = resumeCall fork caller newAccount outputStart outputSize := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  rcases hacc : accessAddress e1 call.address with ⟨access, e2⟩
  have p2 : Pays 0 e1 e2 := by
    have := accessAddress_pays e1 call.address
    rwa [hacc] at this
  rw [hacc] at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨e, he⟩
  · obtain ⟨⟨callee, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
    rcases keepReads_eq_ok h with h | ⟨e, he⟩
    · obtain ⟨⟨subCall, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨pos, above⟩ := callExtraGas_bounds (fork := fork) (kind := kind)
        (state := e3.state) (call := call) (access := access) (callee := callee)
      obtain ⟨cost, lt, p4⟩ := payCall_pays pos above h4
      have paid := ((((popCallOperands_pays h1).trans p2).trans
        (recordAccountRead_pays _ call.address)).trans (accessDelegation_pays h3)).trans p4
      exact finishCall_child_pays (paid.mono (by omega)) lt h
    · cases he
  · cases he

/-- A call that sends a message resumes its caller.

The caller and the message hold less gas than the frame. -/
theorem callStep_child_lt {kind : CallKind} {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : callStep kind evm = .ok (.child caller message resume)) :
    GasMeter.gasHeld caller.gas + message.gas < GasMeter.gasHeld evm.gas ∧
      ∃ newAccount outputStart outputSize,
        resume = resumeCall fork caller newAccount outputStart outputSize := by
  obtain ⟨paid, resumes⟩ := callStep_child_pays h
  have := paid.gasHeld
  exact ⟨by omega, resumes⟩

/-- A creation that sends a message sends it from a frame that has paid more than its gas. -/
private theorem createStep_child_pays {kind : CreateKind} {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : createStep kind evm = .ok (.child caller message resume)) :
    Pays (message.gas + 1) evm caller ∧
      ∃ newAccount address, resume = resumeCreate fork caller newAccount address := by
  obtain ⟨_, _, _, _, _, _, _, _, paid, _, h1, h2, h3, h4, h5, h⟩ := createStepUsing_steps h
  have charged := ((((popWord_pays h1).trans (popWord_pays h2)).trans (popWord_pays h3)).trans
    (popScheme_pays h4)).trans (chargeGasAndMemory_pays h5)
  have h := (genericCreateUsing_eq_ok h).2.2
  unfold launchCreateUsing at h
  dsimp only at h
  have start : Pays _ evm
      (recordAccountRead { paid with returnData := .empty } paid.message.currentTarget) :=
    charged.congr rfl rfl
  split at h
  · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h
    cases hc
  · obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
    rcases keepReads_eq_ok h with h | ⟨_, hc⟩
    · obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨state, -, h⟩ := Base.bind_ok_iff.mp h
      have access := (accessAddress_pays
        (recordAccountRead { paid with returnData := .empty } paid.message.currentTarget)
        address).trans (recordAccountRead_pays _ address)
      have sent : Pays _ evm { e2 with state } :=
        (((start.trans access).trans (chargeStateGas_pays h1)).trans
          (chargeGas_pays h2)).congr rfl rfl
      split at h
      · cases h
        -- The base price of a creation is at least 12000 at every fork, so it is positive.
        have := createBaseCost_ge fork
        exact ⟨sent.drain.mono (by dsimp only; omega), _, _, rfl⟩
      · obtain ⟨_, -, hc⟩ := Base.bind_ok_iff.mp h
        cases hc
    · cases hc

/-- A creation that sends a message resumes its caller as a creation.

The caller and the message hold less gas than the frame. -/
theorem createStep_child_lt {kind : CreateKind} {evm caller : Evm fork Meter}
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : createStep kind evm = .ok (.child caller message resume)) :
    GasMeter.gasHeld caller.gas + message.gas < GasMeter.gasHeld evm.gas ∧
      ∃ newAccount address, resume = resumeCreate fork caller newAccount address := by
  obtain ⟨paid, resumes⟩ := createStep_child_pays h
  have := paid.gasHeld
  exact ⟨by omega, resumes⟩

/-- A step that sends a message leaves the caller and the message less gas than the frame held. -/
theorem step_child_lt
    -- Take the frame, the caller after the step, its message and its resume.
    {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The step of the frame sends `message` from `caller`.
    (h : step fork evm = .ok (.child caller message resume)) :
    -- The caller and the message hold less gas than the frame.
    GasMeter.gasHeld caller.gas + message.gas < GasMeter.gasHeld evm.gas ∧
      -- Each frame `after` that the resume gives from any frame `child`
      ∀ child after, resume child = .ok after →
        -- holds at most the gas of the caller and of `child` together,
        GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld caller.gas + GasMeter.gasHeld child.gas ∧
          -- and runs exactly when the frame ran.
          after.running = evm.running := by
  -- A step that sends a message runs a call instruction or a creation.
  obtain ⟨paid, resumes⟩ : Pays (message.gas + 1) evm caller ∧
      ∀ child after, resume child = .ok after →
        GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld caller.gas + GasMeter.gasHeld child.gas ∧
          after.running = caller.running := by
    rcases step_eq_ok_iff.mp h with ⟨-, hc⟩ | ⟨_, _, _, -, ⟨_, _, -, -, hc⟩ | ⟨_, -, hrun, h⟩⟩
    · cases hc
    · cases hc
    · rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · obtain ⟨paid, _, _, _, rfl⟩ := callStep_child_pays h
        exact ⟨paid, fun _ _ => resumeCall_gasHeld⟩
      · obtain ⟨paid, _, _, rfl⟩ := createStep_child_pays h
        exact ⟨paid, fun _ _ => resumeCreate_gasHeld⟩
  have := paid.gasHeld
  refine ⟨by omega, fun child after resumed => ?_⟩
  obtain ⟨gas, running⟩ := resumes child after resumed
  exact ⟨gas, running.trans paid.running⟩

end Child

/-! ## Frames under one counter that stay ready -/

/-- Checked code with the flags of its scan, and no error while the frame runs. -/
def LowReady (low : Evm fork Nat) : Prop :=
  MeterReady low ∧ (low.running = true → low.error = none)

/-- A step of checked code keeps a frame ready. -/
theorem LowReady.step {low after : Evm fork Nat} (h : Step fork low after) (ready : LowReady low) :
    LowReady after := by
  obtain ⟨nextReady, -, keeps, -⟩ := step_meterReady h ready.1
  exact ⟨nextReady, fun runs => (keeps runs).trans (ready.2 h.running)⟩

/-- A call of checked code resumes as a lift asks, from any frame that ends its message.

The resume keeps the fields of the frame, moves on by one, and never fails with a revert. -/
theorem MeterReady.resumes {low caller : Evm fork Nat} {message : Message fork}
    {resume : Evm fork Nat → Except EvmError (Evm fork Nat)} (ready : MeterReady low)
    (running : low.running = true) (sent : step fork low = .ok (.child caller message resume))
    (child : Evm fork Nat) :
    (∀ after, resume child = .ok after → MeterFields low after (low.pc + 1)) ∧
      resume child ≠ .error .revert := by
  obtain ⟨kind, steps, -⟩ := ready.child running sent
  have called : callStep kind low = .ok (.child caller message resume) := by
    rw [← steps low rfl rfl rfl]
    exact sent
  obtain ⟨_, _, _, -, -, -, resumes⟩ := (callStep_bridge kind (evm := low)
    (meter := StateGasMeter.start low.gas 0) (Nat.le_refl _)).1 _ called
  have lifted := resumes child (withStateGas child (StateGasMeter.start child.gas 0))
    ⟨_, Nat.le_refl _, rfl⟩ rfl
  exact ⟨fun after ok => (lifted.1 after ok).1, lifted.2⟩

/-- A call of checked code keeps a frame ready, once it resumes from any frame. -/
theorem LowReady.child {low caller child after : Evm fork Nat} {message : Message fork}
    {resume : Evm fork Nat → Except EvmError (Evm fork Nat)} (ready : LowReady low)
    (running : low.running = true) (sent : Evm.step fork low = .ok (.child caller message resume))
    (resumed : resume child = .ok after) : LowReady after := by
  obtain ⟨_, -, nextReady⟩ := ready.1.child running sent
  have fields := (ready.1.resumes running sent child).1 after resumed
  exact ⟨nextReady after fields, fun runs => (fields.2.2.2.2 runs).trans (ready.2 running)⟩

/-- A frame that halts exceptionally stays ready. -/
theorem LowReady.exceptionalHalt (low : Evm fork Nat) (ready : LowReady low) (e : EvmError) :
    LowReady (exceptionalHalt low e) :=
  ⟨⟨ready.1.1, ready.1.2.1, (fun h => by cases h), fun h => by cases h⟩, fun h => by cases h⟩

/-! ## The joint run -/

section Joint

variable {bound : Nat} (runChild : MessageRunner fork StateGasMeter bound)

/-- A step of a frame under one counter, with a step of a frame under the state gas meter.

When both send a message, the runner ends the message under the state gas meter.

The frame under one counter resumes from the frame that ends it, with the gas capped by its message.

The joint run stops when a resume fails.
-/
inductive JointStep :
    Evm fork Nat × Evm fork StateGasMeter → Evm fork Nat × Evm fork StateGasMeter → Prop where
  /-- Both frames step with no message. -/
  | step {low low' : Evm fork Nat} {high high' : Evm fork StateGasMeter} :
      Step fork low low' → Step fork high high' → JointStep (low, high) (low', high')
  /-- Both frames send a message, and resume from the frame that ends the second one. -/
  | child {low low' caller : Evm fork Nat} {high high' caller' : Evm fork StateGasMeter}
      {message message' : Message fork}
      {resume : Evm fork Nat → Except EvmError (Evm fork Nat)}
      {resume' : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
      {child : { child : Evm fork StateGasMeter // GasMeter.gasHeld child.gas ≤ message'.gas }} :
      low.running = true → high.running = true →
      Evm.step fork low = .ok (.child caller message resume) →
      Evm.step fork high = .ok (.child caller' message' resume') →
      ∀ lt : message'.gas < bound, runChild caller' message' lt = .ok child →
      resume (lowerMeter child.1 message) = .ok low' → resume' child.1 = .ok high' →
      JointStep (low, high) (low', high')

variable {runChild}

/-- The joint run gives one pair of frames from each pair. -/
theorem JointStep.deterministic {p q r : Evm fork Nat × Evm fork StateGasMeter}
    (hq : JointStep runChild p q) (hr : JointStep runChild p r) : q = r := by
  cases hq with
  | step hl hh =>
    cases hr with
    | step hl' hh' => rw [hl.deterministic hl', hh.deterministic hh']
    | child _ _ sent => exact (hl.not_child sent).elim
  | child _ _ sent sentH lt ran resumed resumedH =>
    cases hr with
    | step hl' _ => exact (hl'.not_child sent).elim
    | child _ _ sent' sentH' lt' ran' resumed' resumedH' =>
      rw [sent] at sent'
      cases sent'
      rw [sentH] at sentH'
      cases sentH'
      rw [ran] at ran'
      cases ran'
      rw [resumed] at resumed'
      cases resumed'
      rw [resumedH] at resumedH'
      cases resumedH'
      rfl

/-- A joint step under one counter holds at most the gas of the frame it starts from. -/
theorem JointStep.gasHeld_low {p q : Evm fork Nat × Evm fork StateGasMeter}
    (h : JointStep runChild p q) : GasMeter.gasHeld q.1.gas ≤ GasMeter.gasHeld p.1.gas := by
  cases h with
  | step hl _ => exact hl.gasHeld_le
  | child running _ sent _ _ _ resumed _ =>
    exact gasHeld_le_of_measure_lt
      ((step_decreases fork running sent).2 _ _ (gasHeld_lowerMeter_le _ _) resumed)

/-- A joint step under the state gas meter is a step under its runner. -/
theorem JointStep.stepBy {p q : Evm fork Nat × Evm fork StateGasMeter}
    (h : JointStep runChild p q) : StepBy fork bound runChild p.2 q.2 := by
  cases h with
  | step _ hh => exact .step hh
  | child _ running _ sentH lt ran _ resumedH => exact .child running sentH lt ran resumedH

/-- A frame reached in the joint run holds at most the gas of the first, under one counter. -/
theorem jointReaches_gasHeld_low {p q : Evm fork Nat × Evm fork StateGasMeter}
    (h : Relation.ReflTransGen (JointStep runChild) p q) :
    GasMeter.gasHeld q.1.gas ≤ GasMeter.gasHeld p.1.gas := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans hs.gasHeld_low ih

variable (bound) in
/-- A ready pair: the frame under one counter is ready, and the other covers it when it may.

The frame under the state gas meter holds at most `bound`. -/
def JointReady (p : Evm fork Nat × Evm fork StateGasMeter) : Prop :=
  LowReady p.1 ∧ (Carried p.1.error → MeterCovers p.1 p.2) ∧ GasMeter.gasHeld p.2.gas ≤ bound

/-- From a ready pair whose first frame sends a message, the second sends a covering message. -/
theorem JointReady.sends {low caller : Evm fork Nat} {high : Evm fork StateGasMeter}
    -- Take the message of the frame under one counter and the resume of its caller.
    {message : Message fork} {resume : Evm fork Nat → Except EvmError (Evm fork Nat)}
    -- The pair of `low` and `high` is ready.
    (ready : JointReady bound (low, high))
    -- The frame under one counter runs.
    (running : low.running = true)
    -- Its step sends `message` from `caller`.
    (sent : Evm.step fork low = .ok (.child caller message resume)) :
    -- The step of the frame under the state gas meter sends a message from a caller.
    ∃ caller' message' resume', Evm.step fork high = .ok (.child caller' message' resume') ∧
      -- That frame runs.
      high.running = true ∧
      -- Its caller follows the caller under one counter.
      FollowsMeter caller caller' ∧
      -- Its message covers the message under one counter.
      MessageCovers message message' ∧
      -- Take two children that follow each other, apart from their messages.
      ∀ child child', FollowsMeter child { child' with message := child.message } →
        -- Their messages have the same current target.
        child'.message.currentTarget = child.message.currentTarget →
        -- The two callers then resume alike from them, at the next instruction.
        Lifts low (low.pc + 1) (resume child) (resume' child') := by
  have covers : MeterCovers low high := ready.2.1 (.inl (ready.1.2 running))
  have lowReady : MeterReady low := ready.1.1
  obtain ⟨kind, steps, -⟩ := lowReady.child running sent
  obtain ⟨meter, same⟩ := covers.asksMore.eq
  have called : callStep kind low = .ok (.child caller message resume) := by
    rw [← steps low rfl rfl rfl]
    exact sent
  obtain ⟨caller', message', resume', highOk, follows, covering, resumes⟩ :=
    (callStep_asks kind covers.asksMore).1 _ called
  refine ⟨caller', message', resume', ?_, ?_, follows, covering, resumes⟩
  · rw [steps high (by rw [same]; rfl) (by rw [same]; rfl) (by rw [same]; rfl)]
    exact highOk
  · rw [same]
    exact running

/-- A joint step keeps a pair ready. -/
theorem JointStep.ready {p q : Evm fork Nat × Evm fork StateGasMeter}
    (h : JointStep runChild p q) (ready : JointReady bound p) : JointReady bound q := by
  cases h with
  | step hl hh =>
    obtain ⟨-, -, -, lift⟩ := step_meterReady hl ready.1.1
    refine ⟨ready.1.step hl, fun carried => ?_, Nat.le_trans hh.gasHeld_le ready.2.2⟩
    obtain ⟨_, covers, hh', -⟩ := lift carried _ (ready.2.1 (.inl (ready.1.2 hl.running)))
    rw [hh.deterministic hh']
    exact covers
  | @child low low' caller high high' caller' message message' resume resume' child running
      runningH sent sentH lt ran resumed resumedH =>
    obtain ⟨_, _, _, highOk, -, -, -, resumes⟩ := ready.sends running sent
    rw [sentH] at highOk
    cases highOk
    have lifted := resumes (lowerMeter child.1 message) child.1 (followsMeter_lowerMeter _ _)
      rfl
    have gasH := (StepBy.child runningH sentH lt ran resumedH).gasHeld_le
    refine ⟨ready.1.child running sent resumed, fun carried => ?_, Nat.le_trans gasH ready.2.2⟩
    obtain ⟨b, hb, follows⟩ := (lifted.1 _ resumed).2 carried
    rw [resumedH] at hb
    cases hb
    exact ⟨Nat.lt_of_le_of_lt gasH (ready.2.1 (.inl (ready.1.2 running))).1, .inl follows⟩

/-- Each pair of the joint run from a ready pair is ready. -/
theorem JointReady.reaches {p q : Evm fork Nat × Evm fork StateGasMeter}
    (h : Relation.ReflTransGen (JointStep runChild) p q) (ready : JointReady bound p) :
    JointReady bound q := by
  induction h with
  | refl => exact ready
  | tail _ hs ih => exact hs.ready ih

/-- A later pair of the joint run that sends the same message from the same caller is the earlier.

The frame under one counter that resumes holds at most the caller and its message. -/
theorem jointEvent_before {p q : Evm fork Nat × Evm fork StateGasMeter}
    {caller : Evm fork Nat} {message : Message fork}
    {resume resume₂ : Evm fork Nat → Except EvmError (Evm fork Nat)}
    (h : Relation.ReflTransGen (JointStep runChild) p q) (pReady : JointReady bound p)
    (qReady : JointReady bound q) (pRuns : p.1.running = true) (qRuns : q.1.running = true)
    (sp : Evm.step fork p.1 = .ok (.child caller message resume))
    (sq : Evm.step fork q.1 = .ok (.child caller message resume₂)) : p = q := by
  rcases Relation.ReflTransGen.cases_head h with same | ⟨p1, first, rest⟩
  · exact same
  · exfalso
    rcases p with ⟨low, high⟩
    cases first with
    | step hl _ => exact hl.not_child sp
    | @child _ _ _ _ _ _ _ _ _ _ child _ _ sent _ _ _ resumed _ =>
      rw [sp] at sent
      cases sent
      obtain ⟨kind, steps, -⟩ := pReady.1.1.child pRuns sp
      have called : callStep kind low = .ok (.child caller message resume) := by
        rw [← steps low rfl rfl rfl]
        exact sp
      obtain ⟨-, _, _, _, rfl⟩ := callStep_child_lt called
      have resumedGas := (resumeCall_gasHeld resumed).1
      have capped := gasHeld_lowerMeter_le child.1 message
      have along := jointReaches_gasHeld_low rest
      obtain ⟨kind₂, steps₂, -⟩ := qReady.1.1.child qRuns sq
      have called₂ : callStep kind₂ q.1 = .ok (.child caller message resume₂) := by
        rw [← steps₂ q.1 rfl rfl rfl]
        exact sq
      have lt := (callStep_child_lt called₂).1
      simp only at along
      omega

/-- Two pairs of the joint run that send the same message from the same caller are one pair. -/
theorem jointEvent_unique {start p q : Evm fork Nat × Evm fork StateGasMeter}
    -- Take the caller and the message that both pairs send.
    {caller : Evm fork Nat} {message : Message fork}
    -- Take the resumes of the two pairs.
    {resume resume₂ : Evm fork Nat → Except EvmError (Evm fork Nat)}
    -- The first pair of the joint run is ready.
    (startReady : JointReady bound start)
    -- The joint run reaches `p` from that pair.
    (hp : Relation.ReflTransGen (JointStep runChild) start p)
    -- The joint run reaches `q` from that pair.
    (hq : Relation.ReflTransGen (JointStep runChild) start q)
    -- The frame of `p` under one counter runs.
    (pRuns : p.1.running = true)
    -- The frame of `q` under one counter runs.
    (qRuns : q.1.running = true)
    -- The frame of `p` under one counter sends `message` from `caller`.
    (sp : Evm.step fork p.1 = .ok (.child caller message resume))
    -- The frame of `q` under one counter sends the same message from the same caller.
    (sq : Evm.step fork q.1 = .ok (.child caller message resume₂)) :
    -- The two pairs are one.
    p = q := by
  have unique : Relator.RightUnique (JointStep runChild) := fun _ _ _ hb hc => hb.deterministic hc
  rcases Relation.ReflTransGen.total_of_right_unique unique hp hq with pq | qp
  · exact jointEvent_before pq (JointReady.reaches hp startReady)
      (JointReady.reaches hq startReady) pRuns qRuns sp sq
  · exact (jointEvent_before qp (JointReady.reaches hq startReady)
      (JointReady.reaches hp startReady) qRuns pRuns sq sp).symm

/-! ## The runner under one counter -/

open Classical in
variable (runChild) in
/-- The runner under one counter that answers each message of the joint run from `start`.

It ends the message as the runner of the state gas meter ends the message of the same pair.

The frame it gives holds at most the gas of the message under one counter.

It fails on any other message, with an error that aborts the run.

Any error that aborts would do, and no run of the proofs reaches it. -/
noncomputable def tableRunner (start : Evm fork Nat × Evm fork StateGasMeter) (boundLow : Nat) :
    MessageRunner fork Nat boundLow :=
  fun caller message _ =>
    if h : ∃ p, Relation.ReflTransGen (JointStep runChild) start p ∧ p.1.running = true ∧
        ∃ resume, Evm.step fork p.1 = .ok (.child caller message resume) then
      match Evm.step fork (Classical.choose h).2 with
      | .ok (.child caller' message' _) =>
        if lt : message'.gas < bound then
          (fun child => ⟨lowerMeter child.1 message, gasHeld_lowerMeter_le _ _⟩) <$>
            runChild caller' message' lt
        else .error (.forkNotYetSpecified fork)
      | _ => .error (.forkNotYetSpecified fork)
    else .error (.forkNotYetSpecified fork)

/-- On a message of a pair of the joint run, the runner under one counter ends the other message. -/
theorem tableRunner_eq {start : Evm fork Nat × Evm fork StateGasMeter} {boundLow : Nat}
    -- Take the frames and callers of the pair, under one counter and under the state gas meter.
    {low caller : Evm fork Nat} {high caller' : Evm fork StateGasMeter}
    -- Take the two messages and the resume under one counter.
    {message message' : Message fork} {resume : Evm fork Nat → Except EvmError (Evm fork Nat)}
    -- Take the resume under the state gas meter.
    {resume' : Evm fork StateGasMeter → Except EvmError (Evm fork StateGasMeter)}
    -- The first pair of the joint run is ready.
    (startReady : JointReady bound start)
    -- The joint run reaches the pair of `low` and `high` from it.
    (reached : Relation.ReflTransGen (JointStep runChild) start (low, high))
    -- The frame under one counter runs.
    (running : low.running = true)
    -- Its step sends `message` from `caller`.
    (sent : Evm.step fork low = .ok (.child caller message resume))
    -- The step under the state gas meter sends `message'` from `caller'`.
    (sentH : Evm.step fork high = .ok (.child caller' message' resume'))
    -- The gas of `message'` is less than `bound`.
    (lt : message'.gas < bound)
    -- The gas of `message` is less than `boundLow`.
    (ltLow : message.gas < boundLow) :
    -- The runner under one counter gives the frame that ends `message'`, gas capped by `message`.
    tableRunner runChild start boundLow caller message ltLow =
      (fun child => ⟨lowerMeter child.1 message, gasHeld_lowerMeter_le _ _⟩) <$>
        runChild caller' message' lt := by
  have h : ∃ p, Relation.ReflTransGen (JointStep runChild) start p ∧ p.1.running = true ∧
      ∃ resume, Evm.step fork p.1 = .ok (.child caller message resume) :=
    ⟨(low, high), reached, running, resume, sent⟩
  obtain ⟨chosenReached, chosenRuns, _, chosenSent⟩ := Classical.choose_spec h
  have same : Classical.choose h = (low, high) :=
    jointEvent_unique startReady chosenReached reached chosenRuns running chosenSent sent
  unfold tableRunner
  rw [dite_eq_left_of_eq_true (eq_true h), same]
  simp only [sentH, dite_eq_left_of_eq_true (eq_true lt)]

/-- A pair of the joint run that sends a message, as the runner under one counter sees it. -/
theorem tableRunner_ok {start : Evm fork Nat × Evm fork StateGasMeter} {boundLow : Nat}
    -- The caller and the message, whose gas is less than `boundLow`.
    {caller : Evm fork Nat} {message : Message fork} {ltLow : message.gas < boundLow}
    -- A frame that holds at most the gas of the message.
    {child : { child : Evm fork Nat // GasMeter.gasHeld child.gas ≤ message.gas }}
    -- The runner under one counter ends the message with `child`.
    (ran : tableRunner runChild start boundLow caller message ltLow = .ok child) :
    -- There are a pair, its callers, messages and resumes, and the frame that ends the message.
    ∃ low high caller' message' resume resume' lt ended,
      -- The joint run reaches the pair from `start`.
      Relation.ReflTransGen (JointStep runChild) start (low, high) ∧
      -- The frame under one counter runs.
      low.running = true ∧
      -- Its step sends `message` from `caller`.
      Evm.step fork low = .ok (.child caller message resume) ∧
      -- The step under the state gas meter sends `message'` from `caller'`.
      Evm.step fork high = .ok (.child caller' message' resume') ∧
      -- The runner of the state gas meter ends `message'` with `ended`.
      runChild caller' message' lt = .ok ended ∧
      -- The frame `child` is `ended` seen under one counter, with the gas capped by `message`.
      child.1 = lowerMeter ended.1 message := by
  unfold tableRunner at ran
  split at ran
  · rename_i h
    obtain ⟨reached, runs, resume, sent⟩ := Classical.choose_spec h
    split at ran
    · rename_i caller' message' resume' sentH
      split at ran
      · rename_i lt
        obtain ⟨ended, ranH, rfl⟩ := EthLib.Base.map_ok_iff.mp ran
        exact ⟨_, _, caller', message', resume, resume', lt, ended, reached, runs, sent, sentH,
          ranH, rfl⟩
      · cases ran
    · cases ran
  · cases ran

/-- Each frame that the runner under one counter gives meets the assumption under one counter. -/
theorem tableRunner_meetsOk {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the assumption on the frames that end messages under the state gas meter.
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    -- Take the first pair of the joint run and the bound under one counter.
    {start : Evm fork Nat × Evm fork StateGasMeter} {boundLow : Nat}
    -- The first pair is ready.
    (startReady : JointReady bound start)
    -- Each frame that the runner of the state gas meter gives meets its own assumption.
    (meets : MeetsOk calleeH runChild)
    -- A frame that ends a covering message meets the assumption under one counter, gas capped.
    (compat : ∀ caller caller' message message' child, FollowsMeter caller caller' →
      MessageCovers message message' → message'.gas < 2 ^ 256 → calleeH caller' message' child →
      callee caller message (lowerMeter child message)) :
    -- Each frame that the runner under one counter gives meets the assumption under one counter.
    MeetsOk callee (tableRunner runChild start boundLow) := by
  intro caller message ltLow child ran
  obtain ⟨low, high, caller', message', resume, resume', lt, ended, reached, runs, sent, sentH,
    ranH, same⟩ := tableRunner_ok ran
  have ready := JointReady.reaches reached startReady
  obtain ⟨_, _, _, highOk, runsH, follows, covers, -⟩ := ready.sends runs sent
  rw [sentH] at highOk
  cases highOk
  rw [same]
  -- The message holds less gas than its caller, whose gas fits a word.
  have fits : message'.gas < 2 ^ 256 := Nat.lt_trans (step_decreases fork runsH sentH).1
    (ready.2.1 (.inl (ready.1.2 runs))).1
  exact compat _ _ _ _ _ follows covers fits (meets _ _ _ _ ranH)

/-! ## Runs carried to the state gas meter -/

/-- A message under the state gas meter that covers a message of `S` under one counter.

Its caller follows the caller of that message, which `S` names with the message. -/
def CoversMessage (S : Evm fork Nat → Message fork → Prop) (caller' : Evm fork StateGasMeter)
    (message' : Message fork) : Prop :=
  ∃ caller message, FollowsMeter caller caller' ∧ MessageCovers message message' ∧
    S caller message

/-- A reach under the runner of one counter, from a pair of the joint run, carries.

The run under the state gas meter keeps each invariant that its steps keep from covering frames. -/
theorem tableRunner_liftWith {Q : Evm fork Nat → Prop}
    {start : Evm fork Nat × Evm fork StateGasMeter}
    -- Take the bound under one counter, and the messages on which the runner may fail.
    {boundLow : Nat} {S : Evm fork Nat → Message fork → Prop}
    -- The first pair of the joint run is ready.
    (startReady : JointReady bound start)
    -- Each frame of `Q` has no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- Take an invariant of the frames under the state gas meter.
    {J : Evm fork StateGasMeter → Prop}
    -- A step must keep it from a frame that covers a running frame of checked code.
    (keeps : ∀ {low : Evm fork Nat} {a b : Evm fork StateGasMeter}, MeterReady low →
      low.running = true → MeterCovers low a → StepBy fork bound runChild a b → J a → J b)
    -- Take two frames under one counter.
    {low last : Evm fork Nat}
    -- Under the runner of one counter, `low` reaches `last`.
    (r : Reaches (StepBy fork boundLow (tableRunner runChild start boundLow)) low last)
    -- The frame `last` is in `Q`, or sends a message of `S` that the runner fails.
    (endsIn : Q last ∨ FailsOn S boundLow (tableRunner runChild start boundLow) last) :
    -- Take any frame `high` that the joint run from `start` pairs with `low`, with the invariant.
    ∀ {high}, Relation.ReflTransGen (JointStep runChild) start (low, high) → J high →
      -- Under the runner of the state gas meter, `high` reaches a frame `high'`.
      ∃ high', Reaches (StepBy fork bound runChild) high high' ∧
        -- It covers a frame of `Q` and has the invariant.
        (((∃ low', Q low' ∧ MeterCovers low' high') ∧ J high') ∨
          -- Or its runner fails on a message that covers one of `S`.
          FailsOn (CoversMessage S) bound runChild high') := by
  induction r with
  | refl =>
    intro high reached hj
    have ready := JointReady.reaches reached startReady
    rcases endsIn with q | ⟨running, caller, message, resume, sent, hS, ltLow, e, failed⟩
    · exact ⟨high, .refl _, .inl ⟨⟨_, q, ready.2.1 (ends _ q)⟩, hj⟩⟩
    · obtain ⟨caller', message', resume', highOk, runsH, follows, covers, -⟩ :=
        ready.sends running sent
      have lt : message'.gas < bound :=
        Nat.lt_of_lt_of_le (step_decreases fork runsH highOk).1 ready.2.2
      rw [tableRunner_eq startReady reached running sent highOk lt ltLow] at failed
      cases hr : runChild caller' message' lt with
      | ok _ => simp [hr, Functor.map, Except.map] at failed
      | error e' =>
        exact ⟨high, .refl _, .inr ⟨runsH, caller', message', resume', highOk,
          ⟨caller, message, follows, covers, hS⟩, lt, e', hr⟩⟩
  | @step low next _ hs rest ih =>
    intro high reached hj
    have ready := JointReady.reaches reached startReady
    have lowReady : LowReady low := ready.1
    have nextReady : LowReady next := by
      cases hs with
      | step hl => exact lowReady.step hl
      | child running sent _ _ resumed => exact lowReady.child running sent resumed
      | childHalt => exact LowReady.exceptionalHalt _ lowReady _
    -- A frame that steps on runs, so it has no error; otherwise it ends the reach.
    have carried : Carried next.error := by
      cases rest with
      | refl =>
        rcases endsIn with q | aborted
        · exact ends _ q
        · exact .inl (nextReady.2 aborted.1)
      | step further _ => exact .inl (nextReady.2 further.running)
    cases hs with
    | step hl =>
      obtain ⟨-, -, -, lift⟩ := step_meterReady hl lowReady.1
      have covers := ready.2.1 (.inl (lowReady.2 hl.running))
      obtain ⟨high', -, hh, -⟩ := lift carried high covers
      obtain ⟨last', reach, fin⟩ := ih endsIn (reached.tail (.step hl hh))
        (keeps lowReady.1 hl.running covers (.step hh) hj)
      exact ⟨last', .step (.step hh) reach, fin⟩
    | @child _ _ message _ _ running sent ltLow ran resumed =>
      obtain ⟨caller', message', resume', highOk, runsH, -, -, resumes⟩ :=
        ready.sends running sent
      have lt : message'.gas < bound :=
        Nat.lt_of_lt_of_le (step_decreases fork runsH highOk).1 ready.2.2
      rw [tableRunner_eq startReady reached running sent highOk lt ltLow] at ran
      obtain ⟨ended, ranH, rfl⟩ := EthLib.Base.map_ok_iff.mp ran
      have lifted := resumes (lowerMeter ended.1 message) ended.1 (followsMeter_lowerMeter _ _)
        rfl
      obtain ⟨high', resumedH, -⟩ := (lifted.1 _ resumed).2 carried
      obtain ⟨last', reach, fin⟩ :=
        ih endsIn (reached.tail (.child running runsH sent highOk lt ranH resumed resumedH))
          (keeps lowReady.1 running (ready.2.1 (.inl (lowReady.2 running)))
            (.child runsH highOk lt ranH resumedH) hj)
      exact ⟨last', .step (.child runsH highOk lt ranH resumedH) reach, fin⟩
    | @childHalt _ _ _ child e running sent _ _ failed _ =>
      -- The resume never fails with a revert, so the halt carries no error.
      exfalso
      rcases carried with h | h <;> simp only [exceptionalHalt, reduceCtorEq,
        Option.some.injEq] at h
      subst h
      exact (lowReady.1.resumes running sent child.1).2 failed

/-- A reach under the runner of one counter, from a pair of the joint run, carries. -/
theorem tableRunner_lift {Q : Evm fork Nat → Prop} {start : Evm fork Nat × Evm fork StateGasMeter}
    -- Take the bound under one counter, and the messages on which the runner may fail.
    {boundLow : Nat} {S : Evm fork Nat → Message fork → Prop}
    -- The first pair of the joint run is ready.
    (startReady : JointReady bound start)
    -- Each frame of `Q` has no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- Take two frames under one counter.
    {low last : Evm fork Nat}
    -- Under the runner of one counter, `low` reaches `last`.
    (r : Reaches (StepBy fork boundLow (tableRunner runChild start boundLow)) low last)
    -- The frame `last` is in `Q`, or sends a message of `S` that the runner fails.
    (endsIn : Q last ∨ FailsOn S boundLow (tableRunner runChild start boundLow) last) :
    -- Take any frame `high` that the joint run from `start` pairs with `low`.
    ∀ {high}, Relation.ReflTransGen (JointStep runChild) start (low, high) →
      -- Under the runner of the state gas meter, `high` reaches a frame `high'`.
      ∃ high', Reaches (StepBy fork bound runChild) high high' ∧
        -- It covers a frame of `Q`, or its runner fails on a message that covers one of `S`.
        ((∃ low', Q low' ∧ MeterCovers low' high') ∨
          FailsOn (CoversMessage S) bound runChild high') := fun reached =>
  -- It is the case of the invariant that always holds.
  let ⟨high', reach, fin⟩ := tableRunner_liftWith startReady ends (J := fun _ => True)
    (fun _ _ _ _ _ => trivial) r endsIn reached trivial
  ⟨high', reach, fin.imp_left And.left⟩

end Joint

/-! ## Triples carried to the state gas meter -/

/-- A triple over checked code, whose runner fails only on messages of `S`, carries.

Under the state gas meter, the runner may fail on a message that covers one of `S`.

The run under that meter keeps each invariant that its steps keep from covering frames. -/
theorem HoareOn.meterCoversWith {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the assumption on the frames that end messages under the state gas meter.
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    -- Take the messages on which the runner under one counter may fail.
    {S : Evm fork Nat → Message fork → Prop}
    -- Take the pre- and postcondition, and the triple under one counter.
    {P Q : Evm fork Nat → Prop} (h : HoareOn fork callee S P Q)
    -- Each frame of the precondition has checked code.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      -- Its flags of jump destinations are those of the scan of its code.
      low.validJumpDestinations = validJumpDestinations low.code ∧
      -- Its counter is past the end of the code, or at an opcode position.
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧
      -- It has no error.
      low.error = none ∧
      -- It reads no state gas pool.
      PoolUnread low)
    -- The frames of the postcondition have no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- A frame that ends a covering message meets the assumption under one counter, gas capped.
    (compat : ∀ caller caller' message message' child, FollowsMeter caller caller' →
      MessageCovers message message' → message'.gas < 2 ^ 256 → calleeH caller' message' child →
      callee caller message (lowerMeter child message))
    -- Take an invariant of the frames under the state gas meter.
    {J : Evm fork StateGasMeter → Prop}
    -- Under a runner that meets the assumption, a step from a covering frame must keep it.
    (keeps : ∀ {bound : Nat} {runChild : MessageRunner fork StateGasMeter bound},
      MeetsOk calleeH runChild → ∀ {low : Evm fork Nat} {a b : Evm fork StateGasMeter},
      MeterReady low → low.running = true → MeterCovers low a → StepBy fork bound runChild a b →
      J a → J b) :
    -- Frames covering `P` with the invariant reach frames covering `Q` with it.
    --
    -- Or they fail on a message covering one of `S`.
    HoareOn (Meter := StateGasMeter) fork calleeH (CoversMessage S)
      (fun high => Covered P high ∧ J high)
      fun high => (∃ low, Q low ∧ MeterCovers low high) ∧ J high := by
  rintro bound runChild meets high ⟨⟨low, hp, follows, fits⟩, hj⟩ within
  obtain ⟨supported, flags, boundary, normal, pool⟩ := ready low hp
  have startReady : JointReady bound (low, high) :=
    ⟨⟨⟨supported, flags, fun _ => boundary, pool⟩, fun _ => normal⟩, fun _ => ⟨fits, .inl follows⟩,
      within⟩
  obtain ⟨last, reach, endsIn⟩ := h low.gas (tableRunner runChild (low, high) low.gas)
    (tableRunner_meetsOk startReady meets compat) low hp (Nat.le_refl _)
  exact tableRunner_liftWith startReady ends (keeps meets) reach endsIn .refl hj

/-- A triple over checked code, whose runner fails only on messages of `S`, carries.

Under the state gas meter, the runner may fail on a message that covers one of `S`. -/
theorem HoareOn.meterCovers {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the assumption on the frames that end messages under the state gas meter.
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    -- Take the messages on which the runner under one counter may fail.
    {S : Evm fork Nat → Message fork → Prop}
    -- Take the pre- and postcondition, and the triple under one counter.
    {P Q : Evm fork Nat → Prop} (h : HoareOn fork callee S P Q)
    -- Each frame of the precondition has checked code.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      -- Its flags of jump destinations are those of the scan of its code.
      low.validJumpDestinations = validJumpDestinations low.code ∧
      -- Its counter is past the end of the code, or at an opcode position.
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧
      -- It has no error.
      low.error = none ∧
      -- It reads no state gas pool.
      PoolUnread low)
    -- The frames of the postcondition have no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- A frame that ends a covering message meets the assumption under one counter, gas capped.
    (compat : ∀ caller caller' message message' child, FollowsMeter caller caller' →
      MessageCovers message message' → message'.gas < 2 ^ 256 → calleeH caller' message' child →
      callee caller message (lowerMeter child message)) :
    -- Frames covering `P` reach frames covering `Q`, or fail on a message covering one of `S`.
    HoareOn (Meter := StateGasMeter) fork calleeH (CoversMessage S) (Covered P)
      fun high => ∃ low, Q low ∧ MeterCovers low high :=
  -- It is the case of the invariant that always holds.
  (HoareOn.meterCoversWith h ready ends compat (J := fun _ => True)
    fun _ _ _ _ _ _ _ _ _ => trivial).consequence (fun _ hp => ⟨hp, trivial⟩) fun _ hq => hq.1

/-- A specification over checked code, whose runner fails only on messages of `S`, carries.

Under the state gas meter, the runner may fail on a message that covers one of `S`.

The run under that meter keeps each invariant that its steps keep from covering frames. -/
theorem SpecOn.coveredWith {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the assumption on the frames that end messages under the state gas meter.
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    -- Take the messages on which the runner under one counter may fail.
    {S : Evm fork Nat → Message fork → Prop}
    -- Take the pre- and postcondition, and the specification under one counter.
    {P Q : Evm fork Nat → Prop} (h : SpecOn fork callee S P Q)
    -- Each frame of the precondition has checked code.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      -- Its flags of jump destinations are those of the scan of its code.
      low.validJumpDestinations = validJumpDestinations low.code ∧
      -- Its counter is past the end of the code, or at an opcode position.
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧
      -- It has no error.
      low.error = none ∧
      -- It reads no state gas pool.
      PoolUnread low)
    -- The frames of the postcondition have no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- A frame that ends a covering message meets the assumption under one counter, gas capped.
    (compat : ∀ caller caller' message message' child, FollowsMeter caller caller' →
      MessageCovers message message' → message'.gas < 2 ^ 256 → calleeH caller' message' child →
      callee caller message (lowerMeter child message))
    -- Take an invariant of the frames under the state gas meter.
    {J : Evm fork StateGasMeter → Prop}
    -- Under a runner that meets the assumption, a step from a covering frame must keep it.
    (keeps : ∀ {bound : Nat} {runChild : MessageRunner fork StateGasMeter bound},
      MeetsOk calleeH runChild → ∀ {low : Evm fork Nat} {a b : Evm fork StateGasMeter},
      MeterReady low → low.running = true → MeterCovers low a → StepBy fork bound runChild a b →
      J a → J b) :
    -- Frames covering `P` with the invariant stop in frames covering `Q` with it.
    SpecOn (Meter := StateGasMeter) fork calleeH (CoversMessage S)
      (fun high => Covered P high ∧ J high) fun high => Covered Q high ∧ J high :=
  (HoareOn.meterCoversWith h ready (fun low hq => ends low hq.2) compat keeps).consequence
    (fun _ hp => hp) fun _ ⟨⟨low, ⟨stopped, hq⟩, covers⟩, hj⟩ => by
      obtain ⟨m, hm, rfl⟩ := covers.followsMeter_of_stopped stopped
      exact ⟨stopped, ⟨low, hq, ⟨m, hm, rfl⟩, covers.1⟩, hj⟩

/-- A specification over checked code, whose runner fails only on messages of `S`, carries.

Under the state gas meter, the runner may fail on a message that covers one of `S`. -/
theorem SpecOn.covered {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the assumption on the frames that end messages under the state gas meter.
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    -- Take the messages on which the runner under one counter may fail.
    {S : Evm fork Nat → Message fork → Prop}
    -- Take the pre- and postcondition, and the specification under one counter.
    {P Q : Evm fork Nat → Prop} (h : SpecOn fork callee S P Q)
    -- Each frame of the precondition has checked code.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      -- Its flags of jump destinations are those of the scan of its code.
      low.validJumpDestinations = validJumpDestinations low.code ∧
      -- Its counter is past the end of the code, or at an opcode position.
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧
      -- It has no error.
      low.error = none ∧
      -- It reads no state gas pool.
      PoolUnread low)
    -- The frames of the postcondition have no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- A frame that ends a covering message meets the assumption under one counter, gas capped.
    (compat : ∀ caller caller' message message' child, FollowsMeter caller caller' →
      MessageCovers message message' → message'.gas < 2 ^ 256 → calleeH caller' message' child →
      callee caller message (lowerMeter child message)) :
    -- Frames covering `P` stop in frames covering `Q`, or fail on a message covering one of `S`.
    SpecOn (Meter := StateGasMeter) fork calleeH (CoversMessage S) (Covered P) (Covered Q) :=
  -- It is the case of the invariant that always holds.
  (SpecOn.coveredWith h ready ends compat (J := fun _ => True)
    fun _ _ _ _ _ _ _ _ _ => trivial).consequence (fun _ hp => ⟨hp, trivial⟩) fun _ hq => hq.1

/-- A triple under an assumption, over checked code, holds under the state gas meter. -/
theorem HoareUnder.meterCovers {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the assumption on the frames that end messages under the state gas meter.
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    -- Take the pre- and postcondition, and the triple under one counter.
    {P Q : Evm fork Nat → Prop} (h : HoareUnder fork callee P Q)
    -- Each frame of the precondition has checked code.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      -- Its flags of jump destinations are those of the scan of its code.
      low.validJumpDestinations = validJumpDestinations low.code ∧
      -- Its counter is past the end of the code, or at an opcode position.
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧
      -- It has no error.
      low.error = none ∧
      -- It reads no state gas pool.
      PoolUnread low)
    -- The frames of the postcondition have no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- A frame that ends a covering message meets the assumption under one counter, gas capped.
    (compat : ∀ caller caller' message message' child, FollowsMeter caller caller' →
      MessageCovers message message' → message'.gas < 2 ^ 256 → calleeH caller' message' child →
      callee caller message (lowerMeter child message)) :
    -- The triple holds under the state gas meter, from frames covering `P` to frames covering `Q`.
    HoareUnder (Meter := StateGasMeter) fork calleeH (Covered P)
      fun high => ∃ low, Q low ∧ MeterCovers low high :=
  (HoareOn.meterCovers h.toOn ready ends compat).toUnder

/-- A specification under an assumption, over checked code, holds under the state gas meter. -/
theorem SpecUnder.covered {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the assumption on the frames that end messages under the state gas meter.
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    -- Take the pre- and postcondition, and the specification under one counter.
    {P Q : Evm fork Nat → Prop} (h : SpecUnder fork callee P Q)
    -- Each frame of the precondition has checked code.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      -- Its flags of jump destinations are those of the scan of its code.
      low.validJumpDestinations = validJumpDestinations low.code ∧
      -- Its counter is past the end of the code, or at an opcode position.
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧
      -- It has no error.
      low.error = none ∧
      -- It reads no state gas pool.
      PoolUnread low)
    -- The frames of the postcondition have no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- A frame that ends a covering message meets the assumption under one counter, gas capped.
    (compat : ∀ caller caller' message message' child, FollowsMeter caller caller' →
      MessageCovers message message' → message'.gas < 2 ^ 256 → calleeH caller' message' child →
      callee caller message (lowerMeter child message)) :
    -- Under the state gas meter, it holds from frames covering `P` to frames covering `Q`.
    SpecUnder (Meter := StateGasMeter) fork calleeH (Covered P) (Covered Q) :=
  (SpecOn.covered h.toOn ready ends compat).toUnder

/-- A specification under an assumption, over checked code, holds under the state gas meter.

The run under that meter keeps each invariant that its steps keep from covering frames. -/
theorem SpecUnder.coveredWith {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- Take the assumption on the frames that end messages under the state gas meter.
    {calleeH : Evm fork StateGasMeter → Message fork → Evm fork StateGasMeter → Prop}
    -- Take the pre- and postcondition, and the specification under one counter.
    {P Q : Evm fork Nat → Prop} (h : SpecUnder fork callee P Q)
    -- Each frame of the precondition has checked code.
    (ready : ∀ low, P low → SupportedCode low.code = true ∧
      -- Its flags of jump destinations are those of the scan of its code.
      low.validJumpDestinations = validJumpDestinations low.code ∧
      -- Its counter is past the end of the code, or at an opcode position.
      (low.code.size ≤ low.pc ∨ low.pc ∈ opcodePositions low.code) ∧
      -- It has no error.
      low.error = none ∧
      -- It reads no state gas pool.
      PoolUnread low)
    -- The frames of the postcondition have no error, or a revert.
    (ends : ∀ low, Q low → Carried low.error)
    -- A frame that ends a covering message meets the assumption under one counter, gas capped.
    (compat : ∀ caller caller' message message' child, FollowsMeter caller caller' →
      MessageCovers message message' → message'.gas < 2 ^ 256 → calleeH caller' message' child →
      callee caller message (lowerMeter child message))
    -- Take an invariant of the frames under the state gas meter.
    {J : Evm fork StateGasMeter → Prop}
    -- Under a runner that meets the assumption, a step from a covering frame must keep it.
    (keeps : ∀ {bound : Nat} {runChild : MessageRunner fork StateGasMeter bound},
      MeetsOk calleeH runChild → ∀ {low : Evm fork Nat} {a b : Evm fork StateGasMeter},
      MeterReady low → low.running = true → MeterCovers low a → StepBy fork bound runChild a b →
      J a → J b) :
    -- Under the state gas meter, it holds from frames covering `P` to frames covering `Q`.
    SpecUnder (Meter := StateGasMeter) fork calleeH (fun high => Covered P high ∧ J high)
      fun high => Covered Q high ∧ J high :=
  (SpecOn.coveredWith h.toOn ready ends compat keeps).toUnder

end EthLib.Execution.Evm.Logic
