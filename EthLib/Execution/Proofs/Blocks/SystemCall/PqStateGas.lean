module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqRegistrationAdd
public import EthLib.Execution.Proofs.Evm.Logic.StateGasLedger
public import EthLib.Execution.Proofs.Transactions.Unfold
import EthLib.Execution.Proofs.State.Tracker
import EthLib.Execution.Proofs.Evm.Call.StaticLogs
import EthLib.Execution.Proofs.Evm.Call.Instructions

/-!
# Proofs: paid EIP-8483 registrations with the EIP-8037 state gas meter

The [validator][v] and [builder][b] contracts run the verifier with its actual [gas][gas].

The counter proofs cover the instructions before and after that call.

The actual child supplies the result, even when the verifier branches on its gas.

[v]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
[b]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-pq-registration-request-contract
[gas]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations.Metered

open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue (requestLog)

/-- The prepared meter of an ordinary call to an installed contract. -/
structure Entry (m : Message .hegota) where
  /-- The meter retains any charges committed before the message. -/
  meter : StateGasMeter
  ordinary : m.txEnv.frame = none
  -- The gas of the message is available for execution.
  gas : meter.gasLeft = m.gas
  -- No uncommitted state charge has drawn on the gas of this frame.
  spill : meter.spill = 0

variable {r : Registration} {m msg : Message .hegota} {s paid : TransactionState} {ss : Substate}
  {e : Entry m} {caller child last : Evm .hegota StateGasMeter} {verifier : ByteArray}

/-- The prepared meter meets the gas bound of the interpreter. -/
theorem Entry.held (e : Entry m) : GasMeter.gasHeld e.meter ≤ m.gas := by
  change e.meter.gasLeft + e.meter.spill ≤ _
  rw [e.spill, e.gas, Nat.add_zero]

/-- Run the paid message with its prepared meter, including the value transfer and rollback. -/
def run (e : Entry m) (s : TransactionState) (ss : Substate) :=
  (processMessage .hegota m s ss e.meter e.held).map Subtype.val

/-- The first child of the paid frame runs at the verifier address on the canonical ABI input. -/
structure Call (r : Registration) (e : Entry m) (paid : TransactionState) (ss : Substate)
    (verifier : ByteArray) (caller : Evm .hegota StateGasMeter) (msg : Message .hegota) :
    Prop where
  sent : ∃ evm resume, Reaches (Step .hegota)
      (startFrame m paid (paidSubstate m ss) e.meter) evm ∧
    evm.running = true ∧ step .hegota evm = .ok (.child caller msg resume)
  length : msg.calldata.size = 2596
  -- The projection of the caller keeps the actual message with its gas and reservoir.
  details : VerifierCall r.code verifier r.callPc r.inputSize m paid (paidSubstate m ss)
    (asCounter caller caller.gas.gasLeft) msg

/-- The verifier runs with the execution gas and the full reservoir sent by STATICCALL. -/
def ChildRun (caller : Evm .hegota StateGasMeter) (msg : Message .hegota)
    (child : Evm .hegota StateGasMeter) : Prop :=
  (processMessage .hegota msg caller.state caller.substate.child
    (Meter := StateGasMeter)).map Subtype.val = .ok child

/-- The exact response required by both contracts, including the full return data length. -/
def Passed (child : Evm .hegota StateGasMeter) : Prop :=
  child.error = none ∧ child.output.size = 32 ∧ child.output = wordBytes 1

/-- An empty revert restores the snapshot before payment and the state gas baseline. -/
def RolledBack (e : Entry m) (s : TransactionState) (ss : Substate) : Prop :=
  ∃ evm, run e s ss = .ok evm ∧ evm.error = some .revert ∧ evm.output = .empty ∧
    TransactionState.ReadsAs evm.state s ∧
    -- Only the logs at frame entry remain in the failed frame.
    evm.substate.logs = (paidSubstate m ss).logs ∧
    evm.gas.spill = 0 ∧ evm.gas.reservoir = e.meter.baseline

/-- A successful registration writes one record and emits its bytes in one anonymous log. -/
def Appended (r : Registration) (e : Entry m) (s : TransactionState) (ss : Substate) : Prop :=
  let read := storageOf s m.currentTarget
  let bytes := requestLog m.caller (m.calldata.extract 0 r.inputSize)
  ∃ evm, run e s ss = .ok evm ∧ evm.error = none ∧ evm.output = .empty ∧
    let post := storageOf evm.state m.currentTarget
    post = r.write m.caller m.calldata read ∧ post 2 = read 2 ∧
    (post 3).toNat = (read 3).toNat + 1 ∧
    r.record post (read 3) = bytes ∧ bytes.size = 20 + r.inputSize ∧
    evm.substate.logs = (paidSubstate m ss).logs.push {
      address := m.currentTarget, topics := [], data := bytes } ∧
    -- Count net fresh slots, since a queue can reuse slots from earlier blocks.
    evm.gas.stateGasUsed - e.meter.stateGasUsed = GasCosts.STORAGE_SET_STATE_GAS *
      ((evm.state.freshSlots.card : Int) - s.freshSlots.card)

/-- A failed check reverts, and a passing check needs gas for the stores and log. -/
structure Result (r : Registration) (e : Entry m) (s : TransactionState) (ss : Substate)
    (caller child : Evm .hegota StateGasMeter) : Prop where
  -- Rollback keeps the account and storage reads through the verifier call.
  reject : ¬ Passed child → RolledBack e s ss ∧
    ∀ evm, run e s ss = .ok evm → evm.state = child.state.restoreTxState s
  -- This conservative bound covers all state charges even with an empty reservoir.
  accept : Passed child → 700100 ≤ caller.gas.gasLeft + child.gas.gasLeft → Appended r e s ss

/-- The first call and the outcome for every response of the actual interpreter. -/
structure Verification (r : Registration) (e : Entry m) (s paid : TransactionState)
    (ss : Substate) (verifier : ByteArray) (caller : Evm .hegota StateGasMeter)
    (msg : Message .hegota) : Prop extends Call r e paid ss verifier caller msg where
  -- An interpreter abort propagates to the outer message.
  returned : ∀ last, run e s ss = .ok last → ∃ child, ChildRun caller msg child
  result : ∀ child, ChildRun caller msg child → Result r e s ss caller child

/-! ## The two runs of ordinary instructions -/

private theorem supported (kind : r = validator ∨ r = builder) : SupportedCode r.code = true := by
  rcases kind with rfl | rfl
  · exact supportedCode_validator
  · exact supportedCode_builder

private theorem ledgerCode (kind : r = validator ∨ r = builder) : LedgerCode r.code = true := by
  rcases kind with rfl | rfl
  · change LedgerCode VALIDATOR_CODE = true
    simp only [validatorCode_eq_ofNat, LedgerCode, opcodePositions, NatCode.size_ofNat,
      NatCode.opcodePositionsFrom_ofNat, NatCode.byteAtOrZero_ofNat]
    decide +kernel
  · change LedgerCode BUILDER_CODE = true
    simp only [builderCode_eq_ofNat, LedgerCode, opcodePositions, NatCode.size_ofNat,
      NatCode.opcodePositionsFrom_ofNat, NatCode.byteAtOrZero_ofNat]
    decide +kernel

private theorem initial (h : PaidCall r m s paid) (kind : r = validator ∨ r = builder) :
    LowReady (entryFrame m paid ss) :=
  ⟨⟨by change SupportedCode m.code = true; rw [h.code]; exact supported kind,
    rfl, fun _ => zero_boundary _, fun _ _ => by intro h; cases h⟩, fun _ => rfl⟩

private theorem covers (e : Entry m) (h : PaidCall r m s paid) :
    MeterCovers (entryFrame m paid ss) (startFrame m paid (paidSubstate m ss) e.meter) :=
  ⟨Nat.lt_of_le_of_lt e.held h.gasFits, .inl ⟨e.meter, Nat.le_of_eq e.gas.symm, rfl⟩⟩

private theorem message_run
    -- The paid call goes directly to a registration contract.
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    -- The interpreter runs the paid frame to a result or an abort.
    {result : Except EvmError (Evm .hegota StateGasMeter)}
    -- The frame starts with the transfer logs and the prepared meter.
    (ran : runFrame (step .hegota) (step_decreases .hegota) m.gas (processRunner .hegota m.gas)
      (startFrame m paid (paidSubstate m ss) e.meter) e.held = result) :
    -- Rollback uses the snapshot before payment.
    run e s ss = result.map (rollbackOnError s) := by
  refine processMessage_map_val_value ⟨h.transfer, h.nonzero⟩ h.moved ?_ ?_ ran
  · rw [h.address]
    rcases kind with rfl | rfl <;> decide +kernel
  · rw [precompileAddress, h.address, h.route]
    rcases kind with rfl | rfl <;> decide +kernel

private theorem rolledBack
    (ran : run e s ss = .ok (rollbackOnError s last))
    (err : last.error = some .revert) (out : last.output = .empty)
    (logs : last.substate.logs = (paidSubstate m ss).logs) : RolledBack e s ss := by
  have er : (rollbackOnError s last).error = some .revert := by simp [rollbackOnError, err]
  obtain ⟨ended, he, eq⟩ := EthLib.Base.map_ok_iff.mp ran
  refine ⟨_, ran, er, by simp [rollbackOnError, err, out], ?_,
    by simp [rollbackOnError, err, logs], ?_⟩
  · rw [← eq]
    exact processMessage_reads_of_error he (by rw [eq, er]; rfl)
  · rw [← eq]
    exact StateGasMeter.processMessage_of_error he (by rw [eq, er]; decide)

private theorem finish {low : Evm .hegota Nat} {P Q : Evm .hegota Nat → Prop}
    -- Execution gas fits the word that GAS pushes.
    (fits : m.gas < 2 ^ 256)
    -- The paid frame has reached the response test or the start of dispatch.
    (path : Reaches (StepBy .hegota m.gas (processRunner .hegota m.gas))
      (startFrame m paid (paidSubstate m ss) e.meter) last)
    -- Its counter projection is ready and has enough gas to run the suffix.
    (ready : LowReady low) (active : low.running = true) (follows : FollowsMeter low last)
    -- The suffix stops or reverts.
    (start : P low) (spec : Spec .hegota P Q) (ends : ∀ z, Q z → Carried z.error) :
    -- The interpreter finishes with the same fields outside the meter.
    ∃ z meter, Q z ∧ runFrame (step .hegota) (step_decreases .hegota) m.gas
      (processRunner .hegota m.gas) (startFrame m paid (paidSubstate m ss) e.meter) e.held =
        .ok (withStateGas z meter) := by
  obtain ⟨z, steps, stop, post⟩ := spec low start
  have within := Nat.le_trans (path.gasHeld_le StepBy.gasHeld_le) e.held
  obtain ⟨high, cov, reach, -⟩ := steps.meterCovers ready.1.1 ready.1.2.1
    (ready.1.2.2.1 active) ready.1.2.2.2 ready.2 (ends z post)
    ⟨Nat.lt_of_le_of_lt within fits, .inl follows⟩
  obtain ⟨meter, -, rfl⟩ := cov.followsMeter_of_stopped stop
  refine ⟨z, meter, post, ?_⟩
  exact (runFrame_eq_of_reaches StepBy.gasHeld_le StepBy.runFrame_eq path e.held).trans
    (runFrame_of_reaches reach stop within)

/-- A validator request of registration length with the consolidation marker reverts. -/
theorem validator_reverts_of_zero_prefix (e : Entry m) (h : PaidCall validator m s paid)
    (zero : m.calldata.extract 48 80 = wordBytes 0) : RolledBack e s ss := by
  have dispatch := validator_zero_prefix (substate := paidSubstate m ss) (gas := m.gas)
    h.ordinary h.impure (by rw [h.storage, h.openQueue]) h.fee h.length
    ((word_zero_iff_prefix_zero h.length).mpr zero) (Nat.le_trans (by decide) h.gas)
  obtain ⟨z, meter, ⟨err, out, -, logs⟩, ran⟩ := finish (e := e) (paid := paid) (ss := ss)
    h.gasFits (.refl _) (initial h (.inl rfl)) rfl ⟨e.meter, Nat.le_of_eq e.gas.symm, rfl⟩
    (at_startFrame h.code paid (paidSubstate m ss)) dispatch (fun _ hz => .inr hz.1)
  exact rolledBack (last := withStateGas z meter) (message_run (.inl rfl) h ran) err out logs

/-! ## The response of the verifier -/

private theorem Call.effects
    -- The paid frame calls the verifier.
    (c : Call r e paid ss verifier caller msg) (h : PaidCall r m s paid)
    -- The installed code is nonempty.
    (nonempty : r.code.size ≠ 0)
    -- The called address supplies the code that ran.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- The interpreter returned a child frame.
    (hr : ChildRun caller msg child) :
    -- The return length fits a word.
    child.output.size < 2 ^ 256 ∧
    -- The contract exists and reads the same slots.
    (child.state.getAccountOptional m.currentTarget).isSome = true ∧
    storageOf child.state m.currentTarget = storageOf s m.currentTarget ∧
    -- The child adds no logs.
    child.substate.logs = #[] := by
  have reads := c.details.reads
  simp only [asCounter] at reads
  have read : caller.state.getCode (caller.state.getAccount msg.currentTarget).codeHash =
      .ok msg.code := by
    rw [reads, c.details.current, c.details.installed]
    exact (h.lookup _).trans lookup
  have hp : NoPayment msg.txEnv := by rw [c.details.tx]; exact h.noPayment
  have static := verifier_message read c.details.target c.details.static c.details.value
  obtain ⟨ended, ran, rfl⟩ := EthLib.Base.map_ok_iff.mp hr
  have same := processMessage_sameOutside_static (by decide) static (.inr hp) ran
    m.currentTarget (by simp)
  refine ⟨verifier_output_size_of_processMessage ran c.details.address
    (by rw [c.details.tx, h.route]), ?_, ?_, processMessage_logs_static (by decide) static
      (.inr hp) ran⟩
  · rw [same.1, reads, h.current]
    exact isSome_of_getCode nonempty ((h.lookup r.address).trans h.installed)
  · rw [← h.storage]
    funext k
    unfold storageOf
    rw [same.2.1, reads]
    rfl

private theorem append
    -- Both contracts write into the storage they read after the static message.
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    -- The static call kept the queue as it was before payment.
    (storage : storageOf child.state m.currentTarget = storageOf s m.currentTarget)
    -- The verifier added no logs.
    {sub : Substate} (logs : sub.logs = (paidSubstate m ss).logs)
    -- The suffix wrote the record and its log.
    {z : Evm .hegota Nat} {meter : StateGasMeter}
    -- The postcondition names the exact writes and anonymous log.
    (stored : Stored r m (asCounter child 0) sub z)
    -- The paid frame ran all the way to STOP.
    (ran : runFrame (step .hegota) (step_decreases .hegota) m.gas (processRunner .hegota m.gas)
      (startFrame m paid (paidSubstate m ss) e.meter) e.held = .ok (withStateGas z meter)) :
    -- The message commits the writes and accounts for its net state gas.
    Appended r e s ss := by
  obtain ⟨clean, out, writes, hl⟩ := stored
  have result : run e s ss = .ok (withStateGas z meter) := by
    rw [message_run kind h ran]
    change Except.ok (rollbackOnError s (withStateGas z meter)) = _
    simp only [rollbackOnError, withStateGas, clean, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
  have slots := funext writes.1
  simp only [asCounter, storage] at slots
  have record : let read := storageOf s m.currentTarget
      let post := r.write m.caller m.calldata read
      post 2 = read 2 ∧ (post 3).toNat = (read 3).toNat + 1 ∧
      r.record post (read 3) = requestLog m.caller (m.calldata.extract 0 r.inputSize) := by
    rcases kind with rfl | rfl
    · exact validator_after_add _ _ _ h.length h.fits
    · exact builder_after_add _ _ _ h.length h.fits
  dsimp only at record
  refine ⟨_, result, clean, out, slots, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrFun slots 2).trans record.1
  · simpa only [withStateGas, slots] using record.2.1
  · simpa only [withStateGas, slots] using record.2.2
  · simp only [requestLog, ByteArray.size_append, ByteArray.size_extract, size_wordBytes,
      h.length]
    omega
  · rw [logs] at hl
    exact hl
  · have code : LedgerCode m.code = true := by rw [h.code]; exact ledgerCode kind
    have fresh := freshSlots_moveEther h.moved h.nonzero h.live
    have hf : EthLib.Base.Fork.glamsterdam ≤ .hegota := by decide
    obtain ⟨-, ledger⟩ := ledgerKept_runFrame hf (processRunner_childLedger hf m.gas)
      code e.ordinary rfl (fun _ => zero_boundary _) ran clean
    simp only [slotLedger, startFrame, withStateGas, fresh] at ledger
    simp only [withStateGas, Int.mul_sub]
    omega

private theorem result_of_resume
    -- The paid call has run the verifier at its actual gas.
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    -- The first call uses the canonical input.
    (c : Call r e paid ss verifier caller msg)
    -- The verifier account supplied the code.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- The interpreter ran this message.
    (hr : ChildRun caller msg child)
    -- The paid frame has resumed with that response.
    (path : Reaches (StepBy .hegota m.gas (processRunner .hegota m.gas))
      (startFrame m paid (paidSubstate m ss) e.meter) last)
    -- The counter can use the execution gas left in the frame.
    (ready : LowReady (asCounter last last.gas.gasLeft))
    -- The caller can still pay for a revert.
    (retained : 100 ≤ last.gas.gasLeft)
    -- On success it has at least its own gas plus what the child returned.
    (enough : child.error = none → caller.gas.gasLeft + child.gas.gasLeft ≤ last.gas.gasLeft)
    -- Its status flag, memory, state and return data come from the actual child.
    {sub : Substate} (logs : child.substate.logs = #[] → sub.logs = (paidSubstate m ss).logs)
    -- The response instructions start just after STATICCALL.
    (start : At r.code m (r.callPc + 1) [if child.error.isNone then 1 else 0]
      (replyMemory caller.memory child.output) last.gas.gasLeft child.state sub child.output
      (asCounter last last.gas.gasLeft)) :
    -- This response determines the outcome, given gas for the writes on success.
    Result r e s ss caller child := by
  have nonempty : r.code.size ≠ 0 := by
    rcases kind with rfl | rfl
    · change VALIDATOR_CODE.size ≠ 0
      rw [validatorCode_eq_ofNat, NatCode.size_ofNat]
      decide
    · change BUILDER_CODE.size ≠ 0
      rw [builderCode_eq_ofNat, NatCode.size_ofNat]
      decide
  obtain ⟨size, acc, storage, empty⟩ := c.effects h nonempty lookup hr
  have mem : caller.memory.size = 2624 := c.details.size
  have follows : FollowsMeter (asCounter last last.gas.gasLeft) last :=
    ⟨last.gas, Nat.le_refl _, rfl⟩
  -- Project the returned fields, without running the verifier under another meter.
  let reply := asCounter child 0
  have response (Q : Evm .hegota Nat → Prop)
      (yes : Passed child → ∀ g, last.gas.gasLeft ≤ g + 100 →
        Spec .hegota (At r.code m (r.callPc + 17) [] (replyMemory caller.memory child.output)
          g child.state sub child.output) Q)
      (no : ¬ Passed child → ∀ z, Rejected child.state sub z → Q z) :
      Spec .hegota (At r.code m (r.callPc + 1) [if child.error.isNone then 1 else 0]
        (replyMemory caller.memory child.output) last.gas.gasLeft child.state sub child.output)
        Q := by
    rcases kind with rfl | rfl
    · exact validator_response (child := reply) mem size retained yes (fun b z hz _ => no b z hz)
    · exact builder_response (child := reply) mem size retained yes (fun b z hz _ => no b z hz)
  have active := start.2.2.2.2.2.2.2.1
  constructor
  · intro bad
    have spec := response (Rejected child.state sub) (fun ok => (bad ok).elim)
      (fun _ _ hz => hz)
    obtain ⟨z, meter, ⟨err, out, st, hl⟩, ran⟩ := finish h.gasFits path ready active follows
      start spec (fun _ hz => .inr hz.1)
    have ended : run e s ss = .ok (rollbackOnError s (withStateGas z meter)) :=
      message_run kind h ran
    refine ⟨rolledBack ended err out (hl.trans (logs empty)), ?_⟩
    intro evm result
    rw [Except.ok.inj (result.symm.trans ended)]
    simp only [rollbackOnError, withStateGas, err, Option.isSome_some, ↓reduceIte, st]
  · intro ok gas
    have budget := enough ok.1
    have room := size_replyMemory mem child.output
    have spec := response (Stored r m reply sub) (by
      intro _ g hg
      rcases kind with rfl | rfl
      · exact spec_append_validator h.writable h.impure acc h.length (by omega) (by omega)
      · exact spec_append_builder h.writable h.impure acc h.length (by omega) (by omega))
      (fun bad => (bad ok).elim)
    obtain ⟨z, meter, stored, ran⟩ := finish h.gasFits path ready active follows start spec
      (fun _ hz => .inl hz.1)
    exact append kind h storage (logs empty) stored ran

/-! ## The first child of the paid message -/

private theorem call_of_cover {a : Evm .hegota Nat} {v : Message .hegota}
    -- The counter reaches the canonical call.
    (c : CallsVerifier r m paid ss verifier a v)
    -- The actual step sends a covering message from a covering caller.
    (follows : FollowsMeter a caller) (cover : MessageCovers v msg)
    -- The paid frame reaches that step before any other child.
    (sent : ∃ evm resume, Reaches (Step .hegota)
        (startFrame m paid (paidSubstate m ss) e.meter) evm ∧
      evm.running = true ∧ step .hegota evm = .ok (.child caller msg resume)) :
    -- The gas can grow without changing the verifier or the calldata.
    Call r e paid ss verifier caller msg := by
  obtain ⟨meter, le, rfl⟩ := follows
  have gas := cover.1
  refine ⟨sent, by rw [cover.2]; exact c.length, ?_⟩
  obtain ⟨op, frame, size, reads, logs, retained, paidGas, sender, target, current, address,
    code, input, value, depth, static, block, tx⟩ := c.call
  obtain ⟨hc, hj, hm, pc, stack, -, -, active, err, out, -, -, ret⟩ := frame
  rw [cover.2]
  exact ⟨op, ⟨hc, hj, hm, pc, stack, rfl, rfl, active, err, out, rfl, rfl, ret⟩, size,
    reads, logs, Nat.le_trans retained le,
    Nat.le_trans paidGas (Nat.add_le_add (Nat.add_le_add le gas) (Nat.le_refl _)),
    sender, target, current, address, code, input, value, depth, static, block, tx⟩

private theorem Call.returned (c : Call r e paid ss verifier caller msg)
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    (ran : run e s ss = .ok last) : ∃ child, ChildRun caller msg child := by
  obtain ⟨evm, resume, reach, running, sent⟩ := c.sent
  have within := Nat.le_trans (reach.gasHeld_le Step.gasHeld_le) e.held
  have lt := Nat.lt_of_lt_of_le (step_decreases .hegota running sent).1 within
  cases hr : processRunner .hegota (Meter := StateGasMeter) m.gas caller msg lt with
  | ok ended =>
    simp only [processRunner, c.details.target] at hr
    exact ⟨ended.val, EthLib.Base.map_ok_iff.mpr ⟨ended, hr, rfl⟩⟩
  | error err =>
    -- If the interpreter aborts, the parent cannot have returned a frame.
    have fail := (runFrame_eq_of_reaches (runChild := processRunner .hegota m.gas)
      Step.gasHeld_le Step.runFrame_eq reach e.held).trans
        (runFrame_of_runChild_eq_error running sent lt hr)
    have outer : run e s ss = .error err := message_run kind h fail
    rw [outer] at ran
    contradiction

/-- Both contracts reach the verifier and check its actual response under the state gas meter. -/
theorem checks_proof (e : Entry m)
    -- A paid registration to one of the two installed contracts.
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    -- The validator input has no consolidation marker.
    (nonzero : r = validator → m.calldata.extract 48 80 ≠ wordBytes 0)
    -- The verifier may hold any code, including empty code.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- No delegation changes the target.
    (direct : delegatedAddress .hegota verifier = none) :
    -- The first child is the canonical check and its response determines the outcome.
    ∃ caller msg, Verification r e s paid ss verifier caller msg := by
  -- Use only the prefix of the counter proof, up to the first call.
  have check : ChecksProof r m s paid ss verifier := by
    rcases kind with rfl | rfl
    · exact validator_checks_proof h (nonzero rfl) lookup direct
    · exact builder_checks_proof h lookup direct
  obtain ⟨a, v, call, -⟩ := check
  obtain ⟨low, steps, active, sent⟩ := call.sent
  have start := initial (ss := ss) h kind
  have ready := steps.invariant (R := LowReady) (fun h => LowReady.step h) start
  obtain ⟨high, cov, reach, -⟩ := steps.meterCovers start.1.1 start.1.2.1
    (start.1.2.2.1 rfl) start.1.2.2.2 start.2 (.inl (ready.2 active)) (covers e h)
  have within := Nat.le_trans (reach.gasHeld_le Step.gasHeld_le) e.held
  have joint : JointReady m.gas (low, high) := ⟨ready, fun _ => cov, within⟩
  obtain ⟨caller, msg, resume, sentH, activeH, follows, cover, resumes⟩ :=
    joint.sends active sent
  have c : Call r e paid ss verifier caller msg :=
    call_of_cover call follows cover ⟨high, resume, reach, activeH, sentH⟩
  refine ⟨caller, msg, c, fun _ => c.returned kind h, ?_⟩
  intro child hr
  -- Project the fields of the actual child to resume the counter proof.
  obtain ⟨ended, ran, rfl⟩ := EthLib.Base.map_ok_iff.mp hr
  have lt := Nat.lt_of_lt_of_le (step_decreases .hegota activeH sentH).1 within
  have childRun : processRunner .hegota m.gas caller msg lt = .ok ended := by
    simp only [processRunner, c.details.target]
    exact ran
  let reply := asCounter ended.val 0
  have lift := resumes reply ended.val ⟨ended.val.gas, Nat.zero_le _, rfl⟩ rfl
  obtain ⟨hc, hj, hm, pc, stack, -, -, running, err, out, -⟩ := call.call.frame
  obtain ⟨after, res, code, flags, message, next, pushed, memory, gas, active', clean,
    output, state, sub, ret⟩ := resumeCall_eq (child := reply) (caller := a) (o := 0)
      (osz := 32) (by rw [stack]; decide)
  have noError := clean.trans err
  obtain ⟨afterH, resH, meter, le, eq⟩ := (lift.1 after res).2 (.inl noError)
  have one := StepBy.child activeH sentH lt childRun resH
  have path := (reach.mono (fun step => StepBy.step (runChild := processRunner .hegota m.gas)
    step)).trans (.single one)
  have nextReady := ready.child active sent res
  -- The two resumed frames agree outside the meter.
  --
  -- Use all remaining execution gas for the suffix.
  have enough : ended.val.error = none →
      caller.gas.gasLeft + ended.val.gas.gasLeft ≤ afterH.gas.gasLeft := by
    intro ok
    obtain ⟨k, same, -⟩ := ready.1.child active sent
    obtain ⟨_, fields⟩ := cov.asksMore.eq
    have called := sentH
    rw [same high (by rw [fields]; rfl) (by rw [fields]; rfl) (by rw [fields]; rfl)] at called
    obtain ⟨_, _, _, rfl⟩ := (callStep_child_lt called).2
    rw [resumeCall_gas_of_success ok resH]
    exact gasLeft_absorb _ _ true
  have keep : a.substate.logs = (paidSubstate m ss).logs := call.call.logs
  have mem : caller.memory = a.memory := by obtain ⟨_, _, rfl⟩ := follows; rfl
  subst afterH
  refine result_of_resume (sub := (incorporateChild .hegota a reply).substate)
    kind h c lookup hr path ?_ ?_ enough ?_ ?_
  · obtain ⟨⟨support, jumps, boundary, pool⟩, normal⟩ := nextReady
    exact ⟨⟨support, jumps, boundary, pool⟩, normal⟩
  · exact Nat.le_trans call.call.retained
      (Nat.le_trans (by rw [gas]; exact Nat.le_add_right _ _) le)
  · intro empty
    rw [incorporateChild_eq]
    split <;> simp [reply, asCounter, empty, keep]
  · rw [mem]
    exact ⟨code.trans hc, flags.trans hj, message.trans hm, next.trans (by rw [pc]),
      pushed.trans (by rw [stack]; rfl), memory, rfl, active'.trans running, noError,
      output.trans out, state.trans (by rw [incorporateChild_eq]; rfl), sub, ret⟩

/-! ## Acceptance and rollback -/

/-- Only a successful call returning exactly one word equal to one can pass the test. -/
theorem Result.passed_of_success (h : Result r e s ss caller child)
    (ran : run e s ss = .ok last) (ok : last.error = none) : Passed child := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_, ran', err, -⟩ := (h.reject bad).1
  rw [Except.ok.inj (ran.symm.trans ran'), err] at ok
  contradiction

/-- With gas for the writes the contract appends exactly when its verifier check passes. -/
theorem Result.appended_iff (h : Result r e s ss caller child)
    (gas : 700100 ≤ caller.gas.gasLeft + child.gas.gasLeft) :
    Appended r e s ss ↔ Passed child := by
  refine ⟨?_, fun ok => h.accept ok gas⟩
  rintro ⟨_, ran, ok, -⟩
  exact h.passed_of_success ran ok

/-- Even a reply starting with one fails if the call failed or returned more than one word. -/
theorem Result.rolledBack_of_failure (h : Result r e s ss caller child)
    (bad : child.error ≠ none ∨ child.output.size ≠ 32 ∨ child.output ≠ wordBytes 1) :
    RolledBack e s ss := by
  refine (h.reject ?_).1
  rintro ⟨ok, size, word⟩
  rcases bad with failed | length | wrong
  · exact failed ok
  · exact length size
  · exact wrong word

/-- Every successful paid registration ran the canonical check and received the word one. -/
theorem verifier_of_success
    -- A paid call runs one of the two registration contracts.
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    -- The address supplies the verifier code.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- The verifier address does not delegate.
    (direct : delegatedAddress .hegota verifier = none)
    -- The paid message ended with no error.
    (ran : run e s ss = .ok last) (ok : last.error = none) :
    -- A validator registration has no consolidation marker.
    (r = validator → m.calldata.extract 48 80 ≠ wordBytes 0) ∧
    -- The actual first child ran on the prescribed input and passed all three checks.
    ∃ caller msg child, Call r e paid ss verifier caller msg ∧
      ChildRun caller msg child ∧ Passed child := by
  have nz : r = validator → m.calldata.extract 48 80 ≠ wordBytes 0 := by
    rintro rfl zero
    obtain ⟨_, ran', err, -⟩ := validator_reverts_of_zero_prefix (ss := ss) e h zero
    rw [Except.ok.inj (ran.symm.trans ran'), err] at ok
    contradiction
  obtain ⟨a, v, check⟩ := checks_proof (ss := ss) e kind h nz lookup direct
  obtain ⟨z, hr⟩ := check.returned last ran
  exact ⟨nz, a, v, z, check.toCall, hr, (check.result z hr).passed_of_success ran ok⟩

/-- A successful call to an empty verifier returns no bytes and reverts the registration. -/
theorem rolledBack_of_empty_verifier (e : Entry m)
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok .empty) :
    RolledBack e s ss := by
  by_cases nz : r = validator → m.calldata.extract 48 80 ≠ wordBytes 0
  · obtain ⟨a, v, check⟩ := checks_proof (ss := ss) e kind h nz lookup (by decide +kernel)
    have plain : v.codeAddress.filter (isProtocolVerifier .hegota) = none := by
      rw [check.details.address]
      decide +kernel
    have pre : precompileAddress .hegota v = none := by
      rw [precompileAddress, check.details.address, check.details.tx, h.route]
      decide +kernel
    -- The verifier frame stops before executing any instruction.
    have ran := runFrame_startFrame_of_code_empty (state := a.state)
      (substate := a.substate.child) (meter := StateGasMeter.start v.gas v.reservoir)
      (runChild := processRunner .hegota v.gas) (within := Nat.le_refl _) check.details.installed
    have childRun := processMessage_map_val (by simp [check.details.value]) plain pre ran
    apply (check.result _ childRun).rolledBack_of_failure
    exact .inr (.inl (by change 0 ≠ 32; decide))
  · have eq : r = validator := Classical.byContradiction fun ne => nz fun he => (ne he).elim
    subst r
    exact validator_reverts_of_zero_prefix e h (Classical.byContradiction fun ne => nz fun _ => ne)

open EthLib.Execution.Transactions
open EthLib.Base (Address)

/-- The transaction call reports the queue after rollback and only the logs of a success. -/
theorem processMessageCall_of_run
    -- Take the transaction message, its state and its authorization inputs.
    {chainId : Nat} {tx : Message .hegota} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {writes : Std.ExtTreeSet Address} {refund : Nat} {dest : Address}
    -- The transaction calls a recipient.
    (target : tx.target = some dest)
    -- The first frame supplies the message, state, logs and prepared meter of the paid call.
    (prepared : prepareFirstFrame (Meter := StateGasMeter) chainId tx state substate auths writes =
      .ok { message := m, state := s, substate := ss, refund, meter := e.meter, held := e.held })
    -- The message returned a frame.
    (ran : run e s ss = .ok last) :
    -- The transaction call returns the same error and output.
    ∃ out, processMessageCall (Meter := StateGasMeter) chainId tx state substate auths writes =
        .ok out ∧ out.error = last.error ∧ out.output = last.output ∧
      -- Writing pending code keeps the registration storage.
      storageOf out.state m.currentTarget = storageOf last.state m.currentTarget ∧
      -- A failed call passes no logs to the transaction.
      out.logs = (if last.error.isSome then #[] else last.substate.logs) ∧
      -- The transaction sees both remaining gas amounts and the net state gas.
      out.gasLeft = last.gas.gasLeft ∧ out.reservoir = last.gas.reservoir ∧
      out.stateGasUsed = last.gas.stateGasUsed := by
  obtain ⟨ended, hr, rfl⟩ := EthLib.Base.map_ok_iff.mp ran
  rw [processMessageCall_unfold, prepared, target]
  dsimp only
  rw [hr]
  refine ⟨_, rfl, ?_⟩
  cases err : ended.val.error with
  | some error => simp [CallOutput.ofFrame, err, GasMeter.gasLeft, GasMeter.reservoir,
      GasMeter.stateGasUsed]
  | none =>
    simp only [CallOutput.ofFrame, err, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, trivial, ?_, trivial, rfl, rfl, rfl⟩
    obtain ⟨block, slots, -, -, clears, -⟩ :=
      TransactionState.writePendingCode_fields .hegota ended.val.state
    funext k
    unfold storageOf TransactionState.getStorage
    rw [block, slots, clears]

end EthLib.Execution.Blocks.PqRegistrations.Metered
