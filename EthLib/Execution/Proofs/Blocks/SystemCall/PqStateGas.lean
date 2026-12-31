module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqRegistrationAdd
public import EthLib.Execution.Proofs.Evm.Logic.StateGasLedger
public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.NonceOrCodeWrites
import EthLib.Execution.Proofs.State.Tracker
import EthLib.Execution.Proofs.Evm.Call.StaticLogs
import EthLib.Execution.Proofs.Evm.Call.Instructions
import EthLib.Execution.Proofs.Transactions.FirstFrame
import EthLib.Execution.Proofs.Transactions.StateGasUsed

/-!
# Proofs: paid EIP-8483 registrations with the EIP-8037 state gas meter

The proofs follow a paid [validator][v] or [builder][b] registration under the [state gas][gas].

The single-counter proofs cover the instructions before and after the verifier call.

The verifier result comes from the run with the gas and reservoir that the interpreter sent.

The verifier can branch on its gas, so no other grant stands in for it.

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

/-- The prepared meter of a message with no frame context, holding its gas as execution gas. -/
structure Entry (m : Message .hegota) where
  -- The meter, which can retain charges committed before the message.
  meter : StateGasMeter
  -- No EIP-8141 frame context: an ordinary transaction.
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
  -- The ordinary steps reach a running frame whose next step sends this message.
  sent : ∃ evm resume, Reaches (Step .hegota)
      (startFrame m paid (paidSubstate m ss) e.meter) evm ∧
    evm.running = true ∧ step .hegota evm = .ok (.child caller msg resume)
  -- The verifier input is 2,596 bytes.
  length : msg.calldata.size = 2596
  -- The projection of the caller keeps the actual message with its gas and reservoir.
  details : VerifierCall r.code verifier r.callPc r.inputSize m paid (paidSubstate m ss)
    (asCounter caller caller.gas.gasLeft) msg

/-- An empty revert restores the snapshot before payment and the state gas baseline. -/
def RolledBack (e : Entry m) (s : TransactionState) (ss : Substate) : Prop :=
  ∃ evm, run e s ss = .ok evm ∧ Reverted m s ss evm ∧
    evm.gas.spill = 0 ∧ evm.gas.reservoir = e.meter.baseline

/-- A successful registration writes one record and emits its bytes in one anonymous log.

Each fresh slot costs the [state gas][sg] of a new slot, 64 [state bytes][cpsb] at 1,530 gas each.

[sg]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8037.md#parameter-changes
[cpsb]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8037.md#new-parameters
-/
def Appended (r : Registration) (e : Entry m) (s : TransactionState) (ss : Substate) : Prop :=
  ∃ evm, run e s ss = .ok evm ∧ AppendedFrame r m s ss evm ∧
    -- Count net fresh slots, since a queue can reuse slots from earlier blocks.
    evm.gas.stateGasUsed - e.meter.stateGasUsed = GasCosts.STORAGE_SET_STATE_GAS *
      ((evm.state.freshSlots.card : Int) - s.freshSlots.card)

/-- A failed check reverts; a passing check with gas for the writes appends, as does any success. -/
structure Result (r : Registration) (e : Entry m) (s : TransactionState) (ss : Substate)
    (caller child : Evm .hegota StateGasMeter) : Prop where
  -- Rollback keeps the account and storage reads through the verifier call.
  reject : ¬ Accepted child → RolledBack e s ss ∧
    ∀ evm, run e s ss = .ok evm → evm.state = child.state.restoreTxState s
  -- This conservative bound covers all state charges even with an empty reservoir.
  accept : Accepted child → 700100 ≤ caller.gas.gasLeft + child.gas.gasLeft → Appended r e s ss
  -- A run that ends with no error appended, whatever gas it had left after the check.
  success : ∀ last, run e s ss = .ok last → last.error = none → Appended r e s ss

/-- The first call and the outcome for every response of the actual interpreter. -/
structure Verification (r : Registration) (e : Entry m) (s paid : TransactionState)
    (ss : Substate) (verifier : ByteArray) (caller : Evm .hegota StateGasMeter)
    (msg : Message .hegota) : Prop extends Call r e paid ss verifier caller msg where
  -- If the paid message returns a frame, its first child returned one, since an abort propagates.
  returned : ∀ last, run e s ss = .ok last → ∃ child, VerifierRun caller msg child
  -- The verifier runs with the execution gas and reservoir that the interpreter sent.
  result : ∀ child, VerifierRun caller msg child → Result r e s ss caller child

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

private theorem noFrameOps (kind : r = validator ∨ r = builder) :
    NoFrameOps .hegota r.code = true := by
  rcases kind with rfl | rfl
  · change NoFrameOps .hegota VALIDATOR_CODE = true
    simp only [validatorCode_eq_ofNat, NoFrameOps, opcodePositions, NatCode.size_ofNat,
      NatCode.opcodePositionsFrom_ofNat, NatCode.byteAtOrZero_ofNat]
    decide +kernel
  · change NoFrameOps .hegota BUILDER_CODE = true
    simp only [builderCode_eq_ofNat, NoFrameOps, opcodePositions, NatCode.size_ofNat,
      NatCode.opcodePositionsFrom_ofNat, NatCode.byteAtOrZero_ofNat]
    decide +kernel

private theorem initial (h : PaidCall r m s paid) (kind : r = validator ∨ r = builder) :
    LowReady (entryFrame m paid ss) :=
  ⟨⟨by change SupportedCode m.code = true; rw [h.code]; exact supported kind,
    rfl, fun _ => zero_boundary _, fun _ _ => by intro h; cases h⟩, fun _ => rfl⟩

private theorem covers (e : Entry m) (h : PaidCall r m s paid) :
    MeterCovers (entryFrame m paid ss) (startFrame m paid (paidSubstate m ss) e.meter) :=
  ⟨Nat.lt_of_le_of_lt e.held h.gasFits, .inl ⟨e.meter, Nat.le_of_eq e.gas.symm, rfl⟩⟩

private theorem rolledBack (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    (ran : runFrame (step .hegota) (step_decreases .hegota) m.gas (processRunner .hegota m.gas)
      (startFrame m paid (paidSubstate m ss) e.meter) e.held = .ok last)
    (err : last.error = some .revert) (out : last.output = .empty)
    (logs : last.substate.logs = (paidSubstate m ss).logs) : RolledBack e s ss := by
  have result := h.result h.nonzero (h.plain kind) (h.pre kind) ran
  have er : (rollbackOnError s last).error = some .revert := by simp [rollbackOnError, err]
  obtain ⟨ended, he, eq⟩ := EthLib.Base.map_ok_iff.mp result
  refine ⟨_, result, reverted_of_revert result err out logs, ?_⟩
  rw [← eq]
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
    h.ordinary h.impure (by rw [h.storage h.nonzero, h.openQueue]) h.fee h.length
    ((word_zero_iff_prefix_zero (by rw [h.length]; decide)).mpr zero)
    (Nat.le_trans (by decide) h.gas)
  obtain ⟨z, meter, ⟨err, out, -, logs⟩, ran⟩ := finish (e := e) (paid := paid) (ss := ss)
    h.gasFits (.refl _) (initial h (.inl rfl)) rfl ⟨e.meter, Nat.le_of_eq e.gas.symm, rfl⟩
    (at_startFrame h.code paid (paidSubstate m ss)) dispatch (fun _ hz => .inr hz.1)
  exact rolledBack (.inl rfl) h ran err out logs

/-! ## The response of the verifier -/

private theorem append
    -- The paid call goes to one of the two registration contracts.
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    -- The static call kept the queue as it was before payment.
    (storage : storageOf child.state m.currentTarget = storageOf s m.currentTarget)
    -- The verifier added no logs.
    {sub : Substate} (logs : sub.logs = (paidSubstate m ss).logs)
    -- The suffix wrote the record and its log.
    {z : Evm .hegota Nat} {meter : StateGasMeter}
    (stored : Stored r m (asCounter child 0) sub z)
    -- The paid frame ran all the way to STOP.
    (ran : runFrame (step .hegota) (step_decreases .hegota) m.gas (processRunner .hegota m.gas)
      (startFrame m paid (paidSubstate m ss) e.meter) e.held = .ok (withStateGas z meter)) :
    -- The message commits the writes and accounts for its net state gas.
    Appended r e s ss := by
  have result : run e s ss = .ok (withStateGas z meter) := by
    rw [run, h.result h.nonzero (h.plain kind) (h.pre kind) ran]
    simp only [rollbackOnError, withStateGas, stored.1, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
  refine ⟨_, result, appendedFrame_of_stored kind h storage logs stored, ?_⟩
  have code : LedgerCode m.code = true := by rw [h.code]; exact ledgerCode kind
  have fresh := freshSlots_moveEther h.moved h.nonzero h.live
  have hf : EthLib.Base.Fork.glamsterdam ≤ .hegota := by decide
  obtain ⟨-, ledger⟩ := ledgerKept_runFrame hf (processRunner_childLedger hf m.gas)
    code e.ordinary rfl (fun _ => zero_boundary _) ran stored.1
  simp only [slotLedger, startFrame, withStateGas, fresh] at ledger
  simp only [withStateGas, Int.mul_sub]
  omega

/-- A successful message commits the exact frame that the interpreter returned. -/
private theorem frame_of_success (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    (ran : run e s ss = .ok last) (ok : last.error = none) :
    runFrame (step .hegota) (step_decreases .hegota) m.gas (processRunner .hegota m.gas)
      (startFrame m paid (paidSubstate m ss) e.meter) e.held = .ok last := by
  rw [run, processMessage_map_val_value ⟨h.transfer, h.nonzero⟩ h.moved (h.plain kind)
    (h.pre kind) rfl] at ran
  obtain ⟨z, hz, rfl⟩ := EthLib.Base.map_ok_iff.mp ran
  rcases rollbackOnError_cases s z with ⟨bad, eq⟩ | ⟨_, eq⟩
  · rw [eq] at ok
    exact absurd (show z.error = none from ok) (by simp [Option.isSome_iff_ne_none.mp bad])
  · rw [eq]
    exact hz

/-- A rejected check reverts, so a run with no error passed it. -/
private theorem accepted_of_rollback (reject : ¬ Accepted child → RolledBack e s ss)
    (ran : run e s ss = .ok last) (ok : last.error = none) : Accepted child := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_, ran', ⟨err, -⟩, -⟩ := reject bad
  rw [Except.ok.inj (ran.symm.trans ran'), err] at ok
  contradiction

private theorem result_of_resume
    -- The paid call goes to one of the two registration contracts.
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    -- The first call uses the canonical input.
    (c : Call r e paid ss verifier caller msg)
    -- The verifier account supplied the code.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- The interpreter ran this message.
    (hr : VerifierRun caller msg child)
    -- The paid frame has resumed with that response.
    (path : Reaches (StepBy .hegota m.gas (processRunner .hegota m.gas))
      (startFrame m paid (paidSubstate m ss) e.meter) last)
    -- The counter can use the execution gas left in the frame.
    (ready : LowReady (asCounter last last.gas.gasLeft))
    -- The caller can still pay for a revert.
    (retained : 100 ≤ last.gas.gasLeft)
    -- On success it has at least its own gas plus what the child returned.
    (enough : child.error = none → caller.gas.gasLeft + child.gas.gasLeft ≤ last.gas.gasLeft)
    -- A verifier that adds no logs leaves the logs of the paid frame.
    {sub : Substate} (logs : child.substate.logs = #[] → sub.logs = (paidSubstate m ss).logs)
    -- The response instructions start just after STATICCALL.
    (start : At r.code m (r.callPc + 1) [if child.error.isNone then 1 else 0]
      (replyMemory caller.memory child.output) last.gas.gasLeft child.state sub child.output
      (asCounter last last.gas.gasLeft)) :
    -- This response determines the outcome.
    Result r e s ss caller child := by
  obtain ⟨acc, storage, empty⟩ := h.verifier_reads (caller := caller) c.details rfl lookup
    (Registration.code_size_ne_zero kind) hr
  have size := verifier_output_size hr c.details.address (by rw [c.details.tx, h.route])
  have mem : caller.memory.size = 2624 := c.details.size
  have follows : FollowsMeter (asCounter last last.gas.gasLeft) last :=
    ⟨last.gas, Nat.le_refl _, rfl⟩
  -- Vary the counter only after the actual child has returned.
  let reply := asCounter child 0
  let resumedAt := fun g => At r.code m (r.callPc + 1) [if child.error.isNone then 1 else 0]
    (replyMemory caller.memory child.output) g child.state sub child.output
  have response {gas : Nat} (hg : 100 ≤ gas) (Q : Evm .hegota Nat → Prop)
      (yes : Accepted child → ∀ g, gas ≤ g + 100 →
        SpecG .hegota (At r.code m (r.callPc + 17) [] (replyMemory caller.memory child.output)
          g child.state sub child.output) Q)
      (no : ¬ Accepted child → ∀ z, Rejected child.state sub z → Q z) :
      SpecG .hegota (resumedAt gas) Q := by
    rcases kind with rfl | rfl
    · exact validator_responseG (child := reply) mem size hg yes (fun b z hz _ => no b z hz)
    · exact builder_responseG (child := reply) mem size hg yes (fun b z hz _ => no b z hz)
  have writes (ok : Accepted child) (g : Nat) (hg : 700100 ≤ g) :
      SpecG .hegota (resumedAt g) (Stored r m reply sub) := by
    have room := size_replyMemory mem child.output
    refine response (by omega) _ ?_ (fun bad => (bad ok).elim)
    intro _ gas bound
    rcases kind with rfl | rfl
    · exact spec_append_validator h.writable h.impure acc h.length (by omega) (by omega)
    · exact spec_append_builder h.writable h.impure acc h.length (by omega) (by omega)
  have active := start.2.2.2.2.2.2.2.1
  have reject : ¬ Accepted child → RolledBack e s ss ∧
      ∀ evm, run e s ss = .ok evm → evm.state = child.state.restoreTxState s := by
    intro bad
    have spec := response retained (Rejected child.state sub) (fun ok => (bad ok).elim)
      (fun _ _ hz => hz)
    obtain ⟨z, meter, ⟨err, out, st, hl⟩, ran⟩ := finish h.gasFits path ready active follows
      start spec.toSpec (fun _ hz => .inr hz.1)
    refine ⟨rolledBack kind h ran err out (hl.trans (logs empty)), ?_⟩
    intro evm result
    rw [Except.ok.inj
      (result.symm.trans (h.result h.nonzero (h.plain kind) (h.pre kind) ran))]
    simp only [rollbackOnError, withStateGas, err, Option.isSome_some, ↓reduceIte, st]
  refine ⟨reject, ?_, ?_⟩
  · intro ok gas
    have spec := writes ok _ (Nat.le_trans gas (enough ok.1))
    obtain ⟨z, meter, stored, ran⟩ := finish h.gasFits path ready active follows start spec.toSpec
      (fun _ hz => .inl hz.1)
    exact append kind h storage (logs empty) stored ran
  · intro z ran ok
    have accepted := accepted_of_rollback (fun bad => (reject bad).1) ran ok
    have frame := frame_of_success kind h ran ok
    -- The prefix ends at the actual resume, so the remaining run succeeds with its own meter.
    have suffix := (runFrame_eq_of_reaches StepBy.gasHeld_le StepBy.runFrame_eq path
      e.held).symm.trans frame
    have checked : NoFrameOps .hegota last.code = true := by
      rw [show last.code = r.code from start.1]
      exact noFrameOps kind
    -- Arbitrarily large counters describe the writes of every successful run of this suffix.
    rcases runFrame_of_hoareG_stops (P := fun x => ∃ g ≥ 700100, resumedAt g x)
      (Q := Stored r m reply sub) (R := fun _ => False) checked (fun b => by
        refine ⟨b + 700100, by omega, ready.1, b + 700100, by omega, ?_⟩
        obtain ⟨hc, hj, hm, pc, stack, memory, _, rest⟩ := start
        exact ⟨hc, hj, hm, pc, stack, memory, rfl, rest⟩)
      (Triple.consequence (fun x ⟨g, hg, hx⟩ => writes accepted g hg x hx) (fun _ h => h)
        fun _ h => .inl h) suffix with
      ⟨_, ⟨failed, _⟩ | good⟩ | ⟨_, _, never, _⟩
    · exact (failed ok).elim
    · obtain ⟨g, _, stored⟩ := good 0
      exact append (z := asCounter z g) (meter := z.gas) kind h storage (logs empty) stored
        frame
    · obtain ⟨_, _, impossible⟩ := never 0
      exact impossible.elim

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

/-- Both contracts reach the verifier and check its actual response under the state gas meter. -/
theorem checks_proof (e : Entry m)
    -- A paid registration to one of the two installed contracts.
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    -- The validator input has no consolidation marker.
    (nonzero : r = validator → m.calldata.extract 48 80 ≠ wordBytes 0)
    -- The verifier may hold any code, including empty code.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- Assume the verifier code is not a delegation indicator.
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
  refine ⟨caller, msg, c, fun _ ran => h.exists_verifier_run kind reach activeH sentH
    c.details.target ran, ?_⟩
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
  · exact nextReady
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
theorem Result.accepted_of_success (h : Result r e s ss caller child)
    (ran : run e s ss = .ok last) (ok : last.error = none) : Accepted child :=
  accepted_of_rollback (fun bad => (h.reject bad).1) ran ok

/-- With gas for the writes the contract appends exactly when its verifier check passes. -/
theorem Result.appended_iff (h : Result r e s ss caller child)
    (gas : 700100 ≤ caller.gas.gasLeft + child.gas.gasLeft) :
    Appended r e s ss ↔ Accepted child := by
  refine ⟨?_, fun ok => h.accept ok gas⟩
  rintro ⟨_, ran, ⟨ok, -⟩, -⟩
  exact h.accepted_of_success ran ok

/-- A failed call, a reply of other than 32 bytes or a word other than one rolls back. -/
theorem Result.rolledBack_of_failure (h : Result r e s ss caller child)
    (bad : child.error ≠ none ∨ child.output.size ≠ 32 ∨ loadWord child.output 0 32 ≠ 1) :
    RolledBack e s ss := by
  refine (h.reject ?_).1
  rintro ⟨ok, size, word⟩
  rcases bad with failed | length | wrong
  · exact failed ok
  · exact length size
  · exact wrong (by rw [word, loadWord_wordBytes])

private theorem nonzero_of_success (h : PaidCall r m s paid)
    (ran : run e s ss = .ok last) (ok : last.error = none) :
    r = validator → m.calldata.extract 48 80 ≠ wordBytes 0 := by
  rintro rfl zero
  obtain ⟨_, ran', ⟨err, -⟩, -⟩ := validator_reverts_of_zero_prefix (ss := ss) e h zero
  rw [Except.ok.inj (ran.symm.trans ran'), err] at ok
  contradiction

/-- Every successful paid registration ran the canonical check and received the word one. -/
theorem verifier_of_success
    -- A paid call runs one of the two registration contracts.
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    -- The address supplies the verifier code.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- Assume the verifier code is not a delegation indicator.
    (direct : delegatedAddress .hegota verifier = none)
    -- The paid message ended with no error.
    (ran : run e s ss = .ok last) (ok : last.error = none) :
    -- A validator registration has no consolidation marker.
    (r = validator → m.calldata.extract 48 80 ≠ wordBytes 0) ∧
    -- The actual first child ran on the prescribed input and passed all three checks.
    ∃ caller msg child, Call r e paid ss verifier caller msg ∧
      VerifierRun caller msg child ∧ Accepted child := by
  have nz := nonzero_of_success h ran ok
  obtain ⟨a, v, check⟩ := checks_proof (ss := ss) e kind h nz lookup direct
  obtain ⟨z, hr⟩ := check.returned last ran
  exact ⟨nz, a, v, z, check.toCall, hr, (check.result z hr).accepted_of_success ran ok⟩

/-- A successful paid registration appends its record and log under the actual state gas meter.

The state gas charge counts net fresh slots, since the queue can reuse slots. -/
theorem appended_of_success
    -- A paid call runs one of the two registration contracts.
    (kind : r = validator ∨ r = builder) (h : PaidCall r m s paid)
    -- The address supplies the verifier code.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- Assume the verifier code is not a delegation indicator.
    (direct : delegatedAddress .hegota verifier = none)
    -- The paid message ended with no error.
    (ran : run e s ss = .ok last) (ok : last.error = none) :
    -- The run appended one record and its log, and charged state gas per fresh slot.
    Appended r e s ss := by
  obtain ⟨_, _, check⟩ := checks_proof (ss := ss) e kind h (nonzero_of_success h ran ok) lookup
    direct
  obtain ⟨z, hr⟩ := check.returned last ran
  exact (check.result z hr).success last ran ok

/-- With an empty verifier, every paid registration reverts. -/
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

/-- Preparing an ordinary call to a live recipient gives the meter that these proofs take. -/
theorem Entry.of_prepareFirstFrame {chainId : Nat} {tx : Message .hegota}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {writes : Std.ExtTreeSet Address} {first : FirstFrame .hegota StateGasMeter} {dest : Address}
    -- The transaction calls a recipient.
    (target : tx.target = some dest)
    -- The preparation of the first frame succeeds.
    (prepared : prepareFirstFrame (Meter := StateGasMeter) chainId tx state substate auths
      writes = .ok first)
    -- The transaction has no EIP-8141 frame context.
    (ordinary : tx.txEnv.frame = none)
    -- The recipient has a nonce or code, so no new-account charge applies.
    (live : HasNonceOrCode state dest) :
    -- The prepared meter and message form an entry.
    ∃ e : Entry first.message, e.meter = first.meter := by
  obtain ⟨done, applied, read, meter, code, hread, hmeter, -, hfirst⟩ :=
    prepareFirstFrame_call_eq_ok target prepared
  -- The commit after the authorizations clears the spill, and no state charge follows.
  have spill : meter.spill = 0 := by
    -- Authorizations keep a nonce or code, so the recipient stays alive.
    have kept := hasNonceOrCode_foldlM_applyAuthorization applied dest live
    have alive : done.state.isAccountAlive dest = true := by
      cases hd : done.state.isAccountAlive dest
      · unfold HasNonceOrCode at kept
        rw [TransactionState.isAccountAlive_eq_false_iff_getAccount_eq_empty.mp hd] at kept
        simp [State.EMPTY_ACCOUNT] at kept
      · rfl
    have live : read.isAccountAlive dest = true := by
      rw [hread]
      split <;> simp only [TransactionState.isAccountAlive_recordAccountRead, alive]
    split at hmeter
    · rename_i charged
      simp [live] at charged
    · rw [hmeter]
      rfl
  rcases hfirst with ⟨-, rfl⟩ | ⟨delegate, meter', code', -, charge, -, rfl⟩
  · refine ⟨{ meter := meter, ordinary, spill := spill, gas := ?_ }, rfl⟩
    change meter.gasLeft = meter.gasLeft + meter.spill
    rw [spill]
    rfl
  · -- The access to the delegate is charged to execution gas only.
    have spill' : meter'.spill = 0 := by
      rw [ite_eq_left (by decide)] at charge
      change StateGasMeter.charge meter _ = _ at charge
      unfold StateGasMeter.charge at charge
      split at charge
      · cases charge
      · cases charge
        exact spill
    refine ⟨{ meter := meter', ordinary, spill := spill', gas := ?_ }, rfl⟩
    change meter'.gasLeft = meter'.gasLeft + meter'.spill
    rw [spill']
    rfl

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
      -- Writing pending code keeps the storage of every account.
      (∀ a, storageOf out.state a = storageOf last.state a) ∧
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
    intro a
    funext k
    unfold storageOf TransactionState.getStorage
    rw [block, slots, clears]

end EthLib.Execution.Blocks.PqRegistrations.Metered
