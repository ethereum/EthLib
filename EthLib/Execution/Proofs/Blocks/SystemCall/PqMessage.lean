module

public import EthLib.Execution.Proofs.Blocks.SystemCall.PqCall
public import EthLib.Execution.Proofs.Blocks.SystemCall.PqStatic
public import EthLib.Execution.Proofs.Blocks.SystemCall.PqAppend
public import EthLib.Execution.Proofs.Blocks.SystemCall.PqInput

/-!
# Proofs: paid EIP-8483 messages in the single-counter model

A [validator][v] or [builder][b] registration runs after the value transfer.

It pays at least the fixed [fee][fee].

[fee]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#shared
[v]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#add-pq-registration-request
[b]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-pq-registration-request-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrations

open EthLib.Base (U256 Address)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE)
open EthLib.Execution.Blocks.SystemContract

open EthLib.Execution.Blocks.RequestQueue (requestLog)

/-- The code, proof call site and queue layout of a registration contract. -/
structure Registration where
  /-- The address of the contract. -/
  address : Address
  /-- The runtime code installed at that address. -/
  code : ByteArray
  /-- The position of the STATICCALL to the verifier in the code. -/
  callPc : Nat
  /-- The bytes of call data before the signature, which the record and the log copy. -/
  inputSize : Nat
  /-- The storage slots that one queued record occupies. -/
  recordSlots : Nat
  /-- The bytes that the dequeue reads back from the queue slot at an index. -/
  record : (U256 → U256) → U256 → ByteArray
  /-- The storage after appending the caller's record to the queue. -/
  write : Address → ByteArray → (U256 → U256) → U256 → U256

/-- The validator record includes the 42 bytes that follow the signed keys. -/
def validator : Registration :=
  { address := VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
    code := VALIDATOR_CODE
    callPc := 262
    inputSize := VALIDATOR_PQ_REGISTRATION_INPUT_SIZE
    recordSlots := 5
    record := validatorRecord
    write := validatorAfterAdd }

/-- The builder contract queues only the caller and the two keys. -/
def builder : Registration :=
  { address := BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
    code := BUILDER_CODE
    callPc := 246
    inputSize := BUILDER_PQ_REGISTRATION_INPUT_SIZE
    recordSlots := 4
    record := builderRecord
    write := builderAfterAdd }

/-- A direct call that moves value to installed devnet-1 code at Hegotá, before any check. -/
structure DirectCall (r : Registration) (m : Message .hegota) (s paid : TransactionState) :
    Prop where
  target : m.target = some r.address
  current : m.currentTarget = r.address
  address : m.codeAddress = some r.address
  code : m.code = r.code
  installed : s.getCode (s.getAccount r.address).codeHash = .ok r.code
  ordinary : m.caller ≠ SYSTEM_ADDRESS
  impure : m.txEnv.pure = false
  route : m.txEnv.precompiles = some
  -- The transfer to the registration contract executes before byte zero.
  transfer : m.shouldTransferValue = true
  moved : s.moveEther .hegota m.caller m.currentTarget m.value = .ok paid
  -- Debiting this caller cannot remove an empty account and its storage.
  live : (s.getAccount m.caller).nonce ≠ 0 ∨
    (s.getAccount m.caller).codeHash ≠ State.EMPTY_CODE_HASH
  openQueue : storageOf s m.currentTarget 0 = 0

/-- A direct, paid call to installed devnet-1 code at Hegotá, independent of the gas meter. -/
structure PaidCall (r : Registration) (m : Message .hegota) (s paid : TransactionState) :
    Prop extends DirectCall r m s paid where
  writable : m.isStatic = false
  -- A frame with payment approval could write even inside a static call.
  noPayment : NoPayment m.txEnv
  -- The fixed fee of EIP-8483, 0.0005 ETH in wei.
  fee : 500000000000000 ≤ m.value.toNat
  -- Exclude fee queries and 128-byte validator consolidations.
  length : m.calldata.size = r.inputSize + 2264
  -- Even the last slot of the record at the old tail fits.
  fits : 4 + r.recordSlots * (storageOf s m.currentTarget 3).toNat + (r.recordSlots - 1) < 2 ^ 256
  depth : m.depth + 1 ≤ STACK_DEPTH_LIMIT
  -- This covers dispatch, the call and the check even if the child spends its grant.
  gas : 14404 ≤ m.gas
  gasFits : m.gas < 2 ^ 256

/-- The frame starts with the logs of the value transfer, including the EIP-7708 log. -/
def paidSubstate (m : Message .hegota) (ss : Substate) : Substate :=
  { ss with
    logs := pushTransferLog .hegota ss.logs m.caller m.currentTarget m.value
    simulatedLogs := pushSimulatedTransferLog .hegota ss.simulatedLogs m.caller m.currentTarget
      m.value m.isCallCode }

/-- The paid frame from which the interpreter reads byte zero. -/
def entryFrame (m : Message .hegota) (paid : TransactionState) (ss : Substate) : Evm .hegota Nat :=
  startFrame m paid (paidSubstate m ss) (GasMeter.start m.gas m.reservoir)

/-- Run the outer message with a single gas counter, including the transfer and rollback. -/
def registrationRun (m : Message .hegota) (s : TransactionState) (ss : Substate) :=
  (processMessage .hegota m s ss (Meter := Nat)).map Subtype.val

variable {r : Registration} {m msg : Message .hegota} {s paid : TransactionState} {ss : Substate}
  {caller child stopped : Evm .hegota Nat} {verifier : ByteArray}

/-- The fee makes the value nonzero. -/
theorem PaidCall.nonzero (h : PaidCall r m s paid) : m.value ≠ 0 := by
  intro hz
  have := h.fee
  rw [hz] at this
  contradiction

/-- A nonzero transfer keeps the storage from which dispatch and the append read. -/
theorem DirectCall.storage (h : DirectCall r m s paid) (nonzero : m.value ≠ 0) :
    storageOf paid m.currentTarget = storageOf s m.currentTarget :=
  funext fun k => TransactionState.getStorage_moveEther_of_nonceOrCode h.moved nonzero h.live
    _ (U256.toBeBytes k)

/-- The transfer keeps the storage from which dispatch and the append read. -/
theorem PaidCall.storage (h : PaidCall r m s paid) :
    storageOf paid m.currentTarget = storageOf s m.currentTarget :=
  h.toDirectCall.storage h.nonzero

/-- Moving the value leaves code lookup unchanged. -/
theorem DirectCall.lookup (h : DirectCall r m s paid) (a : Address) :
    paid.getCode (paid.getAccount a).codeHash = s.getCode (s.getAccount a).codeHash := by
  rw [TransactionState.getCode_moveEther h.moved,
    (TransactionState.moveEther_nonce_codeHash h.moved a).2]

/-- Both registration addresses run ordinary code, outside the protocol verifiers. -/
theorem DirectCall.plain (h : DirectCall r m s paid) (kind : r = validator ∨ r = builder) :
    m.codeAddress.filter (isProtocolVerifier .hegota) = none := by
  rw [h.address]
  rcases kind with rfl | rfl <;> decide +kernel

/-- No precompile intercepts either registration address. -/
theorem DirectCall.pre (h : DirectCall r m s paid) (kind : r = validator ∨ r = builder) :
    precompileAddress .hegota m = none := by
  rw [precompileAddress, h.address, h.route]
  rcases kind with rfl | rfl <;> decide +kernel

/-- Both registration contracts have code. -/
theorem Registration.code_size_ne_zero (kind : r = validator ∨ r = builder) : r.code.size ≠ 0 := by
  rcases kind with rfl | rfl
  · change VALIDATOR_CODE.size ≠ 0
    rw [validatorCode_eq_ofNat, NatCode.size_ofNat]
    decide
  · change BUILDER_CODE.size ≠ 0
    rw [builderCode_eq_ofNat, NatCode.size_ofNat]
    decide

/-- The end of the frame gives the result of the message with rollback on error. -/
theorem DirectCall.result {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {meter : Meter}
    -- The meter holds at most the gas of the message, under any lawful meter type.
    {held : GasMeter.gasHeld meter ≤ m.gas} {stopped : Evm .hegota Meter}
    -- The direct call moves a nonzero value.
    (h : DirectCall r m s paid) (nonzero : m.value ≠ 0)
    -- The registration address runs ordinary EVM code.
    (plain : m.codeAddress.filter (isProtocolVerifier .hegota) = none)
    -- The call does not select a precompile.
    (pre : precompileAddress .hegota m = none)
    -- The frame runs from any meter, with the interpreter as the runner for nested messages.
    (ran : runFrame (step .hegota) (step_decreases .hegota) m.gas (processRunner .hegota m.gas)
      (startFrame m paid (paidSubstate m ss) meter) held = .ok stopped) :
    -- On failure the snapshot predates the transfer.
    (processMessage .hegota m s ss meter held).map Subtype.val = .ok (rollbackOnError s stopped) :=
  processMessage_map_val_value ⟨h.transfer, nonzero⟩ h.moved plain pre ran

/-- A failed registration leaves the snapshot readable and adds no registration log.

The failed frame still holds the transfer logs, which the parent discards on error. -/
def Reverted {Meter : Type} (m : Message .hegota) (s : TransactionState) (ss : Substate)
    (evm : Evm .hegota Meter) : Prop :=
  evm.error = some .revert ∧ evm.output = .empty ∧ TransactionState.ReadsAs evm.state s ∧
    evm.substate.logs = (paidSubstate m ss).logs

/-- The single-counter message ends with a revert that leaves the snapshot readable. -/
def RolledBack (m : Message .hegota) (s : TransactionState) (ss : Substate) : Prop :=
  ∃ evm, registrationRun m s ss = .ok evm ∧ Reverted m s ss evm

/-- An empty revert rolls back the writes, including the fee, under any meter. -/
theorem reverted_of_revert {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    -- The meter holds at most the gas of the message, under any lawful meter type.
    {meter : Meter} {held : GasMeter.gasHeld meter ≤ m.gas} {stopped : Evm .hegota Meter}
    -- The interpreter returns the frame after rollback.
    (run : (processMessage .hegota m s ss meter held).map Subtype.val =
      .ok (rollbackOnError s stopped))
    -- The frame reverted with no output.
    (herr : stopped.error = some .revert) (hout : stopped.output = .empty)
    -- The only logs are those of the value transfer.
    (hl : stopped.substate.logs = (paidSubstate m ss).logs) :
    -- Accounts, storage, transient storage and code read as before.
    Reverted m s ss (rollbackOnError s stopped) := by
  obtain ⟨ended, he, heq⟩ := EthLib.Base.map_ok_iff.mp run
  have er : (rollbackOnError s stopped).error = some .revert := by
    simp [rollbackOnError, herr]
  refine ⟨er, by simp [rollbackOnError, herr, hout], ?_, by simp [rollbackOnError, herr, hl]⟩
  rw [← heq]
  exact processMessage_reads_of_error he (by rw [heq, er]; rfl)

/-- An empty revert rolls back the writes, including the fee, with no registration log. -/
theorem rolledBack_of_revert
    -- The interpreter returns the frame after rollback.
    (run : registrationRun m s ss = .ok (rollbackOnError s stopped))
    -- The frame reverted with no output.
    (herr : stopped.error = some .revert) (hout : stopped.output = .empty)
    -- The only logs are the ones present at byte zero.
    (hl : stopped.substate.logs = (paidSubstate m ss).logs) :
    -- Accounts, storage, transient storage and code read as before.
    RolledBack m s ss :=
  ⟨_, run, reverted_of_revert run herr hout hl⟩

/-- The suspended registration frame came from the first instruction of the paid message. -/
structure CallsVerifier (r : Registration) (m : Message .hegota) (paid : TransactionState)
    (ss : Substate) (verifier : ByteArray) (caller : Evm .hegota Nat) (msg : Message .hegota) :
    Prop where
  sent : Sends (entryFrame m paid ss) caller msg
  length : msg.calldata.size = 2596
  call : VerifierCall r.code verifier r.callPc r.inputSize m paid (paidSubstate m ss) caller msg

/-- The caller after STATICCALL, with the flag, output bytes, actual gas and child state. -/
def resumed (r : Registration) (m : Message .hegota) (caller child : Evm .hegota Nat) :=
  At r.code m (r.callPc + 1) [if child.error.isNone then 1 else 0]
    (replyMemory caller.memory child.output) (caller.gas + child.gas) child.state
    (incorporateChild .hegota caller child).substate child.output

/-- Run the paid message across its static call and through a suffix of ordinary instructions. -/
theorem PaidCall.resume {Q : Evm .hegota Nat → Prop}
    -- The value transfer succeeds at an ordinary code address.
    (h : PaidCall r m s paid)
    -- The registration address is outside the protocol verifiers.
    (plain : m.codeAddress.filter (isProtocolVerifier .hegota) = none)
    -- No precompile intercepts it.
    (pre : precompileAddress .hegota m = none)
    -- The paid frame sends this message and the verifier returns this frame.
    (hc : CallsVerifier r m paid ss verifier caller msg) (hr : VerifierRun caller msg child)
    -- Every run of the suffix stops with the postcondition.
    (finish : Spec .hegota (resumed r m caller child) Q) :
    -- The actual message ends with that frame, rolled back on failure.
    ∃ last, registrationRun m s ss = .ok (rollbackOnError s last) ∧ Q last := by
  obtain ⟨evm, reach, running, sent⟩ := hc.sent
  obtain ⟨c, j, cm, pc, stack, -, -, active, err, out, -⟩ := hc.call.frame
  obtain ⟨ended, ran, rfl⟩ := EthLib.Base.map_ok_iff.mp hr
  -- The runner uses the child substate and the full gas bound of the paid message.
  have within : GasMeter.gasHeld evm.gas ≤ m.gas := reach.gasHeld_le Step.gasHeld_le
  have lt : msg.gas < m.gas :=
    Nat.lt_of_lt_of_le (step_decreases .hegota running sent).1 within
  have runChild : processRunner .hegota (Meter := Nat) m.gas caller msg lt = .ok ended := by
    simp only [processRunner, hc.call.target]
    exact ran
  -- The empty stack has room for the status flag.
  obtain ⟨after, res, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    resumeCall_eq (child := ended.val) (caller := caller) (o := 0) (osz := 32)
      (by rw [stack]; decide)
  have ha : resumed r m caller ended.val after :=
    ⟨a1.trans c, a2.trans j, a3.trans cm, a4.trans (by rw [pc]), a5.trans (by rw [stack]),
      a6, a7, a8.trans active, a9.trans err, a10.trans out,
      a11.trans (by rw [incorporateChild_eq]), a12, a13⟩
  have one := StepBy.child running sent lt runChild res
  obtain ⟨last, hlast, hq⟩ := finish.runFrame (runChild := processRunner .hegota m.gas)
    ha (Nat.le_trans one.gasHeld_le within)
  refine ⟨last, h.result h.nonzero plain pre ?_, hq⟩
  exact (runFrame_eq_of_reaches (runChild := processRunner .hegota m.gas)
    Step.gasHeld_le Step.runFrame_eq reach (Nat.le_refl _)).trans
      ((one.runFrame_eq within).trans hlast)

/-- A static verifier keeps the contract account and the queue and adds no logs, under any meter. -/
theorem PaidCall.verifier_reads {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    {caller child : Evm .hegota Meter} {low : Evm .hegota Nat}
    -- A direct paid call sends its message to the verifier.
    (h : PaidCall r m s paid)
    (call : VerifierCall r.code verifier r.callPc r.inputSize m paid (paidSubstate m ss) low msg)
    -- The caller under the actual meter has the state of the counter frame.
    (state : caller.state = low.state)
    -- The code lookup succeeds, including at an empty account.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- The registration code is nonempty.
    (nonempty : r.code.size ≠ 0)
    -- The child frame is the result of running the verifier.
    (hr : VerifierRun caller msg child) :
    -- The contract account still exists.
    (child.state.getAccountOptional m.currentTarget).isSome = true ∧
    -- The queue reads as it did before the transfer.
    storageOf child.state m.currentTarget = storageOf s m.currentTarget ∧
    -- The verifier adds no log.
    child.substate.logs = #[] := by
  have reads := call.reads
  rw [← state] at reads
  have read : caller.state.getCode (caller.state.getAccount msg.currentTarget).codeHash =
      .ok msg.code := by
    rw [reads, call.current, call.installed]
    exact (h.lookup _).trans lookup
  have hp : NoPayment msg.txEnv := by rw [call.tx]; exact h.noPayment
  have same := verifier_static hr read call.target call.static call.value hp m.currentTarget
    (by simp)
  refine ⟨?_, ?_, verifier_logs hr read call.target call.static call.value hp⟩
  · rw [same.1, reads, h.current]
    exact isSome_of_getCode nonempty ((h.lookup r.address).trans h.installed)
  · rw [← h.storage]
    funext k
    unfold storageOf
    rw [same.2.1, reads]
    rfl

/-- A static verifier leaves the registration storage, contract account and logs intact. -/
theorem PaidCall.verifier_effects
    -- A direct paid call sends its message to the verifier.
    (h : PaidCall r m s paid) (hc : CallsVerifier r m paid ss verifier caller msg)
    -- The code lookup succeeds, including at an empty account.
    (lookup : s.getCode (s.getAccount LEANXMSS_VERIFIER_ADDRESS).codeHash = .ok verifier)
    -- The registration code is nonempty.
    (nonempty : r.code.size ≠ 0)
    -- The child frame is the result of running the verifier.
    (hr : VerifierRun caller msg child) :
    -- The contract account still exists.
    (child.state.getAccountOptional m.currentTarget).isSome = true ∧
    -- The queue reads as it did before the transfer.
    storageOf child.state m.currentTarget = storageOf s m.currentTarget ∧
    -- No log has followed the value transfer yet.
    (incorporateChild .hegota caller child).substate.logs = (paidSubstate m ss).logs := by
  obtain ⟨acc, storage, empty⟩ := h.verifier_reads hc.call rfl lookup nonempty hr
  refine ⟨acc, storage, ?_⟩
  rw [incorporateChild_eq]
  split <;> simp [empty, hc.call.logs]

end EthLib.Execution.Blocks.PqRegistrations
