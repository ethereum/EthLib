module

public import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderDeposits
public import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderExits
public import EthLib.Execution.Proofs.Blocks.SystemCall.QueueFifo
public import EthLib.Execution.Proofs.Transactions.DirectCall

/-!
# Proofs: first-in, first-out delivery of the builder queues of EIP-8282

Each [system call][queue] returns the oldest surviving requests, up to the cap, and keeps the rest.

Each submission runs under the [state gas meter][gas].

A direct transaction settles the queue writes of its first frame.

[queue]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#request-queue-and-system-call
[gas]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-level-gas-accounting-reservoir-model
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Address Fork U256)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState BlockState)
open RequestQueue SystemContract

namespace BuilderQueue

/-- The two queues of [EIP-8282][requests] have different record layouts and payment rules.

[requests]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#specification -/
inductive Kind where
  | deposit
  | exit

/-- The deployed contract, including its cap and fee target. -/
def Kind.contract : Kind → QueueContract
  | .deposit => BuilderDeposits.BUILDER_DEPOSIT_REQUEST
  | .exit => BuilderExits.BUILDER_EXIT_REQUEST

/-- The number of storage slots per request. -/
def Kind.width : Kind → Nat
  | .deposit => BuilderDeposits.SLOTS_PER_REQUEST
  | .exit => BuilderExits.SLOTS_PER_REQUEST

/-- Both fees add the submissions since the last system call above the target to the excess.

A deposit must also fund the stake. -/
def Kind.accepts : Kind → (U256 → U256) → ByteArray → U256 → Bool
  | .deposit => BuilderDeposits.accepts
  | .exit => fun r _ => BuilderExits.BUILDER_EXIT_REQUEST.pays r

/-- The system call reverses the deposit amount and prefixes an exit key with the caller. -/
def Kind.encode : Kind → Address → ByteArray → ByteArray
  | .deposit => fun _ input =>
    input.extract 0 80 ++ ⟨(input.extract 80 88).data.reverse⟩ ++ input.extract 88 184
  | .exit => requestLog

/-- The live records encode these inputs in order, each of the right size. -/
structure Live (k : Kind) (store : U256 → U256) (waiting : List (Address × ByteArray)) : Prop where
  /-- The records run from the head up to the tail, including duplicates. -/
  records : queuedRecords k.contract.record store = waiting.map (Function.uncurry k.encode)
  /-- Every input has the size the contract accepts. -/
  sizes : ∀ c ∈ waiting, c.2.size = k.contract.inputSize

/-- The execution gas that the proofs assume for an addition, before the storage scale. -/
def Kind.addGas : Kind → Nat
  | .deposit => 300000
  | .exit => 200000

/-- The words written at the tail, with the deposit amount still in big-endian order. -/
def Kind.words : Kind → Address → ByteArray → List U256
  | .deposit => fun _ => BuilderDeposits.requestWords
  | .exit => BuilderExits.requestWords

private theorem reads_record (k : Kind) : ReadsRecord k.width k.contract.record := by
  cases k
  · change ReadsRecord BuilderDeposits.SLOTS_PER_REQUEST BuilderDeposits.record
    intro r s i h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    have h5 := h 5 (by decide)
    simp only [firstSlot, BuilderDeposits.SLOTS_PER_REQUEST, BitVec.ofNat_add,
      BitVec.ofNat_mul, BitVec.add_zero] at h0 h1 h2 h3 h4 h5
    simp only [BuilderDeposits.record, BitVec.mul_comm (6 : U256)]
    erw [h0, h1, h2, h3, h4, h5]
    rfl
  · change ReadsRecord BuilderExits.SLOTS_PER_REQUEST BuilderExits.record
    intro r s i h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    simp only [firstSlot, BuilderExits.SLOTS_PER_REQUEST, BitVec.ofNat_add,
      BitVec.ofNat_mul, BitVec.add_zero] at h0 h1 h2
    simp only [BuilderExits.record, BitVec.mul_comm (3 : U256)]
    erw [h0, h1, h2]
    rfl

variable {k : Kind} {fork : Fork} {msg : Message fork} {state : TransactionState}
  {ss : Substate} {meter : StateGasMeter} {steps : Nat} {evm : Evm fork StateGasMeter}

private theorem fresh (caller : Address) {input : ByteArray} {r : U256 → U256}
    (size : input.size = k.contract.inputSize)
    (slots : firstSlot k.width (r 3).toNat + k.width ≤ 2 ^ 256) :
    k.contract.record (afterAdd k.width (k.words caller input) r) (r 3) =
      k.encode caller input := by
  cases k
  · apply BuilderDeposits.record_afterAdd size
    change firstSlot 6 (r 3).toNat + 6 ≤ 2 ^ 256 at slots
    unfold firstSlot at slots
    unfold BuilderDeposits.SLOTS_PER_REQUEST
    omega
  · exact BuilderExits.record_afterAdd caller size slots

/-! ## Submissions under the state gas meter -/

/-- An attempt to add a request, from the start of the frame to its actual result. -/
structure Submission (k : Kind) {fork : Fork} (msg : Message fork) (state : TransactionState)
    (ss : Substate) (meter : StateGasMeter) (steps : Nat)
    (evm : Evm fork StateGasMeter) : Prop where
  /-- The frame runs from Glamsterdam. -/
  active : .glamsterdam ≤ fork
  /-- The storage belongs to the contract. -/
  target : msg.currentTarget = k.contract.entry.address
  /-- The contract holds the specified code. -/
  installed : state.getAccountCode msg.currentTarget = .ok k.contract.code
  /-- The frame runs that code. -/
  code : msg.code = k.contract.code
  /-- The caller differs from the system address. -/
  caller : msg.caller ≠ SYSTEM_ADDRESS
  /-- The frame can write storage. -/
  writable : msg.isStatic = false
  /-- The input has the size of a request. -/
  size : msg.calldata.size = k.contract.inputSize
  /-- Unless inhibited, the fee loop fits for the excess including the count before this call. -/
  fits : storageOf state msg.currentTarget 0 ≠ EXCESS_INHIBITOR →
    FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION
      (effectiveExcess k.contract.targetPerBlock (storageOf state msg.currentTarget)) steps
  /-- The execution gas covers the writes and 100 gas per step of the fee loop. -/
  gas : k.addGas * storageGasScale fork + 100 * steps ≤ meter.gasLeft
  /-- The gas held by the meter fits a word. -/
  gasFits : GasMeter.gasHeld meter < 2 ^ 256
  /-- The message bounds the gas held by the meter. -/
  held : GasMeter.gasHeld meter ≤ msg.gas
  /-- The frame starts with the actual meter, including any earlier state gas charges. -/
  ran : runFrame (step fork) (step_decreases fork) msg.gas (processRunner fork msg.gas)
    (startFrame msg state ss meter) held = .ok evm

/-- Both paths preserve the accounts, their code and all other storage. -/
private theorem Submission.writes
    -- The submission runs under the state gas meter.
    (call : Submission k msg state ss meter steps evm) :
    if k.accepts (storageOf state msg.currentTarget) msg.calldata msg.value then
      -- Acceptance stops without error.
      evm.error = none ∧
      -- The contract adds one log without topics.
      (∃ data, evm.substate.logs = ss.logs.push
        { address := msg.currentTarget, topics := [], data }) ∧
      -- The only writes are to this queue.
      WritesStorage msg.currentTarget
        (afterAdd k.width (k.words msg.caller msg.calldata) (storageOf state msg.currentTarget))
        state evm.state
    -- Rejection reverts without changing what any account reads.
    else evm.error = some .revert ∧ evm.state.ReadsAs state := by
  have account := isSome_of_getCode (state := state) (address := msg.currentTarget)
    k.contract.size_ne_zero call.installed
  have active : .shapella ≤ fork := Nat.le_trans (by decide) call.active
  have start : Covered (At k.contract.code msg 0 [] .empty meter.gasLeft state ss .empty)
      (startFrame msg state ss meter) :=
    ⟨startFrame msg state ss meter.gasLeft, by simp [At, startFrame, call.code, Stack.empty],
      ⟨meter, Nat.le_refl _, rfl⟩, call.gasFits⟩
  -- Apply the bytecode rule with the log of the corresponding contract.
  have spec : Spec (Meter := StateGasMeter) fork
      (Covered (At k.contract.code msg 0 [] .empty meter.gasLeft state ss .empty))
      (Covered fun low =>
        if k.accepts (storageOf state msg.currentTarget) msg.calldata msg.value then
          Added k.width msg.currentTarget (k.words msg.caller msg.calldata)
            (match k with
             | .deposit => msg.calldata
             | .exit => BuilderExits.logData msg.caller msg.calldata) state ss low
        else Answer state none low) := by
    cases k
    · exact BuilderDeposits.spec_add_covered active call.caller call.writable account
        call.size call.fits call.gas
    · exact BuilderExits.spec_add_covered active call.caller call.writable account
        call.size call.fits call.gas
  -- The stopped frame has the same error and storage as its one-counter witness.
  obtain ⟨stopped, ran, low, result, ⟨_, _, eq⟩, _⟩ := spec.runFrame
    (bound := msg.gas) (runChild := processRunner fork msg.gas) start call.held
  rw [Except.ok.inj (call.ran.symm.trans ran), eq]
  split at result <;> rename_i h
  · rw [ite_eq_left h]
    exact ⟨result.1, ⟨_, result.2.2.2⟩, result.2.2.1⟩
  · rw [ite_eq_right h]
    exact ⟨result.2.1, result.1⟩

private theorem Submission.result (call : Submission k msg state ss meter steps evm) :
    if k.accepts (storageOf state msg.currentTarget) msg.calldata msg.value then
      evm.error = none ∧ storageOf evm.state msg.currentTarget =
        afterAdd k.width (k.words msg.caller msg.calldata) (storageOf state msg.currentTarget)
    else evm.error = some .revert ∧
      storageOf evm.state msg.currentTarget = storageOf state msg.currentTarget := by
  have writes := call.writes
  split at writes <;> rename_i paid
  · rw [ite_eq_left paid]
    exact ⟨writes.1, funext writes.2.2.1⟩
  · rw [ite_eq_right paid]
    exact ⟨writes.1, funext fun _ => (writes.2.1 msg.currentTarget List.not_mem_nil).2.1 _⟩

/-- A rejected submission reverts and leaves every slot of the queue unchanged. -/
theorem Submission.rejected (call : Submission k msg state ss meter steps evm)
    (reject : k.accepts (storageOf state msg.currentTarget) msg.calldata msg.value = false) :
    evm.error = some .revert ∧
      storageOf evm.state msg.currentTarget = storageOf state msg.currentTarget := by
  simpa only [reject, Bool.false_eq_true, ite_false] using call.result

/-- While inhibited, even a fully funded submission reverts without changing the queue. -/
theorem Submission.inhibited (call : Submission k msg state ss meter steps evm)
    (inhibit : storageOf state msg.currentTarget 0 = EXCESS_INHIBITOR) :
    evm.error = some .revert ∧
      storageOf evm.state msg.currentTarget = storageOf state msg.currentTarget := by
  apply call.rejected
  cases k
  · rw [Kind.accepts, BuilderDeposits.accepts, countedFee, ite_eq_left inhibit]
  · change paysFee (countedFee _ (storageOf state msg.currentTarget)) msg.value = false
    rw [countedFee, ite_eq_left inhibit]
    rfl

/-- A paid submission appends its record after all earlier records. -/
theorem Submission.queued
    -- The frame meets the code, input and gas bounds of a submission.
    (call : Submission k msg state ss meter steps evm)
    -- The value covers the counted fee and any required stake.
    (paid : k.accepts (storageOf state msg.currentTarget) msg.calldata msg.value = true)
    -- The head has not passed the tail.
    (order : (storageOf state msg.currentTarget 2).toNat ≤
      (storageOf state msg.currentTarget 3).toNat)
    -- All slots of the new record fit.
    (slots : firstSlot k.width (storageOf state msg.currentTarget 3).toNat + k.width ≤ 2 ^ 256) :
    -- All earlier records precede the new record.
    queuedRecords k.contract.record (storageOf evm.state msg.currentTarget) =
      queuedRecords k.contract.record (storageOf state msg.currentTarget) ++
        [k.encode msg.caller msg.calldata] := by
  have result := call.result
  rw [ite_eq_left paid] at result
  have len : (k.words msg.caller msg.calldata).length = k.width := by cases k <;> rfl
  rw [result.2, queuedRecords_afterAdd (reads_record k) (by cases k <;> decide) len order slots,
    fresh msg.caller call.size slots]

/-- A paid submission succeeds, keeps the excess and increments the count for the next fee. -/
theorem Submission.accepted
    -- The frame meets the code, input and gas bounds of a submission.
    (call : Submission k msg state ss meter steps evm)
    -- The value covers the counted fee and any required stake.
    (paid : k.accepts (storageOf state msg.currentTarget) msg.calldata msg.value = true)
    -- All slots of the new record fit.
    (slots : firstSlot k.width (storageOf state msg.currentTarget 3).toNat + k.width ≤ 2 ^ 256)
    -- The count can increase without overflow.
    (count : (storageOf state msg.currentTarget 1).toNat + 1 < 2 ^ 256) :
    -- The frame succeeds.
    evm.error = none ∧
    -- The excess stays.
    storageOf evm.state msg.currentTarget 0 = storageOf state msg.currentTarget 0 ∧
    -- The count increases by one.
    (storageOf evm.state msg.currentTarget 1).toNat =
      (storageOf state msg.currentTarget 1).toNat + 1 := by
  have result := call.result
  rw [ite_eq_left paid] at result
  have len : (k.words msg.caller msg.calldata).length = k.width := by cases k <;> rfl
  obtain ⟨excess, counted⟩ := afterAdd_counters len slots
  rw [result.2, counted, BitVec.toNat_add, show (1 : U256).toNat = 1 from rfl,
    Nat.mod_eq_of_lt count]
  exact ⟨result.1, excess, rfl⟩

/-! ## Direct transactions -/

open EthLib.Execution.Transactions

/-- The inputs and output of a direct [submission][write] under the ordinary transaction rules.

The data has the size of a [deposit][deposit] or an [exit][exit].

[write]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#write-path
[deposit]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#deposit-requests
[exit]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#exit-requests -/
structure Direct (k : Kind) {fork : Fork} (env : BlockEnvironment fork) (block : BlockState)
    (included : Included) (tx : Transaction) (steps : Nat) (out : TransactionOutput) : Prop where
  /-- The fork is Glamsterdam or later, so the state gas meter applies. -/
  active : .glamsterdam ≤ fork
  /-- The transaction itself calls the contract. -/
  target : tx.to = some k.contract.entry.address
  /-- No authorization precedes the message. -/
  auths : tx.authorizations = []
  /-- The contract holds the specified code before the transaction. -/
  installed : (TransactionState.ofBlock block).getAccountCode k.contract.entry.address =
    .ok k.contract.code
  /-- The sender cannot take the system branch. -/
  caller : included.sender ≠ SYSTEM_ADDRESS
  /-- The data has 184 bytes for a deposit or 48 for an exit. -/
  size : tx.data.size = k.contract.inputSize
  /-- Unless inhibited, the fee loop fits the excess and count before the transaction. -/
  fits : let r := storageOf (.ofBlock block) k.contract.entry.address
    r 0 ≠ EXCESS_INHIBITOR →
      FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION
        (effectiveExcess k.contract.targetPerBlock r) steps
  /-- The allocated execution gas covers the writes and the fee loop without the reservoir. -/
  gas : k.addGas * storageGasScale fork + 100 * steps ≤
    (allocateGas fork tx included.intrinsicGas).execution
  /-- The transaction returns an output, which may report a revert. -/
  ran : processTransaction env block included tx = .ok out

variable {env : BlockEnvironment fork} {block : BlockState} {included : Included}
  {tx : Transaction} {out : TransactionOutput}

/-- The submission frame also links every other contract to the transaction output. -/
private theorem Direct.frame
    -- The transaction meets the input and gas bounds and returns an output.
    (call : Direct k env block included tx steps out) :
    -- The first frame starts after the gas purchase and any value transfer.
    ∃ (msg : Message fork) (entry : TransactionState) (sub : Substate)
        (stopped : Evm fork StateGasMeter),
      DirectEntry env block included tx msg entry sub ∧
      -- This frame runs the submission with the initial meter.
      Submission k msg entry sub (StateGasMeter.start msg.gas msg.reservoir) steps stopped ∧
      -- It receives the transaction sender, data and value.
      msg.caller = included.sender ∧
      msg.calldata = tx.data ∧
      msg.value = tx.value ∧
      -- Entry logs hold transfer amounts.
      (∀ log ∈ sub.logs.toList, log.data.size = 32) ∧
      -- Only a successful frame passes on its logs.
      out.logs = (if stopped.error.isSome then #[] else stopped.substate.logs) ∧
      -- Settlement reports the frame's error.
      out.error = stopped.error ∧
      -- The frame links each deployed contract to the transaction output.
      ContractStates block entry stopped out := by
  obtain ⟨msg, entry, sub, stopped, entered, _, target, code, writable, caller, data, value,
    gas, _, ran, err, entryLogs, logs, contracts⟩ :=
    exists_directFrame_of_processTransaction call.active call.target call.auths call.installed
      k.contract.size_ne_zero k.contract.delegatedAddress_eq_none k.contract.addedAt call.ran
  obtain ⟨installed, before, _⟩ := contracts k.contract.size_ne_zero call.installed
  have start : storageOf entry msg.currentTarget =
      storageOf (.ofBlock block) k.contract.entry.address := by
    unfold storageOf
    rw [target, before]
  have frame : Submission k msg entry sub (StateGasMeter.start msg.gas msg.reservoir)
      steps stopped := by
    refine ⟨call.active, target, target.symm ▸ installed, code, caller.symm ▸ call.caller,
      writable, data.symm ▸ call.size, ?_, ?_, ?_, Nat.le_refl _, ran⟩
    · rw [start]
      exact call.fits
    · change _ ≤ msg.gas
      rw [gas]
      exact call.gas
    · change msg.gas < 2 ^ 256
      rw [gas]
      exact Nat.lt_of_le_of_lt (allocateGas_execution_le call.active tx included.intrinsicGas)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide))
  exact ⟨msg, entry, sub, stopped, entered, frame, caller, data, value, entryLogs, logs, err,
    contracts⟩

/-- The transaction can emit a transfer log and a builder log with no topics. -/
theorem Direct.logs (call : Direct k env block included tx steps out) :
    ∀ log ∈ out.logs.toList, log.topics = [] ∨ log.data.size = 32 := by
  obtain ⟨msg, entry, sub, stopped, _, frame, _, _, _, entryLogs, logs, _⟩ := call.frame
  have writes := frame.writes
  rw [logs]
  split at writes
  · obtain ⟨success, ⟨data, added⟩, _⟩ := writes
    simp only [success, Option.isSome_none, Bool.false_eq_true, ite_false, added,
      Array.toList_push, List.mem_append, List.mem_singleton]
    rintro log (mem | rfl)
    · exact .inr (entryLogs log mem)
    · exact .inl rfl
  · simp [writes.1]

/-- A direct submission preserves all deployed code and the storage of every other contract. -/
theorem Direct.keeps
    -- The direct submission returns an output, possibly a revert.
    (call : Direct k env block included tx steps out)
    -- An account starts with nonempty code.
    {a : Address} {code : ByteArray} (size : code.size ≠ 0)
    -- This code is installed before gas purchase.
    (installed : (TransactionState.ofBlock block).getAccountCode a = .ok code) :
    -- The code survives at this address.
    out.state.getAccountCode a = .ok code ∧
    -- Only the recipient can gain storage writes.
    (a ≠ k.contract.entry.address →
      out.state.getStorage a = (TransactionState.ofBlock block).getStorage a) := by
  obtain ⟨msg, entry, sub, stopped, _, frame, _, _, _, _, _, _, contracts⟩ := call.frame
  obtain ⟨atEntry, before, after, kept⟩ := contracts size installed
  have writes := frame.writes
  -- Neither branch changes code, and the success branch writes only to the recipient.
  have same : stopped.state.getAccountCode a = entry.getAccountCode a ∧
      (a ≠ k.contract.entry.address → stopped.state.getStorage a = entry.getStorage a) := by
    split at writes
    · obtain ⟨_, _, written⟩ := writes
      refine ⟨?_, fun ne => funext fun key => written.2.1 a key (frame.target ▸ ne)⟩
      unfold TransactionState.getAccountCode TransactionState.getAccount
      rw [written.2.2.1, written.2.2.2]
    · refine ⟨?_, fun _ => funext (writes.2.1 a List.not_mem_nil).2.1⟩
      rw [TransactionState.getAccountCode, writes.2.1.getAccount_eq List.not_mem_nil, writes.2.2]
      rfl
  refine ⟨kept (same.1.trans atEntry), fun ne => ?_⟩
  rw [after, same.2 ne, before, ite_self]

/-- The transaction supplies the submission frame and both storage links of the queue. -/
theorem Direct.submission
    -- The transaction meets the input and gas bounds and returns an output.
    (call : Direct k env block included tx steps out) :
    -- The first frame starts after the gas purchase and any value transfer.
    ∃ (msg : Message fork) (entry : TransactionState) (sub : Substate)
        (stopped : Evm fork StateGasMeter),
      DirectEntry env block included tx msg entry sub ∧
      -- This frame runs the submission with the initial meter.
      Submission k msg entry sub (StateGasMeter.start msg.gas msg.reservoir) steps stopped ∧
      -- It receives the transaction sender, data and value.
      msg.caller = included.sender ∧
      msg.calldata = tx.data ∧
      msg.value = tx.value ∧
      -- Its storage starts at the queue before the transaction.
      storageOf entry msg.currentTarget = storageOf (.ofBlock block) k.contract.entry.address ∧
      -- Its error reaches the transaction output.
      out.error = stopped.error ∧
      -- The settled queue reads as the stopped frame, even on rejection.
      storageOf out.state k.contract.entry.address = storageOf stopped.state msg.currentTarget := by
  obtain ⟨msg, entry, sub, stopped, entered, frame, caller, data, value, _, _, err, contracts⟩ :=
    call.frame
  obtain ⟨_, before, after, _⟩ := contracts k.contract.size_ne_zero call.installed
  have target := frame.target
  have start : storageOf entry msg.currentTarget =
      storageOf (.ofBlock block) k.contract.entry.address := by
    unfold storageOf
    rw [target, before]
  refine ⟨msg, entry, sub, stopped, entered, frame, caller, data, value, start, err, ?_⟩
  -- On rejection the bytecode already left the queue unchanged before rollback.
  split at after
  · rename_i failed
    have result := frame.result
    split at result
    · simp [result.1] at failed
    · rw [result.2, start]
      unfold storageOf
      rw [after]
  · rw [target]
    unfold storageOf
    rw [after]

/-- An inhibited, underpaid or understaked request reverts and leaves every slot unchanged. -/
theorem Direct.rejected
    -- The transaction meets the input and gas bounds and returns an output.
    (call : Direct k env block included tx steps out)
    -- The inhibitor is set or the value or stake fails the payment check.
    (reject : k.accepts (storageOf (.ofBlock block) k.contract.entry.address)
      tx.data tx.value = false) :
    -- The transaction reports a revert.
    out.error = some .revert ∧
    -- The whole storage of the contract is unchanged.
    storageOf out.state k.contract.entry.address =
      storageOf (.ofBlock block) k.contract.entry.address := by
  obtain ⟨_, _, _, _, _, frame, _, data, value, start, err, finish⟩ := call.submission
  rw [← start, ← data, ← value] at reject
  rw [err, finish, ← start]
  exact frame.rejected reject

/-- While inhibited, even a fully funded transaction reverts and leaves every slot unchanged. -/
theorem Direct.inhibited
    -- The transaction meets the input and gas bounds and returns an output.
    (call : Direct k env block included tx steps out)
    -- The stored excess is the inhibitor.
    (inhibit : storageOf (.ofBlock block) k.contract.entry.address 0 = EXCESS_INHIBITOR) :
    -- The transaction reports a revert.
    out.error = some .revert ∧
    -- The whole storage of the contract is unchanged.
    storageOf out.state k.contract.entry.address =
      storageOf (.ofBlock block) k.contract.entry.address := by
  obtain ⟨_, _, _, _, _, frame, _, _, _, start, err, finish⟩ := call.submission
  rw [← start] at inhibit
  rw [err, finish, ← start]
  exact frame.inhibited inhibit

/-- A paid transaction succeeds and leaves the storage of a single insertion. -/
theorem Direct.accepted
    -- The transaction meets the input and gas bounds and returns an output.
    (call : Direct k env block included tx steps out)
    -- The value pays the counted fee and any required stake.
    (paid : k.accepts (storageOf (.ofBlock block) k.contract.entry.address)
      tx.data tx.value = true) :
    -- The transaction reports success.
    out.error = none ∧
    -- Every slot reads as after the single insertion, with the count plus one modulo `2 ^ 256`.
    storageOf out.state k.contract.entry.address = afterAdd k.width
      (k.words included.sender tx.data) (storageOf (.ofBlock block) k.contract.entry.address) := by
  obtain ⟨_, _, _, _, _, frame, caller, data, value, start, err, finish⟩ := call.submission
  rw [← start, ← data, ← value] at paid
  have result := frame.result
  rw [ite_eq_left paid] at result
  rw [err, finish, ← start, ← caller, ← data]
  exact result

/-- A paid transaction appends its record after all earlier records. -/
theorem Direct.queued
    -- The transaction meets the input and gas bounds and returns an output.
    (call : Direct k env block included tx steps out)
    -- The value pays the counted fee and any required stake.
    (paid : k.accepts (storageOf (.ofBlock block) k.contract.entry.address)
      tx.data tx.value = true)
    -- The head has not passed the tail.
    (order : (storageOf (.ofBlock block) k.contract.entry.address 2).toNat ≤
      (storageOf (.ofBlock block) k.contract.entry.address 3).toNat)
    -- The new record fits in storage.
    (slots : firstSlot k.width (storageOf (.ofBlock block) k.contract.entry.address 3).toNat +
      k.width ≤ 2 ^ 256) :
    -- The live records after settlement gain the submitted record at the tail.
    queuedRecords k.contract.record (storageOf out.state k.contract.entry.address) =
      queuedRecords k.contract.record (storageOf (.ofBlock block) k.contract.entry.address) ++
        [k.encode included.sender tx.data] := by
  obtain ⟨_, _, _, _, _, frame, caller, data, value, start, _, finish⟩ := call.submission
  rw [← start, ← data, ← value] at paid
  rw [← start] at order slots
  rw [finish, ← start, ← caller, ← data]
  exact frame.queued paid order slots

/-- Room for the next record also bounds the tail after the insertion. -/
private theorem slots_afterAdd {r : U256 → U256} {words : List U256}
    (slots : firstSlot k.width (r 3).toNat + k.width ≤ 2 ^ 256) :
    firstSlot k.width (afterAdd k.width words r 3).toNat ≤ 2 ^ 256 := by
  have tail : afterAdd k.width words r 3 = r 3 + 1 := by
    rw [afterAdd, setSlot, ite_eq_left rfl]
  rw [tail, BitVec.toNat_add, show (1 : U256).toNat = 1 from rfl]
  unfold firstSlot at *
  refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) _) ?_
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact slots

/-- The settled queue gains one live record and still meets the bounds for the system call. -/
theorem Direct.live
    -- The transaction returns an output.
    (call : Direct k env block included tx steps out)
    -- The request pays the required fee and any stake.
    (paid : k.accepts (storageOf (.ofBlock block) k.contract.entry.address)
      tx.data tx.value = true)
    -- The initial records encode the waiting inputs.
    {waiting : List (Address × ByteArray)}
    (live : Live k (storageOf (.ofBlock block) k.contract.entry.address) waiting)
    -- The head has not passed the tail.
    (order : let r := storageOf (.ofBlock block) k.contract.entry.address
      (r 2).toNat ≤ (r 3).toNat)
    -- The record fits at the tail.
    (slots : let r := storageOf (.ofBlock block) k.contract.entry.address
      firstSlot k.width (r 3).toNat + k.width ≤ 2 ^ 256)
    -- The previous excess and the new count fit together.
    (count : let r := storageOf (.ofBlock block) k.contract.entry.address
      previousExcess (r 0) + (r 1).toNat + 1 < 2 ^ 256) :
    -- Read the storage after settlement.
    let r := storageOf out.state k.contract.entry.address
    -- The counters still fit.
    Bounded r ∧
    -- The slots still fit.
    firstSlot k.width (r 3).toNat ≤ 2 ^ 256 ∧
    -- The new request follows all earlier ones.
    Live k r (waiting ++ [(included.sender, tx.data)]) := by
  dsimp only at slots count ⊢
  have added := call.queued paid order slots
  have written := (call.accepted paid).2
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- A nonempty list of records puts the new tail strictly past the head.
    have len := congrArg List.length added
    simp only [queuedRecords, List.length_map, List.length_range, List.length_append,
      List.length_singleton] at len
    omega
  · have len : (k.words included.sender tx.data).length = k.width := by cases k <;> rfl
    obtain ⟨excess, counted⟩ := afterAdd_counters len slots
    rw [written, excess, counted, BitVec.toNat_add, show (1 : U256).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [written]
    exact slots_afterAdd slots
  · rw [added, live.records, List.map_append]
    rfl
  · intro c mem
    rcases List.mem_append.mp mem with earlier | last
    · exact live.sizes c earlier
    · rw [List.mem_singleton.mp last]
      exact call.size

/-! ## Direct submissions in transaction order -/

/-- The queue storage and the inputs accepted so far in this block. -/
structure Submissions where
  /-- The next fee uses the count in this storage. -/
  store : U256 → U256
  /-- The accepted senders and inputs, in order and with duplicates. -/
  added : List (Address × ByteArray)

/-- Collect a [paid submission][write] to this contract, using the fee before the insertion.

This projection applies to included direct calls with the input conditions below.

[write]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#write-path -/
def Kind.submit (k : Kind) (prior : Submissions) (tx : Transaction) :
    Except TransactionError Submissions := do
  let sender ← recoverSender .glamsterdam tx
  -- A call to the other queue and a rejected call both leave the count unchanged.
  if tx.to = some k.contract.entry.address ∧ k.accepts prior.store tx.data tx.value then
    return { store := afterAdd k.width (k.words sender tx.data) prior.store
             added := prior.added ++ [(sender, tx.data)] }
  else
    return prior

/-- Compute the additions from the initial storage and the signed transactions alone. -/
def Kind.submissions (k : Kind) (store : U256 → U256) (txs : List Transaction) :
    Except TransactionError Submissions :=
  txs.foldlM k.submit { store, added := [] }

/-- The input conditions for one direct submission at the current count and tail. -/
structure Input (k : Kind) (store : U256 → U256) (sender : Address) (tx : Transaction)
    (steps : Nat) : Prop where
  /-- The transaction calls this contract directly. -/
  target : tx.to = some k.contract.entry.address
  /-- No authorization changes code before the call. -/
  auths : tx.authorizations = []
  /-- The sender takes the user branch. -/
  caller : sender ≠ SYSTEM_ADDRESS
  /-- The deposit or exit input has the expected size. -/
  size : tx.data.size = k.contract.inputSize
  /-- The fee loop fits unless the inhibitor bypasses it. -/
  fits : store 0 ≠ EXCESS_INHIBITOR → FeeFits MIN_REQUEST_FEE REQUEST_FEE_UPDATE_FRACTION
    (effectiveExcess k.contract.targetPerBlock store) steps
  /-- The execution gas alone suffices for the fee loop and writes. -/
  gas : k.addGas * storageGasScale .glamsterdam + 100 * steps ≤
    (allocateGas .glamsterdam tx (intrinsicGas .glamsterdam sender tx)).execution
  /-- Only an accepted request needs space for a record and one more count. -/
  room : k.accepts store tx.data tx.value = true →
    firstSlot k.width (store 3).toNat + k.width ≤ 2 ^ 256 ∧
    previousExcess (store 0) + (store 1).toNat + 1 < 2 ^ 256

/-! ## The system call -/

/-- A system call on the deployed contract, with bounds for its counters and live records. -/
structure Drain (k : Kind) {fork : Fork} (env : BlockEnvironment fork) (block : BlockState)
    (data : ByteArray) (out : SystemCallOutput) : Prop where
  /-- The call runs from Glamsterdam. -/
  active : .glamsterdam ≤ fork
  /-- The contract holds the specified code. -/
  installed : (TransactionState.ofBlock block).getAccountCode k.contract.entry.address =
    .ok k.contract.code
  /-- The pointers are in order, and the previous excess plus the count fits a word. -/
  bounded : Bounded (storageOf (.ofBlock block) k.contract.entry.address)
  /-- The live records fit in storage. -/
  slots : firstSlot k.width (storageOf (.ofBlock block) k.contract.entry.address 3).toNat ≤ 2 ^ 256
  /-- The input size fits a word. -/
  size : data.size < 2 ^ 256
  /-- The call with this input returns the output; a block sends empty input. -/
  ran : systemCall env block k.contract.entry.address data = .ok out

variable {env : BlockEnvironment fork} {block : BlockState} {data : ByteArray}
  {out : SystemCallOutput}

/-- The system call returns the oldest records, keeps the suffix and updates the fee counters. -/
theorem Drain.result
    -- The actual system call with its input.
    (call : Drain k env block data out) :
    -- Read the same address before and after the call.
    let r := storageOf (.ofBlock block) k.contract.entry.address
    let post := storageOf out.postState k.contract.entry.address
    let queue := queuedRecords k.contract.record r
    -- The call succeeds.
    out.error = none ∧
    -- Its bytes concatenate the prefix up to the cap.
    out.returnData = (queue.take k.contract.maxPerBlock).foldl (· ++ ·) ByteArray.empty ∧
    -- Exactly the remaining records stay live.
    queuedRecords k.contract.record post = queue.drop k.contract.maxPerBlock ∧
    -- The input sets, clears or updates the excess.
    post 0 = nextExcess k.contract.targetPerBlock data r ∧
    -- The count starts again at zero.
    post 1 = 0 := by
  have spec : ∃ result, systemCall env block k.contract.entry.address data = .ok result ∧
      result.error = none ∧ result.returnData = dequeued k.contract.maxPerBlock k.contract.record
        (storageOf (.ofBlock block) k.contract.entry.address) ∧
      WritesStorage k.contract.entry.address
        (afterSystemCall k.contract.maxPerBlock k.contract.targetPerBlock data
          (storageOf (.ofBlock block) k.contract.entry.address))
        (.ofBlock block) result.postState := by
    cases k
    · exact BuilderDeposits.systemCall_dequeue call.active call.installed call.bounded call.size
    · exact BuilderExits.systemCall_dequeue call.active call.installed call.bounded call.size
  -- Read the bytes and storage from the same output.
  obtain ⟨result, ran, ok, bytes, writes⟩ := spec
  cases Except.ok.inj (call.ran.symm.trans ran)
  dsimp only
  rw [funext writes.1, ← afterSystemCall_eq, bytes, dequeued_eq_take_queuedRecords]
  refine ⟨ok, rfl, ?_, rfl, rfl⟩
  apply queuedRecords_of_agree_afterHead _ (reads_record k) call.slots
  intro slot h0 h1
  simp only [setSlot, h0, h1, ite_false]

/-- Even a call that takes records inhibits submissions when its input is nonempty. -/
theorem Drain.inhibits (call : Drain k env block data out) (nonempty : data.size ≠ 0) :
    storageOf out.postState k.contract.entry.address 0 = EXCESS_INHIBITOR := by
  rw [call.result.2.2.2.1, nextExcess, ite_eq_left nonempty]

/-- The ordinary empty input clears a set inhibitor. -/
theorem Drain.clears (call : Drain k env block .empty out)
    (inhibit : storageOf (.ofBlock block) k.contract.entry.address 0 = EXCESS_INHIBITOR) :
    storageOf out.postState k.contract.entry.address 0 = 0 := by
  rw [call.result.2.2.2.1, nextExcess, ite_eq_right (by decide), ite_eq_left inhibit]

/-! ## Successive calls -/

/-- The calls in execution order, linked only by the storage of one builder contract.

The caller selects the submissions whose writes survive and rules out intervening writes. -/
inductive Run (k : Kind) :
    (U256 → U256) → List QueueEvent → List ByteArray → (U256 → U256) → Prop where
  | nil (r) : Run k r [] [] r
  | add {fork : Fork} {msg : Message fork} {state : TransactionState} {ss : Substate}
      {meter : StateGasMeter} {steps : Nat} {evm : Evm fork StateGasMeter} {events returns final}
      -- A surviving submission.
      (call : Submission k msg state ss meter steps evm)
      -- The value pays the counted fee and any stake.
      (paid : k.accepts (storageOf state msg.currentTarget) msg.calldata msg.value = true)
      -- The head has not passed the tail.
      (order : (storageOf state msg.currentTarget 2).toNat ≤
        (storageOf state msg.currentTarget 3).toNat)
      -- All slots of the new record fit.
      (slots : firstSlot k.width (storageOf state msg.currentTarget 3).toNat + k.width ≤ 2 ^ 256)
      -- The later calls start from the storage the frame leaves.
      (rest : Run k (storageOf evm.state msg.currentTarget) events returns final) :
      Run k (storageOf state msg.currentTarget)
        (.add msg.caller msg.calldata :: events) returns final
  | system {fork : Fork} {env : BlockEnvironment fork} {block : BlockState}
      {data : ByteArray} {out : SystemCallOutput} {events returns final}
      -- The call supplies both its returned bytes and the storage for later calls.
      (call : Drain k env block data out)
      (rest : Run k (storageOf out.postState k.contract.entry.address) events returns final) :
      Run k (storageOf (.ofBlock block) k.contract.entry.address)
        (.endBlock :: events) (out.returnData :: returns) final

/-- Every return and the final live queue follow the submissions in order, including duplicates. -/
theorem Run.fifo
    -- The storage at both ends, the surviving additions and drains, and the actual returns.
    {initial final : U256 → U256} {events : List QueueEvent} {returns : List ByteArray}
    -- The calls, chained by the storage each leaves.
    (run : Run k initial events returns final) :
    -- Each drain returns a prefix, leaving the suffix for later calls.
    (returns, queuedRecords k.contract.record final) =
      delivery k.contract.maxPerBlock k.encode
        (queuedRecords k.contract.record initial) events := by
  induction run with
  | nil => rfl
  | add call paid order slots _ ih =>
    rw [call.queued paid order slots] at ih
    exact ih
  | system call _ ih =>
    obtain ⟨_, bytes, suffix, _⟩ := call.result
    rw [suffix] at ih
    rw [delivery, ← ih, bytes]

end BuilderQueue

end EthLib.Execution.Blocks
