module

public import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderDeposits
public import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderExits
public import EthLib.Execution.Proofs.Blocks.SystemCall.QueueFifo

/-!
# FIFO delivery of builder deposits and exits

Follow surviving submissions and [system calls][queue] under the [state gas meter][gas].

[queue]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#request-queue-and-system-call
[gas]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#system-contracts-and-system-transactions
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base (Address Fork U256)
open EthLib.Execution.Evm EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState BlockState)
open RequestQueue SystemContract

namespace BuilderExits

/-- The record at the old tail holds the caller and the full key, even after a drain. -/
theorem record_afterAdd (caller : Address) {input : ByteArray} {read : U256 → U256}
    -- The key has 48 bytes.
    (hsize : input.size = 48)
    -- All three slots of the record fit.
    (hfit : firstSlot SLOTS_PER_REQUEST (read 3).toNat + SLOTS_PER_REQUEST ≤ 2 ^ 256) :
    -- Reading the new record gives the same bytes as the log.
    record (afterAdd SLOTS_PER_REQUEST (requestWords caller input) read) (read 3) =
      requestLog caller input := by
  have word (j : Nat) (hj : j < SLOTS_PER_REQUEST) :=
    afterAdd_word (width := SLOTS_PER_REQUEST) (words := requestWords caller input)
      (j := j) rfl hfit hj
  have h0 := word 0 (by decide)
  have h1 := word 1 (by decide)
  have h2 := word 2 (by decide)
  simp only [SLOTS_PER_REQUEST, BitVec.add_zero] at h0 h1 h2
  simp only [record, BitVec.mul_comm (3 : U256)]
  erw [h0, h1, h2]
  -- The last word contributes only its first 16 bytes.
  change (wordBytes caller.toU256).extract 12 32 ++ wordBytes (loadWord input 0 32) ++
    (wordBytes (loadWord input 32 32)).extract 0 16 = _
  rw [wordBytes_loadWord_eq_extract (by omega), extract_wordBytes_loadWord (by decide) (by omega),
    requestLog]
  have h := ByteArray.extract_zero_size (b := input)
  rw [hsize] at h
  simp [ByteArray.append_assoc, h]

end BuilderExits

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

/-- Both fees count earlier submissions in the block, and a deposit must also fund the stake. -/
def Kind.accepts : Kind → (U256 → U256) → ByteArray → U256 → Bool
  | .deposit => BuilderDeposits.accepts
  | .exit => fun r _ => BuilderExits.BUILDER_EXIT_REQUEST.pays r

/-- The system call reverses the deposit amount and prefixes an exit key with the caller. -/
def Kind.encode : Kind → Address → ByteArray → ByteArray
  | .deposit => fun _ input =>
    input.extract 0 80 ++ ⟨(input.extract 80 88).data.reverse⟩ ++ input.extract 88 184
  | .exit => requestLog

private def Kind.words : Kind → Address → ByteArray → List U256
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
  gas : (match k with | .deposit => 300000 | .exit => 200000) * storageGasScale fork +
    100 * steps ≤ meter.gasLeft
  /-- The gas held by the meter fits a word. -/
  gasFits : GasMeter.gasHeld meter < 2 ^ 256
  /-- The message bounds the gas held by the meter. -/
  held : GasMeter.gasHeld meter ≤ msg.gas
  /-- The frame starts with the actual meter, including any earlier state gas charges. -/
  ran : runFrame (step fork) (step_decreases fork) msg.gas (processRunner fork msg.gas)
    (startFrame msg state ss meter) held = .ok evm

private theorem Submission.result (call : Submission k msg state ss meter steps evm) :
    if k.accepts (storageOf state msg.currentTarget) msg.calldata msg.value then
      evm.error = none ∧ storageOf evm.state msg.currentTarget =
        afterAdd k.width (k.words msg.caller msg.calldata) (storageOf state msg.currentTarget)
    else evm.error = some .revert ∧
      storageOf evm.state msg.currentTarget = storageOf state msg.currentTarget := by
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
    exact ⟨result.1, funext result.2.2.1.1⟩
  · rw [ite_eq_right h]
    exact ⟨result.2.1, funext fun slot => (result.1.1 msg.currentTarget (by simp)).2.1 _⟩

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

/-- A paid submission appends one record and increments the count for the next fee. -/
theorem Submission.accepted
    -- The frame runs under the state gas meter.
    (call : Submission k msg state ss meter steps evm)
    -- The value covers the counted fee and any required stake.
    (paid : k.accepts (storageOf state msg.currentTarget) msg.calldata msg.value = true)
    -- The head has not passed the tail.
    (order : (storageOf state msg.currentTarget 2).toNat ≤
      (storageOf state msg.currentTarget 3).toNat)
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
      (storageOf state msg.currentTarget 1).toNat + 1 ∧
    -- All earlier records precede the new record.
    queuedRecords k.contract.record (storageOf evm.state msg.currentTarget) =
      queuedRecords k.contract.record (storageOf state msg.currentTarget) ++
        [k.encode msg.caller msg.calldata] := by
  have result := call.result
  rw [ite_eq_left paid] at result
  have len : (k.words msg.caller msg.calldata).length = k.width := by cases k <;> rfl
  obtain ⟨excess, counted⟩ := afterAdd_counters len slots
  rw [result.2, queuedRecords_afterAdd (reads_record k) (by cases k <;> decide) len order slots,
    fresh msg.caller call.size slots, counted, BitVec.toNat_add,
    show (1 : U256).toNat = 1 from rfl, Nat.mod_eq_of_lt count]
  exact ⟨result.1, excess, rfl, rfl⟩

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
  /-- The block sends empty input, but the contract also handles a nonempty input. -/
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
    -- The input controls inhibition.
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
  apply queuedRecords_afterHead_of_eq _ (reads_record k) call.slots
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
      -- A surviving submission that meets the payment rule.
      (call : Submission k msg state ss meter steps evm)
      (paid : k.accepts (storageOf state msg.currentTarget) msg.calldata msg.value = true)
      -- The pointers are in order, and the new record and count fit.
      (order : (storageOf state msg.currentTarget 2).toNat ≤
        (storageOf state msg.currentTarget 3).toNat)
      (slots : firstSlot k.width (storageOf state msg.currentTarget 3).toNat + k.width ≤ 2 ^ 256)
      (count : (storageOf state msg.currentTarget 1).toNat + 1 < 2 ^ 256)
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
    -- No other writes to this storage intervene.
    (run : Run k initial events returns final) :
    -- Each drain returns a prefix, leaving the suffix for later calls.
    (returns, queuedRecords k.contract.record final) =
      delivery k.contract.maxPerBlock k.encode
        (queuedRecords k.contract.record initial) events := by
  induction run with
  | nil => rfl
  | add call paid order slots count _ ih =>
    rw [(call.accepted paid order slots count).2.2.2] at ih
    exact ih
  | system call _ ih =>
    obtain ⟨_, bytes, suffix, _⟩ := call.result
    rw [suffix] at ih
    rw [delivery, ← ih, bytes]

end BuilderQueue

end EthLib.Execution.Blocks
