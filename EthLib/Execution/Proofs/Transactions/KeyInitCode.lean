module

public import EthLib.Execution.Proofs.Transactions.FrameKey
import EthLib.Base.Proofs.U256
import EthLib.Execution.Proofs.Evm.Call.MessageCall
import EthLib.Execution.Proofs.Evm.Logic.Callee
import EthLib.Execution.Proofs.Evm.Logic.Template
import EthLib.Execution.Proofs.Evm.Machine.Frame

/-!
# Init code for a keyed account

Each SSTORE writes one [key word][key] before [SETSELFDELEGATE][delegate] ends the frame.

The gas bound covers [cold writes][cold] and accounts for [state gas][state] separately.

[key]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#delegating-to-the-default-code
[delegate]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#setselfdelegate
[cold]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8038.md#sstore-pricing
[state]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8037.md#gas-accounting-for-sstore-opcode-level
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Execution.Evm EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions EthLib.Execution.State
open EthLib.Execution.Evm.Logic

namespace KeyInitCode

/-- Push a full word, including leading zeros. -/
def push32 (w : U256) : ByteArray := ByteArray.mk #[0x7f] ++ wordBytes w

/-- Write each slot in order and delegate to the default account. -/
def initWords : List (Bytes32 × U256) → ByteArray
  -- PUSH2 0x8141, SETSELFDELEGATE.
  | [] => ByteArray.mk #[0x61, 0x81, 0x41, 0xa7]
  -- PUSH32 value, PUSH32 slot, SSTORE.
  | (slot, value) :: rest =>
    push32 value ++ (push32 (U256.fromBeBytes slot) ++ (ByteArray.mk #[0x55] ++ initWords rest))

end KeyInitCode

open KeyInitCode

/-- Deterministic init code that writes the two or three packed words of EIP-8141. -/
def keyInitCode (verifier : Address) (key : ByteArray) : ByteArray :=
  initWords (keyWords verifier key)

/-- Sufficient execution gas for the init code and the hash of its pending indicator. -/
def keyInitExecutionGas (verifier : Address) (key : ByteArray) : Nat :=
  -- Each slot can cost two pushes, a cold access and a write.
  (2 * OPCODE_PUSH + COLD_STORAGE_ACCESS + STORAGE_WRITE) * (keyWords verifier key).length +
    -- The final push and SETSELFDELEGATE charge no write gas during creation.
    (OPCODE_PUSH + SETSELFDELEGATE_ACCESS_GAS +
      -- The code deposit hashes one word.
      OPCODE_KECCAK256_PER_WORD * wordCount DELEGATION_SIZE)

/-- The execution gas bound at the prices of Hegotá. -/
theorem keyInitExecutionGas_eq (verifier : Address) (key : ByteArray) :
    keyInitExecutionGas verifier key = 12106 * (keyWords verifier key).length + 109 := rfl

/-- State gas for the SSTORE instructions alone, with no charge for a word of zeros. -/
def keyInitStateGas (verifier : Address) (key : ByteArray) : Nat :=
  ((keyWords verifier key).map fun p => sstoreStateGas .hegota 0 0 p.2).sum

private theorem size_push32 (w : U256) : (push32 w).size = 33 := by
  rw [push32, ByteArray.size_append, size_wordBytes]
  rfl

/-- Each write takes 67 bytes and the final delegation takes four. -/
theorem size_keyInitCode (verifier : Address) (key : ByteArray) :
    (keyInitCode verifier key).size = 67 * (keyWords verifier key).length + 4 := by
  unfold keyInitCode
  induction keyWords verifier key with
  | nil => rfl
  | cons pair _ ih =>
    rcases pair with ⟨slot, value⟩
    simp only [initWords, ByteArray.size_append, size_push32, ih, List.length_cons]
    have : (ByteArray.mk #[0x55]).size = 1 := rfl
    omega

/-- The frame still runs the original message and is ready for the instruction at `pc`. -/
private structure AtInit (msg : Message .hegota) (pc : Nat) (stack : List U256)
    (e : Evm .hegota FrameGasMeter) : Prop where
  code : e.code = msg.code
  message : e.message = msg
  counter : e.pc = pc
  words : e.stack.val = stack
  running : e.running = true
  error : e.error = none

variable {msg : Message .hegota} {pc : Nat} {stack : List U256} {e : Evm .hegota FrameGasMeter}

/-- A nonzero-width push changes the stack, the counter and the execution gas left. -/
private structure AfterPush (msg : Message .hegota) (pc : Nat) (stack : List U256)
    (e next : Evm .hegota FrameGasMeter) : Prop where
  start : AtInit msg pc stack next
  gas : next.gas.gasLeft = e.gas.gasLeft - 3
  pool : next.gas.pool = e.gas.pool
  state : next.state = e.state
  substate : next.substate = e.substate

/-- A push in the init code pays the very low gas price and preserves the state. -/
private theorem pushStep {n : Fin 33} {byte : UInt8} {word : U256}
    -- The frame is ready to execute the push.
    (start : AtInit msg pc stack e)
    -- The stack has room for another word.
    (room : stack.length < STACK_LIMIT)
    -- The counter lies inside the code.
    (lt : pc < msg.code.size)
    -- The next byte is the given opcode.
    (op : msg.code[pc] = byte)
    -- The opcode pushes an n-byte word.
    (decode : Op.ofByte .hegota byte = some (.push n))
    -- PUSH0 would charge a different price.
    (pos : n.val ≠ 0)
    -- The immediate bytes give this word.
    (data : pushData msg.code pc n = word)
    -- There is enough execution gas for the push.
    (gas : 3 ≤ e.gas.gasLeft) :
    -- The interpreter takes one step.
    ∃ next, Step .hegota e next ∧
      -- The frame advances past the immediate bytes with the word on the stack.
      AfterPush msg (pc + (1 + n.val)) (word :: stack) e next := by
  have paid : GasMeter.charge e.gas OPCODE_PUSH =
      .ok { e.gas with gasLeft := e.gas.gasLeft - 3 } := by
    change (if e.gas.gasLeft < 3 then _ else _) = _
    rw [ite_eq_right (Nat.not_lt.mpr gas)]
    rfl
  have ran := pushN_of_length_lt (evm := e) (n := n) (by rw [start.words]; exact room)
  rw [ite_eq_right pos, paid] at ran
  refine ⟨_, Step.of_code start.running start.code start.counter lt op decode
    (instruction_push n) (fun _ => rfl) ran, ?_, rfl, rfl, rfl, rfl⟩
  exact ⟨start.code, start.message, by simp only [start.counter],
    by simp only [start.code, start.counter, start.words, data], start.running, start.error⟩

private theorem push32Step {word : U256}
    (start : AtInit msg pc stack e) (room : stack.length < STACK_LIMIT)
    (bytes : Holds msg.code pc (push32 word)) (gas : 3 ≤ e.gas.gasLeft) :
    ∃ next, Step .hegota e next ∧ AfterPush msg (pc + 33) (word :: stack) e next := by
  -- The 32 immediate bytes decode to the word, including any leading zeros.
  have first : 0 < (push32 word).size := by rw [size_push32]; decide
  refine pushStep (n := 32) (byte := 0x7f) start room (bytes.lt first)
    (bytes.getElem first) (by decide) (by decide) ?_ gas
  have read := bytes.pushData (i := 0) (k := 32) (by rw [size_push32]; decide)
  refine read.trans ?_
  simp [push32, wordBytes, List.take_of_length_le]
  exact U256.fromBeBytes_toBeBytes word

/-- Even a cold write to a fresh slot costs at most the access and one write. -/
private theorem slotCost_le (word : U256) (access : AccessKind) :
    sstoreCost .hegota 0 0 word access ≤ 12100 := by
  rw [sstoreCost_eq, ite_eq_left (by decide : Fork.hegota ≥ .glamsterdam)]
  split <;> split <;> decide

/-- An SSTORE warms its slot and keeps the approvals of the frame transaction. -/
private structure AfterStore (msg : Message .hegota) (pc : Nat) (slot : Bytes32) (value : U256)
    (written : TransactionState) (e next : Evm .hegota FrameGasMeter) : Prop where
  start : AtInit msg (pc + 1) [] next
  gas : e.gas.gasLeft - 12100 ≤ next.gas.gasLeft
  pool : next.gas.pool = e.gas.pool - sstoreStateGas .hegota 0 0 value
  state : next.state = written
  payer : next.substate.frame.payer = e.substate.frame.payer
  approved : next.substate.frame.senderApproved = e.substate.frame.senderApproved
  warm : next.substate.accessedStorageKeys.getD msg.currentTarget ∅ =
    (e.substate.accessedStorageKeys.getD msg.currentTarget ∅).insert slot

/-- An SSTORE to a fresh slot charges state gas only for a nonzero word. -/
private theorem storeStep {slot : Bytes32} {value : U256} {written : TransactionState}
    -- The slot lies above the word on the stack.
    (start : AtInit msg pc [U256.fromBeBytes slot, value] e)
    -- SSTORE follows the two pushes.
    (bytes : Holds msg.code pc (ByteArray.mk #[0x55]))
    -- The message permits writes.
    (nonstatic : msg.isStatic = false)
    -- The message runs outside a pure proof frame.
    (regular : msg.txEnv.pure = false)
    -- The original slot was zero.
    (orig : e.state.getStorageOriginal msg.currentTarget slot = 0)
    -- It still holds zero.
    (empty : e.state.getStorage msg.currentTarget slot = 0)
    -- Recording the read and then writing the slot gives this state.
    (stored : (e.state.recordStorageRead msg.currentTarget slot).setStorage msg.currentTarget
      slot value = .ok written)
    -- Even a cold write fits the budget.
    (gas : 12100 ≤ e.gas.gasLeft)
    -- A nonzero word can draw its state gas from the pool.
    (pool : sstoreStateGas .hegota 0 0 value ≤ e.gas.pool) :
    -- The interpreter takes one step.
    ∃ next, Step .hegota e next ∧
      -- The write warms the slot and leaves the stack empty.
      AfterStore msg pc slot value written e next := by
  have first : 0 < (ByteArray.mk #[0x55]).size := by decide
  suffices ∃ next, sstoreStep e = .ok next ∧ AfterStore msg pc slot value written e next by
    obtain ⟨next, ran, post⟩ := this
    exact ⟨next, Step.of_code (op := .sstore) start.running start.code start.counter
      (bytes.lt first) (bytes.getElem first) rfl rfl
      (by simp [start.message, regular]) ran, post⟩
  have stack : e.stack = ⟨[U256.fromBeBytes slot, value], by change 2 ≤ STACK_LIMIT; decide⟩ :=
    Subtype.ext start.words
  -- The budget also passes the EIP-2200 stipend check on a write of zero.
  have stipend : ¬ e.gas.gasLeft ≤ CALL_STIPEND := by
    change ¬ e.gas.gasLeft ≤ 2300
    omega
  have enough := slotCost_le value (AccessKind.of slot
    (e.substate.accessedStorageKeys.getD msg.currentTarget ∅))
  have paid := Nat.not_lt.mpr (Nat.le_trans enough gas)
  -- The current word is zero, so this write cannot clear a slot and refill state gas.
  have norefill : sstoreStateRefill .hegota 0 0 value = 0 := by
    simp [sstoreStateRefill_eq]
  have access : Fork.hegota ≥ .berlin := by decide
  simp only [sstoreStep, popWord, Stack.pop, stack, bind, Except.bind, pure, Except.pure,
    start.message, nonstatic, GasMeter.gasLeft, stipend, U256.toBeBytes_fromBeBytes,
    accessStorageKey, access, orig, empty, recordStorageRead, norefill,
    Bool.false_eq_true, and_false, ↓reduceIte]
  -- Charging state gas can record the frame that owns the slot.
  cases view : msg.txEnv.frame <;>
    simp only [view, refillSlotStateGas, FrameTxState.refillSlot_zero, ↓reduceIte,
      refillStateGas, GasMeter.refill, Nat.add_zero, chargeGas, GasMeter.charge, paid,
      Except.bind, chargeSlotStateGas, chargeStateGas, GasMeter.chargeState,
      FrameGasMeter.chargeState, Nat.not_lt.mpr pool, bind, pure, Except.pure]
  case' some =>
    by_cases fill : sstoreStateGas .hegota 0 0 value = 0
    all_goals first | rw [ite_eq_left fill] | rw [ite_eq_right fill]
  all_goals
    simp only [nonstatic, Bool.false_eq_true, ↓reduceIte, stored, Except.mapError,
      advance, keepReads, Except.ok.injEq, exists_eq_left', FrameTxState.setOwner]
    refine ⟨⟨start.code, rfl, ?_, rfl, start.running, start.error⟩,
      Nat.sub_le_sub_left enough _, rfl, rfl, rfl, rfl, ?_⟩
    · exact congrArg (· + 1) start.counter
    · exact Std.ExtTreeMap.getD_insert_self

/-- SETSELFDELEGATE in init code charges only the access and leaves the indicator pending. -/
private theorem delegateStep
    -- The default account is on the stack.
    (start : AtInit msg pc [0x8141] e)
    -- The counter lies inside the code.
    (lt : pc < msg.code.size)
    -- SETSELFDELEGATE is next.
    (byte : msg.code[pc] = 0xa7)
    -- The target is being created, so it may delegate from empty code.
    (creating : msg.creating = true)
    -- The message permits writes.
    (nonstatic : msg.isStatic = false)
    -- The message runs outside a pure proof frame.
    (regular : msg.txEnv.pure = false)
    -- The raw code of the new account is still empty.
    (empty : (e.state.getAccount msg.currentTarget).codeHash = EMPTY_CODE_HASH)
    -- Execution gas covers the access and the hash of the indicator.
    (gas : 106 ≤ e.gas.gasLeft) :
    -- The interpreter takes one step.
    ∃ after, Step .hegota e after ∧
      -- The instruction stops the frame.
      after.running = false ∧
      -- It keeps the creation message.
      after.message = msg ∧
      -- The stop succeeds.
      after.error = none ∧
      -- It returns no bytes.
      after.output = .empty ∧
      -- There is enough gas left to hash the indicator.
      6 ≤ after.gas.gasLeft ∧
      -- The pool is untouched.
      after.gas.pool = e.gas.pool ∧
      -- The substate is unchanged.
      after.substate = e.substate ∧
      -- The default indicator awaits deposit.
      after.state = selfDelegateState e.state msg.currentTarget DEFAULT_ACCOUNT := by
  have stack : e.stack = ⟨[0x8141], by decide⟩ := Subtype.ext start.words
  have pay : ¬ e.gas.gasLeft < SETSELFDELEGATE_ACCESS_GAS := by
    change ¬ e.gas.gasLeft < 100
    omega
  have code : e.state.getAccountCode msg.currentTarget = .ok .empty := by
    rw [TransactionState.getAccountCode, empty, TransactionState.getCode, ite_eq_left rfl]
  have nonzero : DEFAULT_ACCOUNT ≠ NULL_ADDRESS := by decide
  have delegate : toAddressMasked 0x8141 = DEFAULT_ACCOUNT := by decide
  have ran : setselfdelegateStep .hegota e = .ok { e with
      stack := .empty, running := false, output := .empty,
      gas := { e.gas with gasLeft := e.gas.gasLeft - SETSELFDELEGATE_ACCESS_GAS },
      state := selfDelegateState e.state msg.currentTarget DEFAULT_ACCOUNT } := by
    simp only [setselfdelegateStep, popWord, Stack.pop, stack, bind, Except.bind,
      chargeGas, GasMeter.charge, pure, Except.pure, start.message, nonstatic, creating,
      pay, Bool.false_eq_true, ↓reduceIte, code, Except.mapError, delegate, nonzero,
      Nat.not_lt_zero, Nat.sub_zero]
    rfl
  exact ⟨_, Step.of_code (op := .setselfdelegate) start.running start.code start.counter lt byte
    (by decide) rfl (by simp [start.message, regular]) ran, rfl, start.message,
    start.error, rfl, by change 6 ≤ e.gas.gasLeft - 100; omega, rfl, rfl, rfl⟩

/-- Distinct slots in newly created storage each pay state gas only for a nonzero word. -/
private theorem runInitWords {words : List (Bytes32 × U256)}
    -- The target is being created, so it may delegate from empty code.
    (creating : msg.creating = true)
    -- The message permits writes.
    (nonstatic : msg.isStatic = false)
    -- The message runs outside a pure proof frame.
    (regular : msg.txEnv.pure = false)
    -- The stack is empty at the start of the next group of instructions.
    (start : AtInit msg pc [] e)
    -- The code contains the remaining writes and the delegation.
    (bytes : Holds msg.code pc (initWords words))
    -- The target account exists, so it can receive storage writes.
    (present : (e.state.getAccountOptional msg.currentTarget).isSome = true)
    -- The target still has empty code.
    (empty : (e.state.getAccount msg.currentTarget).codeHash = EMPTY_CODE_HASH)
    -- Every remaining slot is zero in both the original and the current state.
    (fresh : ∀ p ∈ words, e.state.getStorageOriginal msg.currentTarget p.1 = 0 ∧
      e.state.getStorage msg.currentTarget p.1 = 0)
    -- No two writes use the same slot.
    (distinct : (words.map Prod.fst).Nodup)
    -- Execution gas covers the remaining instructions and the indicator hash.
    (gas : 12106 * words.length + 109 ≤ e.gas.gasLeft)
    -- The pool covers every write of a nonzero word.
    (pool : (words.map fun p => sstoreStateGas .hegota 0 0 p.2).sum ≤ e.gas.pool) :
    -- The interpreter reaches the end of the init code.
    ∃ final, Reaches (Step .hegota) e final ∧
      -- The frame stops.
      final.running = false ∧
      -- It keeps the original creation message.
      final.message = msg ∧
      -- The stop succeeds.
      final.error = none ∧
      -- There are no bytes to return as code.
      final.output = .empty ∧
      -- Execution gas still covers the hash.
      6 ≤ final.gas.gasLeft ∧
      -- The pool paid exactly the sum of the slot charges.
      final.gas.pool = e.gas.pool - (words.map fun p => sstoreStateGas .hegota 0 0 p.2).sum ∧
      -- The payer is unchanged.
      final.substate.frame.payer = e.substate.frame.payer ∧
      -- The sender approval is unchanged.
      final.substate.frame.senderApproved = e.substate.frame.senderApproved ∧
      -- The writes warm their slots and preserve earlier accesses.
      (∀ k, k ∈ words.map Prod.fst ∨ k ∈ e.substate.accessedStorageKeys.getD msg.currentTarget ∅ →
        k ∈ final.substate.accessedStorageKeys.getD msg.currentTarget ∅) ∧
      -- The writes finish before SETSELFDELEGATE runs.
      ∃ written : TransactionState,
        -- The instruction records the default indicator in the state after the writes.
        final.state = selfDelegateState written msg.currentTarget DEFAULT_ACCOUNT ∧
        -- The writes keep the target account.
        written.getAccountOptional msg.currentTarget =
          e.state.getAccountOptional msg.currentTarget ∧
        -- Each slot holds the word written there.
        (∀ p ∈ words, written.getStorage msg.currentTarget p.1 = p.2) ∧
        -- The other slots keep their values.
        ∀ k ∉ words.map Prod.fst, written.getStorage msg.currentTarget k =
          e.state.getStorage msg.currentTarget k := by
  induction words generalizing e pc with
  | nil =>
    -- The last two instructions use 3 and 100 gas, leaving the 6 for hashing the indicator.
    have first : 0 < (initWords []).size := by decide
    have last : 3 < (initWords []).size := by decide
    have data : pushData msg.code pc 2 = 0x8141 :=
      (bytes.pushData (i := 0) (k := 2) (by decide)).trans (by decide)
    have budget : 109 ≤ e.gas.gasLeft := gas
    obtain ⟨next, push, atNext, left, poolEq, state, sub⟩ :=
      pushStep (n := 2) (byte := 0x61) start (by decide) (bytes.lt first)
        (bytes.getElem first) (by decide) (by decide) data (by omega)
    obtain ⟨final, step, stopped, sent, err, out, enough, remaining, ss, delegated⟩ :=
      delegateStep atNext (bytes.lt last) (bytes.getElem last) creating nonstatic regular
        (by rwa [state]) (by omega)
    rw [state] at delegated
    exact ⟨final, .step push (.step step (.refl _)), stopped, sent, err, out, enough,
      by simp [remaining, poolEq], by rw [ss, sub], by rw [ss, sub], by simp [ss, sub], e.state,
      delegated, rfl, by simp, fun _ _ => rfl⟩
  | cons p rest ih =>
    rcases p with ⟨slot, value⟩
    rw [initWords] at bytes
    simp only [List.map_cons, List.nodup_cons] at distinct
    simp only [List.map_cons, List.sum_cons] at pool ⊢
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at gas
    -- The pushes leave the slot above the value.
    obtain ⟨a, pushValue, atA, gasA, poolA, stateA, ssA⟩ :=
      push32Step start (by decide) bytes.left (by omega)
    have tail := bytes.right
    rw [size_push32] at tail
    obtain ⟨b, pushSlot, atB, gasB, poolB, stateB, ssB⟩ :=
      push32Step atA (by change 1 < STACK_LIMIT; decide) tail.left (by omega)
    have body := tail.right
    rw [size_push32] at body
    -- The next slot still has its original zero value.
    obtain ⟨written, write⟩ := TransactionState.exists_setStorage
      (tx := e.state.recordStorageRead msg.currentTarget slot)
      (address := msg.currentTarget) slot value present
    obtain ⟨orig, current⟩ := fresh _ List.mem_cons_self
    obtain ⟨c, store, atC, gasC, poolC, stateC, payer, sender, warm⟩ :=
      storeStep (slot := slot) (written := written) atB body.left nonstatic regular
        (by rw [stateB, stateA]; exact orig) (by rw [stateB, stateA]; exact current)
        (by rwa [stateB, stateA]) (by omega) (by omega)
    have account : c.state.getAccountOptional msg.currentTarget =
        e.state.getAccountOptional msg.currentTarget := by
      rw [stateC, TransactionState.getAccountOptional_setStorage write]
      rfl
    have freshRest : ∀ q ∈ rest, c.state.getStorageOriginal msg.currentTarget q.1 = 0 ∧
        c.state.getStorage msg.currentTarget q.1 = 0 := by
      intro q member
      have ne : q.1 ≠ slot := fun eq => distinct.1 (List.mem_map.mpr ⟨q, member, eq⟩)
      rw [stateC, TransactionState.getStorageOriginal_setStorage write,
        TransactionState.getStorage_setStorage_of_ne write (.inr ne)]
      exact fresh q (List.mem_cons_of_mem _ member)
    -- Later writes can neither change this slot nor draw state gas from execution gas.
    obtain ⟨final, steps, stopped, sent, err, out, enough, remaining, paid, approved,
        accessed, result, delegated, unchanged, slots, kept⟩ :=
      ih atC body.right (by rwa [account])
        (by unfold TransactionState.getAccount at empty ⊢; rwa [account])
        freshRest distinct.2 (by omega) (by omega)
    refine ⟨final, .step pushValue (.step pushSlot (.step store steps)), stopped, sent,
      err, out, enough, by omega, by rw [paid, payer, ssB, ssA],
      by rw [approved, sender, ssB, ssA], ?_, result, delegated, unchanged.trans account, ?_, ?_⟩
    · intro k hk
      apply accessed
      rw [warm, ssB, ssA, Std.ExtTreeSet.mem_insert]
      simp only [List.mem_cons] at hk
      grind
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | mem
      · rw [kept slot distinct.1, stateC, TransactionState.getStorage_setStorage_self write]
      · exact slots q mem
    · intro k hk
      simp only [List.mem_cons, not_or] at hk
      rw [kept k hk.2, stateC, TransactionState.getStorage_setStorage_of_ne write (.inr hk.1)]
      rfl

/-- The creation message writes and warms each key slot, then leaves the indicator pending. -/
theorem processMessage_keyInitCode
    -- The creation message, its state before and after preparation, and its starting substate.
    {msg : Message .hegota} {state prepared : TransactionState} {substate : Substate}
    -- The verifier and key embedded in the init code.
    {verifier : Address} {key : ByteArray}
    -- The target has nonce zero and empty code before creation.
    (deploy : state.accountDeployable msg.currentTarget = true)
    -- Creation wipes the target's storage and raises its nonce.
    (prep : prepareCreation .hegota state msg.currentTarget = .ok prepared)
    -- The message runs the key initializer.
    (code : msg.code = keyInitCode verifier key)
    -- The target is being created, so it may delegate from empty code.
    (creating : msg.creating = true)
    -- The message permits writes.
    (nonstatic : msg.isStatic = false)
    -- The message runs outside a pure proof frame.
    (regular : msg.txEnv.pure = false)
    -- No ether moves before the run.
    (zero : msg.value = 0)
    -- No precompile or protocol verifier supplies the code.
    (noPre : msg.codeAddress = none)
    -- The execution budget covers cold writes and the hash of the indicator.
    (hgas : keyInitExecutionGas verifier key ≤ msg.gas)
    -- The state gas covers the slot writes, with no assumption about the deposit.
    (pool : keyInitStateGas verifier key ≤ msg.reservoir) :
    -- The message completes with the frame meter.
    ∃ final, processMessage (Meter := FrameGasMeter) .hegota msg prepared substate = .ok final ∧
      -- The final frame carries the creation message.
      final.val.message = msg ∧
      -- The init code succeeds.
      final.val.error = none ∧
      -- It returns no code, so creation can deposit the pending indicator.
      final.val.output = .empty ∧
      -- Hashing the indicator fits in the remaining execution gas.
      6 ≤ final.val.gas.gasLeft ∧
      -- The state gas left is the initial reservoir less the slot charges.
      final.val.gas.pool = msg.reservoir - keyInitStateGas verifier key ∧
      -- The payer is unchanged.
      final.val.substate.frame.payer = substate.frame.payer ∧
      -- The sender approval is unchanged.
      final.val.substate.frame.senderApproved = substate.frame.senderApproved ∧
      -- Every written slot is warm when the init code stops.
      (∀ p ∈ keyWords verifier key,
        final.val.substate.accessedStorageKeys[msg.currentTarget]?.any (·.contains p.1) = true) ∧
      -- The writes finish before SETSELFDELEGATE runs.
      ∃ written : TransactionState,
        -- The pending indicator delegates to the default account.
        final.val.state = selfDelegateState written msg.currentTarget DEFAULT_ACCOUNT ∧
        -- The new account exists.
        (written.getAccountOptional msg.currentTarget).isSome = true ∧
        -- It retains its balance, nonce and empty code hash until deposit.
        written.getAccount msg.currentTarget = prepared.getAccount msg.currentTarget ∧
        -- Its storage already holds the packed key.
        ∀ p ∈ keyWords verifier key, written.getStorage msg.currentTarget p.1 = p.2 := by
  rw [keyInitExecutionGas_eq] at hgas
  -- The raised nonce witnesses a present account even if its balance is zero.
  have hinc := incrementNonce_eq_of_prepareCreation (by decide) prep
  simp only [TransactionState.accountDeployable, Bool.and_eq_true, decide_eq_true_eq] at deploy
  have raised := nonce_prepareCreation (by decide) (by rw [deploy.1]; decide) prep
  have present : (prepared.getAccountOptional msg.currentTarget).isSome = true := by
    apply Option.isSome_iff_ne_none.mpr
    intro none
    rw [TransactionState.getAccount, none] at raised
    exact (by decide : ¬(1 : UInt64) ≤ 0) raised
  have empty : (prepared.getAccount msg.currentTarget).codeHash = EMPTY_CODE_HASH := by
    rw [(TransactionState.getAccount_incrementNonce hinc).1]
    exact deploy.2
  -- The wipe clears current storage and the creation mark clears the original view.
  have fresh : ∀ p ∈ keyWords verifier key, prepared.getStorageOriginal msg.currentTarget p.1 = 0 ∧
        prepared.getStorage msg.currentTarget p.1 = 0 := by
    intro p _
    rw [TransactionState.getStorageOriginal_modifyState hinc,
      TransactionState.getStorageOriginal_markAccountCreated, ite_eq_left rfl,
      TransactionState.getStorage_modifyState hinc,
      ite_eq_right (fun h => Option.isSome_iff_ne_none.mp present h.2)]
    exact ⟨rfl, TransactionState.getStorage_destroyStorage _ _ _⟩
  -- The third slot appears only when more than 43 key bytes are needed.
  have distinct : ((keyWords verifier key).map Prod.fst).Nodup := by
    unfold keyWords
    dsimp only
    split <;> simp only [List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
      List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, and_true]
    · exact ⟨⟨keySlot_ne_add_one, keySlot_ne_add_two⟩, keySlot_add_one_ne_add_two⟩
    · exact keySlot_ne_add_one
  -- Run from the meter that the message creates with its gas and reservoir.
  let initial := startFrame msg prepared substate
    (GasMeter.start (Meter := FrameGasMeter) msg.gas msg.reservoir)
  have bytes : Holds msg.code 0 (initWords (keyWords verifier key)) := by
    rw [code]
    exact holds_self _
  obtain ⟨final, reached, stopped, message, err, out, gas, reservoir, payer, sender,
      accessed, written, delegated, account, slots, -⟩ :=
    runInitWords (e := initial) creating nonstatic regular ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      bytes present empty fresh distinct hgas pool
  -- The final stop yields the result of the interpreter loop.
  have ran := runFrame_of_reaches (bound := msg.gas)
    (runChild := processRunner .hegota msg.gas) reached stopped (Nat.le_refl _)
  -- This message moves no value, invokes no precompile and triggers no rollback.
  have run : Subtype.val <$> processMessage (Meter := FrameGasMeter) .hegota msg prepared substate =
      .ok final := by
    have result := processMessage_map_val (message := msg) (state := prepared)
      (substate := substate) (meter := initial.gas) (held := Nat.le_refl _)
      (by simp [zero]) (by rw [noPre]; rfl) (by simp [precompileAddress, noPre]) ran
    simp only [Except.map, rollbackOnError, err, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte] at result
    exact result
  obtain ⟨ended, endedOk, rfl⟩ := Base.map_ok_iff.mp run
  refine ⟨ended, endedOk, message, err, out, gas, reservoir, payer, sender, ?_, written, delegated,
    by rw [account]; exact present, ?_, slots⟩
  · intro p hp
    have h := accessed p.1 (.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at h
    cases hs : ended.val.substate.accessedStorageKeys[msg.currentTarget]? <;>
      simp [hs, Std.ExtTreeSet.contains_iff_mem] at h ⊢
    exact h
  · rw [TransactionState.getAccount, account]
    rfl

end EthLib.Execution.Transactions
