module

public import EthLib.Execution.Proofs.Evm.Logic.Deposit
public import EthLib.Execution.Proofs.State.Frame
import EthLib.Execution.Proofs.Evm.Call.BlockState
import EthLib.Execution.Proofs.Evm.Call.MeterRules
import EthLib.Execution.Proofs.Evm.Call.RebaseMessage

/-!
# Proofs: CREATE and CREATE2 at Glamsterdam

[EIP-8037][accounts] charges the creator before the [EIP-150][cap] gas cap.

A failed deposit [restores the child's reservoir][halt] before the creator refills the charge.

The init code and the returned code must fit the [EIP-7954 limits][size].

[accounts]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-new-accounts
[size]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7954.md#specification
[cap]: https://eips.ethereum.org/EIPS/eip-150#specification
[halt]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-halts-and-reverts
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Address U256)
open EthLib.Execution.State (TransactionState MAX_NONCE)
open GasCosts

/-- A valid output that costs more than the meter can pay fails to deposit (EIP-2, item 3). -/
private theorem depositCode_of_short
    -- The snapshot precedes the creation and the frame ends the init code.
    {snapshot : TransactionState} {evm : Evm .glamsterdam StateGasMeter}
    -- The init code returns normally.
    (ok : evm.error = none)
    -- The first byte passes EIP-3541.
    (hprefix : evm.output[0]? ≠ some 0xef)
    -- The code fits the limit of EIP-7954.
    (fits : evm.output.size ≤ 65536)
    -- Execution gas falls short of the hash, or both pools then fall short of the state gas.
    (short : let hash := OPCODE_KECCAK256_PER_WORD * wordCount evm.output.size
             evm.gas.gasLeft < hash ∨
               evm.gas.reservoir + (evm.gas.gasLeft - hash) < evm.output.size * CPSB) :
    -- The charge runs out of gas.
    chargeCodeDeposit .glamsterdam evm.gas evm.output.size = .error .outOfGas ∧
    -- The deposit rolls back the state, exhausts the frame and clears its output.
    depositCode .glamsterdam snapshot evm = .ok { evm with
      state := evm.state.restoreTxState snapshot, gas := evm.gas.halt,
      output := .empty, error := some .outOfGas } := by
  -- A successful charge would cover both prices.
  have fault : chargeCodeDeposit .glamsterdam evm.gas evm.output.size = .error .outOfGas := by
    cases h : chargeCodeDeposit .glamsterdam evm.gas evm.output.size with
    | error e => rw [eq_outOfGas_of_chargeCodeDeposit h]
    | ok gas =>
      obtain ⟨paid, covered⟩ := (chargeCodeDeposit_ok_iff (Nat.le_refl _) _ _).mp ⟨gas, h⟩
      exact False.elim (short.elim (Nat.not_lt.mpr paid) (Nat.not_lt.mpr covered))
  refine ⟨fault, ?_⟩
  -- Neither a forbidden prefix nor excessive length masks the charge.
  have size : (maxCodeSize .glamsterdam).any (· < evm.output.size) = false := by
    change decide (65536 < evm.output.size) = false
    exact decide_eq_false (Nat.not_lt.mpr fits)
  simp [depositCode, ok, hprefix, size, fault, GasMeter.exhaust]
  rfl

/-- At an absent address, a failed deposit restores the account charge for CREATE and CREATE2. -/
theorem createStep_of_absent
    -- The caller, its creation scheme, the operands and the new address.
    {evm : Evm .glamsterdam StateGasMeter} {scheme : CreateScheme}
    {value start size : U256} {rest : List U256} {address : Address} {left : Nat}
    -- The stack holds the value, offset and size, then the salt for CREATE2 (EIP-1014).
    (stack : evm.stack.val = value :: start :: size :: (scheme.words ++ rest))
    -- A nonstatic frame may create an account.
    (writable : evm.message.isStatic = false)
    -- The init code fits the limit of EIP-7954.
    (init : size.toNat ≤ 131072)
    -- The creator can transfer the endowment.
    (funded : value ≤ (evm.state.getAccount evm.message.currentTarget).balance)
    -- The nonce can grow by one.
    (nonce : (evm.state.getAccount evm.message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth limit allows the child.
    (depth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The scheme computes the address from the creator and its nonce or the salt and init code.
    (target : scheme.address evm.message.currentTarget
      (evm.state.getAccount evm.message.currentTarget).nonce.toNat
      (memoryReadBytes (memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat) =
        .ok address)
    -- The address has no account.
    (absent : evm.state.getAccountOptional address = none)
    -- The execution price leaves `left` before the account charge (EIP-8038, CREATE/CREATE2).
    (price : evm.gas.gasLeft = CREATE_ACCESS + scheme.kind.hashCost size.toNat +
      initCodeCost size.toNat + (extendMemory evm.memory.size [(start, size)]).cost + left)
    -- Both pools together cover the new account.
    (covered : NEW_ACCOUNT_STATE_GAS ≤ evm.gas.reservoir + left) :
    -- Only the part beyond the reservoir reduces the gas subject to the cap.
    let spill := NEW_ACCOUNT_STATE_GAS - evm.gas.reservoir
    let grant := maxMessageCallGas (left - spill)
    -- The step sends the message and waits for the child.
    ∃ caller msg prepared,
      createStep scheme.kind evm = .ok (.child caller msg
        (resumeCreate .glamsterdam caller NEW_ACCOUNT_STATE_GAS address)) ∧
      -- The caller has popped the operands.
      caller.stack.val = rest ∧
      -- The caller pays the grant and passes the whole remaining reservoir to the child.
      caller.gas = { evm.gas with
        gasLeft := left - spill - grant,
        spill := evm.gas.spill + spill, reservoir := 0 } ∧
      -- The state at the snapshot includes the reads and the creator's nonce increment.
      ((evm.state.recordAccountRead evm.message.currentTarget).recordAccountRead
        address).incrementNonce .glamsterdam evm.message.currentTarget = .ok caller.state ∧
      -- The caller has warmed the address (EIP-2929).
      caller.substate = { evm.substate with
        accessedAddresses := evm.substate.accessedAddresses.insert address } ∧
      -- The child gets the capped grant and all remaining state gas.
      msg.gas = grant ∧
      msg.reservoir = evm.gas.reservoir - NEW_ACCOUNT_STATE_GAS ∧
      -- The message creates a contract at the computed address.
      msg.target = none ∧
      msg.currentTarget = address ∧
      -- It carries the endowment and has no code address.
      msg.value = value ∧
      msg.codeAddress = none ∧
      -- The init code comes from the specified range of memory.
      msg.code = memoryReadBytes (memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat ∧
      -- The creation prepares the account from that snapshot.
      prepareCreation .glamsterdam caller.state msg.currentTarget = .ok prepared ∧
      -- The reservoir or spill was empty on entry to the opcode.
      (evm.gas.Repaid → ∀ ran : { e : Evm .glamsterdam StateGasMeter //
          GasMeter.gasHeld e.gas ≤ msg.gas },
        -- The init code runs from the prepared state with this message's meter.
        processMessage .glamsterdam msg prepared caller.substate.child = .ok ran →
        -- It ends normally.
        ran.val.error = none →
        -- The output passes the prefix and size checks of EIP-3541 and EIP-7954.
        ran.val.output[0]? ≠ some 0xef → ran.val.output.size ≤ 65536 →
        -- The hash or the subsequent state charge costs more than the child can pay.
        let hash := OPCODE_KECCAK256_PER_WORD * wordCount ran.val.output.size
        (ran.val.gas.gasLeft < hash ∨
          ran.val.gas.reservoir + (ran.val.gas.gasLeft - hash) < ran.val.output.size * CPSB) →
        -- The deposit charge runs out of gas.
        chargeCodeDeposit .glamsterdam ran.val.gas ran.val.output.size = .error .outOfGas ∧
        -- The failed deposit ends this creation.
        ∃ ended after,
          processCreateMessage .glamsterdam msg caller.state caller.substate.child = .ok ended ∧
          depositCode .glamsterdam caller.state ran.val = .ok ended.val ∧
          -- The child rolls back to the snapshot, loses its execution gas and returns no bytes.
          ended.val = { ran.val with
            state := ran.val.state.restoreTxState caller.state,
            gas := ran.val.gas.halt, output := .empty, error := some .outOfGas } ∧
          -- The halt restores the reservoir that the child took on entry.
          ended.val.gas.reservoir = msg.reservoir ∧
          -- The creator resumes at the next instruction.
          resumeCreate .glamsterdam caller NEW_ACCOUNT_STATE_GAS address ended.val = .ok after ∧
          after.pc = evm.pc + 1 ∧
          -- The caller keeps its running flag and error.
          after.running = evm.running ∧
          after.error = evm.error ∧
          -- The result is zero and the return data is empty.
          after.stack.val = 0 :: rest ∧
          after.returnData = .empty ∧
          -- The caller loses only the execution price and the grant.
          after.gas = { evm.gas with gasLeft := left - grant } ∧
          -- The caller takes the rolled-back state, including the recorded reads.
          after.state = ended.val.state ∧
          -- Accounts, storage, transient storage and code agree with the snapshot.
          after.state.ReadsAs caller.state ∧
          -- The creator's nonce stays incremented.
          (after.state.getAccount evm.message.currentTarget).nonce.toNat =
            (evm.state.getAccount evm.message.currentTarget).nonce.toNat + 1 ∧
          -- The target stays warm, with no additions from the child.
          after.substate.accessedAddresses = evm.substate.accessedAddresses.insert address) := by
  let spill := NEW_ACCOUNT_STATE_GAS - evm.gas.reservoir
  let grant := maxMessageCallGas (left - spill)
  -- Absence gives both the state charge and the collision check.
  have dead : evm.state.isAccountAlive address = false := by
    simp only [TransactionState.isAccountAlive, absent]
  have cost : createNewAccountStateGas .glamsterdam evm.state address = NEW_ACCOUNT_STATE_GAS := by
    rw [createNewAccountStateGas_of_glamsterdam (Nat.le_refl _), dead]
    rfl
  have deploy : evm.state.accountDeployable address = true := by
    rw [TransactionState.accountDeployable_eq_true_iff, TransactionState.getAccount, absent]
    exact ⟨rfl, rfl⟩
  -- Pay the execution price, then draw only the shortfall from execution gas.
  let paid := { evm.gas with gasLeft := left }
  let staked := { paid with
    gasLeft := left - spill, spill := paid.spill + spill
    reservoir := paid.reservoir - NEW_ACCOUNT_STATE_GAS }
  have stake : GasMeter.chargeState paid
      (createNewAccountStateGas .glamsterdam evm.state address) = .ok staked := by
    rw [cost]
    exact StateGasMeter.chargeState_eq_ok_of_le covered
  -- The cap leaves one 64th, rounded down, in the caller.
  have limit : grant ≤ left - spill := maxMessageCallGas_le _
  have send : GasMeter.charge staked
      (createMessageGas .glamsterdam (GasMeter.gasLeft staked)) =
      .ok { staked with gasLeft := left - spill - grant } :=
    StateGasMeter.charge_eq_ok_iff.mpr ⟨limit, rfl⟩
  obtain ⟨caller, msg, step, -, -, -, pc, tail, -, gas, running, err, -, inc, warm, amount,
      reservoir, -, -, -, noTarget, dest, codeAddr, code, -, endowment, -⟩ :=
    createStep_sends (by decide) stack writable (by
      change decide (size.toNat ≤ 131072) = true
      exact decide_eq_true init) funded nonce depth target deploy (by
        apply StateGasMeter.charge_eq_ok_iff.mpr
        rw [price]
        exact ⟨Nat.le_add_right _ _, congrArg (fun n => { evm.gas with gasLeft := n })
          (Nat.add_sub_cancel_left _ _).symm⟩) stake send
  rw [cost] at step
  -- Raising the new account's nonce always succeeds.
  obtain ⟨prepared, prep⟩ : ∃ s, prepareCreation .glamsterdam caller.state msg.currentTarget =
      .ok s := by
    cases h : prepareCreation .glamsterdam caller.state msg.currentTarget with
    | ok s => exact ⟨s, rfl⟩
    | error _ => exact absurd h prepareCreation_ne_error
  refine ⟨caller, msg, prepared, step, tail, gas, inc, warm, amount, reservoir, noTarget, dest,
    endowment, codeAddr, code, prep, ?_⟩
  intro repaid ran run ok hprefix fits hash short
  obtain ⟨fault, deposit⟩ := depositCode_of_short (snapshot := caller.state) ok hprefix fits short
  -- The failed deposit returns a bounded frame, so the message runner can resume the caller.
  have held := Nat.le_trans (gasHeld_depositCode_le deposit) ran.property
  -- Popping the operands leaves room for the result.
  have room : caller.stack.val.length < STACK_LIMIT := by
    have bound := evm.stack.property
    rw [stack, List.length_cons, List.length_cons, List.length_cons, List.length_append] at bound
    rw [tail]
    omega
  -- The baseline stays fixed throughout the run of the init code.
  have baseline : ran.val.gas.baseline = msg.reservoir := StateGasMeter.processMessage_baseline run
  obtain ⟨after, resume, -, -, -, next, result, -, meter, live, error, -, state, substate, data⟩ :=
    resumeCreate_ok (child := { ran.val with
      state := ran.val.state.restoreTxState caller.state, gas := ran.val.gas.halt,
      output := .empty, error := some .outOfGas })
      (newAccount := NEW_ACCOUNT_STATE_GAS) (address := address) room
  refine ⟨fault, ⟨_, held⟩, after,
    processCreateMessage_eq_ok_iff.mpr ⟨prepared, ran, prep, run, deposit⟩,
    deposit, rfl, baseline, resume, next.trans (by rw [pc]), live.trans running, error.trans err,
    result.trans (by rw [tail]; rfl), data, ?_, state, ?_⟩
  · -- The halt restores the entry reservoir and consumes all the child's execution gas.
    have returned : ran.val.gas.baseline = evm.gas.reservoir - NEW_ACCOUNT_STATE_GAS :=
      baseline.trans reservoir
    -- Move the grant before the state charge so its refill cancels the charge in the same pools.
    have still : NEW_ACCOUNT_STATE_GAS ≤ evm.gas.reservoir + (left - grant) := by
      unfold spill at limit
      omega
    have restore := StateGasMeter.refill_chargeState
      (meter := { evm.gas with gasLeft := left - grant }) repaid
      (StateGasMeter.chargeState_eq_ok_of_le still)
    rw [meter, gas]
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false, GasMeter.refill, GasMeter.absorb,
      GasMeter.drain, StateGasMeter.drain, StateGasMeter.absorb, StateGasMeter.halt_eq, returned,
      Nat.add_zero, Nat.zero_add, staked, paid]
    rw [Nat.sub_right_comm left spill grant]
    exact restore
  -- Preparation and execution keep the block state that the snapshot reads from.
  have reads : after.state.ReadsAs caller.state := by
    rw [state]
    exact TransactionState.readsAs_restoreTxState
      ((blockState_processMessage run).trans (blockState_prepareCreation prep))
  refine ⟨reads, ?_, ?_⟩
  · rw [reads.1.getAccount_eq (by simp)]
    exact TransactionState.nonce_incrementNonce
      (tx := (evm.state.recordAccountRead evm.message.currentTarget).recordAccountRead address)
      nonce inc
  · rw [substate]
    exact congrArg Substate.accessedAddresses warm

end EthLib.Execution.Evm.Logic
