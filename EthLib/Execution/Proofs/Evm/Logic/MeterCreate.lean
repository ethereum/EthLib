module

public import EthLib.Execution.Proofs.Evm.Logic.Deposit
import EthLib.Execution.Proofs.Evm.Call.Halts
import EthLib.Execution.Proofs.Evm.Call.StateGasRestore

/-!
# Proofs: CREATE and CREATE2 under the state gas meter

From Glamsterdam, [EIP-8037][accounts] charges a new account before the [EIP-150][cap] gas cap.

After the [price][price] and first checks, the [destination read][reads] precedes the charge.

A child that halts [restores its reservoir][halt] before the creator refills that charge.

[reads]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
[price]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8038.md#parameters
[accounts]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-new-accounts
[cap]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-150.md#specification
[halt]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-halts-and-reverts
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Address Fork U256)
open EthLib.Execution.State (MAX_NONCE)
open GasCosts

variable {fork : Fork}

/-- Under the state gas meter, a creation short of its execution price fails. -/
theorem createStep_eq_error_of_gasLeft_lt
    -- From Glamsterdam, the base price is the account access of EIP-8038.
    (hf : .glamsterdam ≤ fork)
    -- The frame and the operands, including the salt for CREATE2.
    {evm : Evm fork StateGasMeter} {scheme : CreateScheme}
    {value start size : U256} {rest : List U256}
    -- The stack holds every operand.
    (stack : evm.stack.val = value :: start :: size :: (scheme.words ++ rest))
    -- Execution gas alone falls short of the access, hash, init code and memory growth.
    (short : evm.gas.gasLeft < CREATE_ACCESS + scheme.kind.hashCost size.toNat +
      initCodeCost size.toNat + (extendMemory evm.memory.size [(start, size)]).cost) :
    -- A static frame fails before the charge.
    createStep scheme.kind evm =
      .error (if evm.message.isStatic then .writeInStaticContext else .outOfGas) := by
  obtain ⟨_, -, -, step⟩ := createStep_of_stack stack
  have shapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) hf
  have failed : GasMeter.charge evm.gas (createBaseCost fork + scheme.kind.hashCost size.toNat +
      (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      (extendMemory evm.memory.size [(start, size)]).cost) = .error .outOfGas := by
    rw [createBaseCost_of_glamsterdam hf, ite_eq_left shapella]
    exact StateGasMeter.charge_eq_error_iff.mpr ⟨short, rfl⟩
  rw [step]
  cases evm.message.isStatic <;>
    simp [hf, chargeGasAndMemory, chargeGas, failed, bind, Except.bind]

/-- The execution price leaves the meter with the same reservoir and spill. -/
private theorem charge_create
    -- The fork prices the access and the init code.
    (hf : .glamsterdam ≤ fork)
    -- The meter, the price of the hash and memory growth, the code size and the gas left.
    {gas : StateGasMeter} {hash growth size left : Nat}
    -- The initial execution gas covers all four terms.
    (price : gas.gasLeft = CREATE_ACCESS + hash + initCodeCost size + growth + left) :
    -- The meter pays the price of this fork.
    GasMeter.charge gas (createBaseCost fork + hash +
      (if fork ≥ .shapella then initCodeCost size else 0) + growth) =
        .ok { gas with gasLeft := left } := by
  have shapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) hf
  apply StateGasMeter.charge_eq_ok_iff.mpr
  rw [createBaseCost_of_glamsterdam hf, ite_eq_left shapella, price]
  exact ⟨Nat.le_add_right _ _, congrArg (fun n => { gas with gasLeft := n })
    (Nat.add_sub_cancel_left _ _).symm⟩

/-- A failed balance, nonce or depth check pushes zero and adds only the creator read. -/
theorem createStep_skip_of_preflight
    -- From Glamsterdam the base price is the account access and init code may reach 131072 bytes.
    (hf : .glamsterdam ≤ fork)
    -- The frame, the operands and the execution gas left after the price.
    {evm : Evm fork StateGasMeter} {scheme : CreateScheme}
    {value start size : U256} {rest : List U256} {left : Nat}
    -- CREATE2 takes a salt after the value, offset and size.
    (stack : evm.stack.val = value :: start :: size :: (scheme.words ++ rest))
    -- The frame may write.
    (writable : evm.message.isStatic = false)
    -- The init code fits the limit of EIP-7954.
    (init : size.toNat ≤ 131072)
    -- Execution gas covers the access, hash, init code and memory growth.
    (price : evm.gas.gasLeft = CREATE_ACCESS + scheme.kind.hashCost size.toNat +
      initCodeCost size.toNat + (extendMemory evm.memory.size [(start, size)]).cost + left)
    -- The balance is too low, the nonce is maximal or another frame would exceed the depth limit.
    (skip : (evm.state.getAccount evm.message.currentTarget).balance < value ∨
      (evm.state.getAccount evm.message.currentTarget).nonce = MAX_NONCE ∨
      STACK_DEPTH_LIMIT < evm.message.depth + 1) :
    -- The creator advances without a child.
    ∃ after, createStep scheme.kind evm = .ok (.next after) ∧
      -- The code, its jump destinations, the message and the output stay.
      after.code = evm.code ∧
      after.validJumpDestinations = evm.validJumpDestinations ∧
      after.message = evm.message ∧
      after.output = evm.output ∧
      after.pc = evm.pc + 1 ∧
      after.running = evm.running ∧
      after.error = evm.error ∧
      -- Zero replaces the operands and the return data is empty.
      after.stack.val = 0 :: rest ∧
      after.returnData = .empty ∧
      -- The price pays for the growth of memory and there is no state charge.
      after.memory = memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy ∧
      after.gas = { evm.gas with gasLeft := left } ∧
      -- The creator read is the only change to the state and no address becomes warm.
      after.state = evm.state.recordAccountRead evm.message.currentTarget ∧
      after.substate = evm.substate := by
  obtain ⟨tail, words, room, step⟩ := createStep_of_stack stack
  subst rest
  have bound := Nat.le_trans (size_memoryReadBytes_le (memoryExtend evm.memory
    (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat) init
  rw [step]
  simp [writable, bind, Except.bind, pure, Except.pure, chargeGasAndMemory, chargeGas,
    charge_create hf price, genericCreate, genericCreateUsing, maxInitCodeSize, hf,
    Nat.not_lt.mpr bound, launchCreateUsing, recordAccountRead, skip, skipCall, pushWord,
    Stack.push, Nat.ne_of_lt room, advance, Functor.map, Except.map]
  rfl

/-- A creation short of the account charge halts with both reads and the original nonce. -/
theorem createStep_halts_of_newAccount
    -- From Glamsterdam a new account costs state gas.
    (hf : .glamsterdam ≤ fork)
    -- The frame, the scheme, the operands, the new address and the gas left after the price.
    {evm : Evm fork StateGasMeter} {scheme : CreateScheme}
    {value start size : U256} {rest : List U256} {address : Address} {left : Nat}
    -- CREATE2 takes a salt after the value, offset and size.
    (stack : evm.stack.val = value :: start :: size :: (scheme.words ++ rest))
    -- The frame may write.
    (writable : evm.message.isStatic = false)
    -- The init code fits the limit of EIP-7954.
    (init : size.toNat ≤ 131072)
    -- The creator can transfer the endowment.
    (funded : value ≤ (evm.state.getAccount evm.message.currentTarget).balance)
    -- The nonce can grow by one.
    (nonce : (evm.state.getAccount evm.message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth limit allows the child.
    (depth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The scheme derives the address before the nonce changes.
    (derived : scheme.address evm.message.currentTarget
      (evm.state.getAccount evm.message.currentTarget).nonce.toNat
      (memoryReadBytes (memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat) =
        .ok address)
    -- A dead address incurs the account charge.
    (dead : evm.state.isAccountAlive address = false)
    -- Execution gas covers the access, hash, init code and memory growth.
    (price : evm.gas.gasLeft = CREATE_ACCESS + scheme.kind.hashCost size.toNat +
      initCodeCost size.toNat + (extendMemory evm.memory.size [(start, size)]).cost + left)
    -- The reservoir and the remaining execution gas together cannot pay for a new account.
    (short : evm.gas.reservoir + left < NEW_ACCOUNT_STATE_GAS) :
    -- The creator halts at the instruction without launching a child.
    ∃ after, createStep scheme.kind evm = .ok (.next after) ∧
      -- The code, its jump destinations and the message stay.
      after.code = evm.code ∧
      after.validJumpDestinations = evm.validJumpDestinations ∧
      after.message = evm.message ∧
      after.pc = evm.pc ∧
      after.running = false ∧
      after.error = some .outOfGas ∧
      -- The operands are gone, memory has grown and the return data is empty.
      after.stack.val = rest ∧
      after.memory = memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy ∧
      after.returnData = .empty ∧
      -- The halt consumes execution gas, restores the baseline and clears the output.
      after.gas = evm.gas.halt ∧
      after.output = .empty ∧
      -- The only state changes are the two reads, before the nonce increment.
      after.state = (evm.state.recordAccountRead evm.message.currentTarget).recordAccountRead
        address ∧
      -- The destination is warm in the halted frame.
      after.substate = { evm.substate with
        accessedAddresses := evm.substate.accessedAddresses.insert address } := by
  obtain ⟨tail, words, -, step⟩ := createStep_of_stack stack
  subst rest
  have bound := Nat.le_trans (size_memoryReadBytes_le (memoryExtend evm.memory
    (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat) init
  have berlin : Fork.berlin ≤ fork := Nat.le_trans (by decide) hf
  -- The two reads leave the destination dead, so the charge fails before the gas cap.
  have failed : GasMeter.chargeState { evm.gas with gasLeft := left }
      NEW_ACCOUNT_STATE_GAS = .error .outOfGas :=
    StateGasMeter.chargeState_eq_error_iff.mpr ⟨short, rfl⟩
  rw [step]
  simp [writable, bind, Except.bind, pure, Except.pure, chargeGasAndMemory, chargeGas,
    charge_create hf price, genericCreate, genericCreateUsing, maxInitCodeSize, hf,
    Nat.not_lt.mpr bound, launchCreateUsing, recordAccountRead, BitVec.not_lt.mpr funded, nonce,
    Nat.not_lt.mpr depth, derived, accessAddress, berlin, keepReads, chargeStateGas,
    createNewAccountStateGas_of_glamsterdam hf, dead, failed, EvmError.aborts, exceptionalHalt]
  rfl

/-- From Glamsterdam, CREATE and CREATE2 charge the account before the cap, and refill it on a halt.

The address may hold a balance: an existing account takes no account charge. -/
theorem createStep_of_deployable
    -- From Glamsterdam, a creation pays the state gas of a new account before the cap.
    (hf : .glamsterdam ≤ fork)
    -- The caller, its creation scheme, the operands and the new address.
    {evm : Evm fork StateGasMeter} {scheme : CreateScheme}
    {value start size : U256} {rest : List U256} {address : Address} {left charge : Nat}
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
    -- The scheme derives the address from the creator and its nonce, or the salt and init code.
    (derived : scheme.address evm.message.currentTarget
      (evm.state.getAccount evm.message.currentTarget).nonce.toNat
      (memoryReadBytes (memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat) =
        .ok address)
    -- The address holds no code and a zero nonce, as EIP-684 asks.
    (deploy : evm.state.accountDeployable address = true)
    -- A dead address costs 183600 state gas and an existing account none (EIP-8037).
    (charged : charge = if evm.state.isAccountAlive address then 0 else NEW_ACCOUNT_STATE_GAS)
    -- The execution price leaves `left` (EIP-8038, EIP-1014, EIP-3860 and memory growth).
    (price : evm.gas.gasLeft = CREATE_ACCESS + scheme.kind.hashCost size.toNat +
      initCodeCost size.toNat + (extendMemory evm.memory.size [(start, size)]).cost + left)
    -- Both pools together cover the account charge.
    (covered : charge ≤ evm.gas.reservoir + left) :
    -- Only the part beyond the reservoir reduces the gas subject to the cap.
    let spill := charge - evm.gas.reservoir
    let grant := maxMessageCallGas (left - spill)
    -- The step sends the message and waits for the child.
    ∃ caller msg,
      createStep scheme.kind evm = .ok (.child caller msg
        (resumeCreate fork caller charge address)) ∧
      -- The caller has popped the operands.
      caller.stack.val = rest ∧
      -- The caller pays the grant and passes the whole remaining reservoir to the child.
      caller.gas = { evm.gas with
        gasLeft := left - spill - grant,
        spill := evm.gas.spill + spill, reservoir := 0 } ∧
      -- The state at the snapshot includes the reads and the creator's nonce increment.
      ((evm.state.recordAccountRead evm.message.currentTarget).recordAccountRead
        address).incrementNonce fork evm.message.currentTarget = .ok caller.state ∧
      -- The caller has warmed the address (EIP-2929).
      caller.substate = { evm.substate with
        accessedAddresses := evm.substate.accessedAddresses.insert address } ∧
      -- The child gets the capped grant and all remaining state gas.
      msg.gas = grant ∧
      msg.reservoir = evm.gas.reservoir - charge ∧
      -- The message creates a contract at the computed address.
      msg.target = none ∧
      msg.currentTarget = address ∧
      -- It carries the endowment and has no code address.
      msg.value = value ∧
      msg.codeAddress = none ∧
      -- The init code comes from the specified range of memory.
      msg.code = memoryReadBytes (memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat ∧
      -- The reservoir or spill was empty on entry to the opcode.
      (evm.gas.Repaid → ∀ ended e,
        -- The creation, a failed code deposit included, halts with an error other than REVERT.
        processCreateMessage fork msg caller.state caller.substate.child = .ok ended →
        ended.val.error = some e → e ≠ .revert →
        -- The creator resumes at the next instruction.
        ∃ after, resumeCreate fork caller charge address ended.val = .ok after ∧
          after.pc = evm.pc + 1 ∧
          -- The caller keeps its running flag and error.
          after.running = evm.running ∧
          after.error = evm.error ∧
          -- The result is zero, memory covers the init code and the return data is empty.
          after.stack.val = 0 :: rest ∧
          after.memory = memoryExtend evm.memory
            (extendMemory evm.memory.size [(start, size)]).expandBy ∧
          after.returnData = .empty ∧
          -- The caller loses only the execution price and the grant.
          after.gas = { evm.gas with gasLeft := left - grant } ∧
          -- The caller takes the rolled-back state of the creation.
          after.state = ended.val.state ∧
          -- The substate keeps only the warm address, with no additions from the child.
          after.substate = { evm.substate with
            accessedAddresses := evm.substate.accessedAddresses.insert address }) := by
  let spill := charge - evm.gas.reservoir
  let grant := maxMessageCallGas (left - spill)
  have cost : createNewAccountStateGas fork evm.state address = charge := by
    rw [createNewAccountStateGas_of_glamsterdam hf, charged]
  -- Pay the execution price, then draw only the shortfall from execution gas.
  let paid := { evm.gas with gasLeft := left }
  let staked := { paid with
    gasLeft := left - spill, spill := paid.spill + spill
    reservoir := paid.reservoir - charge }
  have stake : GasMeter.chargeState paid (createNewAccountStateGas fork evm.state address) =
      .ok staked := by
    rw [cost]
    exact StateGasMeter.chargeState_eq_ok_of_le covered
  -- The cap leaves one 64th, rounded down, in the caller.
  have limit : grant ≤ left - spill := maxMessageCallGas_le _
  have tw : Fork.tangerineWhistle ≤ fork := Nat.le_trans (by decide) hf
  have send : GasMeter.charge staked (createMessageGas fork (GasMeter.gasLeft staked)) =
      .ok { staked with gasLeft := left - spill - grant } := by
    rw [createMessageGas_of_tangerineWhistle tw]
    exact StateGasMeter.charge_eq_ok_iff.mpr ⟨limit, rfl⟩
  obtain ⟨caller, msg, step, -, -, -, pc, tail, memory, gas, running, err, -, inc, warm, amount,
      reservoir, -, -, -, noTarget, dest, codeAddr, code, -, endowment, -⟩ :=
    createStep_sends (Nat.le_trans (by decide) hf) stack writable
      (by simp [maxInitCodeSize, hf, init]) funded nonce depth derived deploy
      (charge_create hf price) stake send
  rw [cost] at step
  refine ⟨caller, msg, step, tail, gas, inc, warm,
    amount.trans (createMessageGas_of_tangerineWhistle tw _), reservoir, noTarget, dest,
    endowment, codeAddr, code, ?_⟩
  intro repaid ended e run halted notRevert
  -- Popping the operands leaves room for the result.
  have room : caller.stack.val.length < STACK_LIMIT := by
    have bound := evm.stack.property
    rw [stack, List.length_cons, List.length_cons, List.length_cons, List.length_append] at bound
    rw [tail]
    omega
  have failed : ended.val.error.isNone = false := by simp [halted]
  -- A halt exhausts the child's execution gas and restores its entry reservoir.
  obtain ⟨_, exhausted⟩ := gas_processCreateMessage_of_halt run halted notRevert
  have zero : ended.val.gas.gasLeft = 0 := by rw [exhausted]; rfl
  obtain ⟨restored, back⟩ := StateGasMeter.processCreateMessage_of_error run (by simp [halted])
  change ended.val.gas.reservoir = msg.reservoir at back
  have empty := output_processCreateMessage_of_halt run halted notRevert
    (Nat.le_trans (by decide) hf)
  obtain ⟨after, resume, -, -, -, next, result, kept, meter, live, error, -, state, substate,
      data⟩ :=
    resumeCreate_ok (child := ended.val) (newAccount := charge) (address := address) room
  refine ⟨after, resume, next.trans (by rw [pc]), live.trans running, error.trans err,
    by rw [result, failed, tail]; rfl, kept.trans memory, by rw [data, failed, empty]; rfl, ?_,
    state.trans (by rw [incorporateChild_eq]), ?_⟩
  · -- Move the grant before the state charge so its refill cancels the charge in the same pools.
    have still : charge ≤ evm.gas.reservoir + (left - grant) := by
      unfold spill at limit
      omega
    have restore := StateGasMeter.refill_chargeState
      (meter := { evm.gas with gasLeft := left - grant }) repaid
      (StateGasMeter.chargeState_eq_ok_of_le still)
    rw [meter, failed, gas]
    simp only [Bool.false_eq_true, ite_false, GasMeter.refill, GasMeter.absorb, GasMeter.drain,
      StateGasMeter.drain, StateGasMeter.absorb, zero, restored, back,
      Nat.add_zero, Nat.zero_add, staked, paid]
    rw [reservoir, Nat.sub_right_comm left spill grant]
    exact restore
  · -- From Paris no account stays touched after a failure, so the substate is the caller's.
    have paris : ¬fork < .paris := Nat.not_lt.mpr (Nat.le_trans (by decide) hf)
    rw [substate, incorporateChild_eq, failed, ← warm]
    simp [touchedOnError, paris]

end EthLib.Execution.Evm.Logic
