module

public import EthLib.Execution.Proofs.Evm.Logic.Call
public import EthLib.Execution.Proofs.Evm.Call.Create

/-!
# Proofs: rules for CREATE and CREATE2

CREATE and CREATE2 send a message that runs init code from memory at a new address, or push 0.

The step that sends the message, and the resume of the creator, hold under any gas meter.

The other rules pay all gas from one counter; those that send a message hold from Berlin to BPO5.

Out of scope: the deposit, and a creation that goes on in a static frame (see `Logic/Static.lean`).

Sources: EIP-150, EIP-211, EIP-684, EIP-1014, EIP-2681, EIP-2929 and EIP-3860.

From Glamsterdam, the sources are also EIP-7928, EIP-8037 and EIP-8038.
-/

@[expose] public section

namespace EthLib.Execution.Evm.Logic

open EthLib.Base (Address Fork U256)
open EthLib.Execution.State (MAX_NONCE)
open GasCosts

variable {fork : Fork}

/-- A creation passes on no more than the gas left. -/
private theorem not_lt_createMessageGas (gas : Nat) : ¬gas < createMessageGas fork gas := by
  unfold createMessageGas
  split
  · exact Nat.not_lt.mpr (maxMessageCallGas_le gas)
  · exact Nat.lt_irrefl gas

/-- Init code not longer than a size within the limit is within the limit too. -/
private theorem maxInitCodeSize_any_lt_eq_false {size length : Nat}
    (hsize : (maxInitCodeSize fork).all (size ≤ ·)) (hlength : length ≤ size) :
    (maxInitCodeSize fork).any (· < length) = false := by
  revert hsize
  cases maxInitCodeSize fork <;> simp
  omega

/-- From Berlin, the step of CREATE or CREATE2 sends a message that runs init code, under any meter.

The frame pays the price in execution gas, then the state gas of a new account (EIP-8037).

It then pays the gas of the message, which takes its whole reservoir too. -/
theorem createStep_sends {Meter : Type} [GasMeter Meter]
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The scheme of the new address, and the frame, the operands and the new address.
    {scheme : CreateScheme}
    {evm : Evm fork Meter} {value start size : U256} {rest : List U256} {address : Address}
    -- The stack holds the value, the start and the size of the init code, and the salt of CREATE2.
    (hst : evm.stack.val =
      value :: start :: size :: (scheme.words ++ rest))
    -- The frame may change the state.
    (hstatic : evm.message.isStatic = false)
    -- The init code fits the bound of the fork, which exists from Shanghai (EIP-3860).
    (hinit : (maxInitCodeSize fork).all (size.toNat ≤ ·))
    -- The current account holds the value.
    (hbal : value ≤ (evm.state.getAccount evm.message.currentTarget).balance)
    -- Its nonce is not `2^64 - 1`.
    (hnonce : (evm.state.getAccount evm.message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The new address hashes the sender and its nonce, or for CREATE2 the sender, salt and code.
    (haddr : scheme.address evm.message.currentTarget
      (evm.state.getAccount evm.message.currentTarget).nonce.toNat
      (memoryReadBytes (memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat) =
        .ok address)
    -- The address must hold no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : evm.state.accountDeployable address = true)
    -- The meters after each charge of the creation.
    {paid staked sent : Meter}
    -- The meter pays the base price and the terms below in execution gas, which leaves `paid`.
    (hpaid : GasMeter.charge evm.gas (createBaseCost fork +
        -- CREATE2 also pays 6 gas a word to hash the init code, by EIP-1014.
        (scheme.kind.hashCost size.toNat) +
        -- From Shanghai, it also pays 2 gas a word of init code, by EIP-3860.
        (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      -- It also pays the growth of memory.
      (extendMemory evm.memory.size [(start, size)]).cost) = .ok paid)
    -- Then it pays the state gas of a new account at the address, which leaves `staked`.
    (hstaked : GasMeter.chargeState paid (createNewAccountStateGas fork evm.state address) =
      .ok staked)
    -- Then it pays the gas of the message from its gas left, which leaves `sent`.
    (hsent : GasMeter.charge staked (createMessageGas fork (GasMeter.gasLeft staked)) = .ok sent) :
    -- The step sends a message `msg` from a frame `caller`, which resumes as creator of `address`.
    --
    -- A failure of the message refills the state gas of the new account.
    ∃ caller msg,
      createStep scheme.kind evm = .ok (.child caller msg
        (resumeCreate fork caller (createNewAccountStateGas fork evm.state address) address)) ∧
      -- The code, its jump destinations and the message stay.
      caller.code = evm.code ∧ caller.validJumpDestinations = evm.validJumpDestinations ∧
      caller.message = evm.message ∧
      -- The counter stays at the opcode.
      caller.pc = evm.pc ∧
      -- The operands are popped.
      caller.stack.val = rest ∧
      -- Memory grows to cover the init code.
      caller.memory = memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy ∧
      -- The caller keeps the meter after the charges, with no reservoir.
      caller.gas = GasMeter.drain sent ∧
      -- The caller keeps its running flag, its error and its output.
      caller.running = evm.running ∧
      caller.error = evm.error ∧
      caller.output = evm.output ∧
      -- The state records the reads of both accounts, then the nonce of the current account grows.
      ((evm.state.recordAccountRead evm.message.currentTarget).recordAccountRead
        address).incrementNonce fork evm.message.currentTarget = .ok caller.state ∧
      -- It has accessed the new address, by EIP-2929.
      caller.substate = { evm.substate with
        accessedAddresses := evm.substate.accessedAddresses.insert address } ∧
      -- The caller passes on all but one 64th of its gas left after the charges, by EIP-150.
      msg.gas = createMessageGas fork (GasMeter.gasLeft staked) ∧
      -- The message takes the reservoir that the caller gives up.
      msg.reservoir = GasMeter.reservoir sent ∧
      -- It runs in the block and the transaction of the frame.
      msg.blockEnv = evm.message.blockEnv ∧ msg.txEnv = evm.message.txEnv ∧
      -- The message comes from the current account, and has no target, as a creation.
      msg.caller = evm.message.currentTarget ∧ msg.target = none ∧
      -- It runs at the new address, with no code address.
      msg.currentTarget = address ∧ msg.codeAddress = none ∧
      -- The init code is the range of memory that the operands name, once memory grows for it.
      msg.code = memoryReadBytes (memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat ∧
      -- The message has no data, carries the value, and moves it.
      msg.calldata = .empty ∧ msg.value = value ∧ msg.shouldTransferValue = true ∧
      -- It is one frame deeper, and is not static.
      msg.depth = evm.message.depth + 1 ∧ msg.isStatic = false ∧
      -- It runs the precompiles, and is no CALLCODE.
      msg.disablePrecompiles = false ∧ msg.isCallCode = false := by
  have hgd : ∀ (tx : State.TransactionState) (x y : Address),
      (tx.recordAccountRead x).accountDeployable y = tx.accountDeployable y := fun _ _ _ => rfl
  -- A read of an account leaves the state gas of a new account.
  have hna : ∀ (tx : State.TransactionState) (x : Address),
      createNewAccountStateGas fork (tx.recordAccountRead x) address =
        createNewAccountStateGas fork tx address := fun _ _ => rfl
  have hread := size_memoryReadBytes_le (memoryExtend evm.memory
    (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst hstatic hbal hnonce hdepth haddr hdeploy hpaid hstaked hread ⊢
  subst hst
  have hlim := maxInitCodeSize_any_lt_eq_false hinit hread
  obtain ⟨state', hinc⟩ := State.TransactionState.incrementNonce_isOk fork
    ((state.recordAccountRead message.currentTarget).recordAccountRead address)
    message.currentTarget
  cases scheme <;>
  simp only [CreateScheme.kind, CreateScheme.words, CreateKind.hashCost,
    Nat.add_zero, ge_iff_le,
    List.nil_append, List.cons_append] at haddr hpaid ⊢ <;>
  simp [createStep, createStepUsing, hstatic, popWord, Stack.pop,
    CreateKind.popScheme, CreateKind.hashCost,
    bind, Except.bind, pure,
    Except.pure, chargeGasAndMemory, chargeGas, hpaid,
    genericCreateUsing, hlim, launchCreateUsing, recordAccountRead, hgd,
    BitVec.not_lt.mpr hbal, hnonce,
    Nat.not_lt.mpr hdepth, haddr, accessAddress, hfork, keepReads,
    chargeStateGas, hna, hstaked, hsent, hdeploy, hinc, Except.mapError] <;>
  exact ⟨_, _, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The step of CREATE or CREATE2, by the scheme `scheme`, sends a message that runs init code. -/
theorem createStep_child
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam, so the creation pays 32000 and no state gas.
    (hglam : fork < .glamsterdam)
    -- The scheme of the new address, and the frame, the operands and the new address.
    {scheme : CreateScheme}
    {evm : Evm fork Nat} {value start size : U256} {rest : List U256} {address : Address}
    -- The stack holds the value, the start and the size of the init code, and the salt of CREATE2.
    (hst : evm.stack.val =
      value :: start :: size :: (scheme.words ++ rest))
    -- The frame may change the state.
    (hstatic : evm.message.isStatic = false)
    -- The init code fits the bound of the fork, which exists from Shanghai (EIP-3860).
    (hinit : (maxInitCodeSize fork).all (size.toNat ≤ ·))
    -- The current account holds the value.
    (hbal : value ≤ (evm.state.getAccount evm.message.currentTarget).balance)
    -- Its nonce is not `2^64 - 1`.
    (hnonce : (evm.state.getAccount evm.message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The new address hashes the sender and its nonce, or for CREATE2 the sender, salt and code.
    (haddr : scheme.address evm.message.currentTarget
      (evm.state.getAccount evm.message.currentTarget).nonce.toNat
      (memoryReadBytes (memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat) =
        .ok address)
    -- The address must hold no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : evm.state.accountDeployable address = true)
    -- The gas covers the base price of 32000 and the terms below.
    (hgas : createBaseCost fork +
        -- CREATE2 also pays 6 gas a word to hash the init code, by EIP-1014.
        (scheme.kind.hashCost size.toNat) +
        -- From Shanghai, it also pays 2 gas a word of init code, by EIP-3860.
        (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      -- It also pays the growth of memory.
      (extendMemory evm.memory.size [(start, size)]).cost ≤ evm.gas) :
    -- The step sends a message `msg` from a frame `caller`, which resumes as creator of `address`.
    ∃ caller msg,
      createStep scheme.kind evm = .ok (.child caller msg (resumeCreate fork caller 0 address)) ∧
      -- The code, its jump destinations and the message stay.
      caller.code = evm.code ∧ caller.validJumpDestinations = evm.validJumpDestinations ∧
      caller.message = evm.message ∧
      -- The counter stays at the opcode.
      caller.pc = evm.pc ∧
      -- The operands are popped.
      caller.stack.val = rest ∧
      -- Memory grows to cover the init code.
      caller.memory = memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy ∧
      -- The caller has paid the price, the growth of memory and the gas that it passes on.
      caller.gas = evm.gas - (createBaseCost fork +
          (scheme.kind.hashCost size.toNat) +
          (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
        (extendMemory evm.memory.size [(start, size)]).cost) -
        createMessageGas fork (evm.gas - (createBaseCost fork +
          (scheme.kind.hashCost size.toNat) +
          (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
        (extendMemory evm.memory.size [(start, size)]).cost)) ∧
      -- The caller keeps its running flag, its error and its output.
      caller.running = evm.running ∧
      caller.error = evm.error ∧
      caller.output = evm.output ∧
      -- The state records the reads of both accounts, then the nonce of the current account grows.
      ((evm.state.recordAccountRead evm.message.currentTarget).recordAccountRead
        address).incrementNonce fork evm.message.currentTarget = .ok caller.state ∧
      -- It has accessed the new address, by EIP-2929.
      caller.substate = { evm.substate with
        accessedAddresses := evm.substate.accessedAddresses.insert address } ∧
      -- The caller passes on all but one 64th of the gas left after the price, by EIP-150.
      msg.gas = createMessageGas fork (evm.gas - (createBaseCost fork +
          (scheme.kind.hashCost size.toNat) +
          (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
        (extendMemory evm.memory.size [(start, size)]).cost)) ∧
      -- The message comes from the current account, and has no target, as a creation.
      msg.caller = evm.message.currentTarget ∧ msg.target = none ∧
      -- It runs at the new address, with no code address.
      msg.currentTarget = address ∧ msg.codeAddress = none ∧
      -- The init code is the range of memory that the operands name, once memory grows for it.
      msg.code = memoryReadBytes (memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat ∧
      -- The message has no data, and carries the value.
      msg.calldata = .empty ∧ msg.value = value ∧
      -- It is one frame deeper, and is not static.
      msg.depth = evm.message.depth + 1 ∧
      msg.isStatic = false := by
  have hng : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hglam
  have hmg := not_lt_createMessageGas (fork := fork)
  -- Before Glamsterdam, a creation pays no state gas, and the meter is one counter.
  have zero : createNewAccountStateGas fork evm.state address = 0 := by
    simp [createNewAccountStateGas, hng]
  obtain ⟨caller, msg, hstep, c1, c2, c3, c4, c5, c6, c7, c8, c9, co, c10, c11, m1, -, -, -, m2,
      m3, m4, m5, m6, m7, m8, -, m9, m10, -, -⟩ :=
    createStep_sends hfork hst hstatic hinit hbal hnonce hdepth haddr hdeploy
      (by simp [GasMeter.charge, Nat.not_lt.mpr hgas]; rfl)
      (by simp [zero, GasMeter.chargeState]; rfl)
      (by simp [GasMeter.charge, GasMeter.gasLeft, hmg]; rfl)
  rw [zero] at hstep
  exact ⟨caller, msg, hstep, c1, c2, c3, c4, c5, c6, c7, c8, c9, co, c10, c11, m1, m2, m3, m4, m5,
    m6, m7, m8, m9, m10⟩

/-- A step of CREATE or CREATE2 that the balance, the nonce or the depth stops sends no message. -/
theorem createStep_skip {scheme : CreateScheme}
    -- The frame, the operands, and the stack below them.
    {evm : Evm fork Nat} {value start size : U256} {rest : List U256}
    -- The stack holds the value, the start and the size of the init code, and the salt of CREATE2.
    (hst : evm.stack.val =
      value :: start :: size :: (scheme.words ++ rest))
    -- The frame may change the state.
    (hstatic : evm.message.isStatic = false)
    -- From Shanghai, the init code is at most the greatest size, by EIP-3860.
    (hinit : (maxInitCodeSize fork).all (size.toNat ≤ ·))
    -- The current account lacks the value, its nonce is `2^64 - 1`, or the depth is at least 1024.
    (hskip : (evm.state.getAccount evm.message.currentTarget).balance < value ∨
      (evm.state.getAccount evm.message.currentTarget).nonce = MAX_NONCE ∨
      STACK_DEPTH_LIMIT < evm.message.depth + 1)
    -- The gas covers the base price of a creation in the fork and the terms below.
    (hgas : createBaseCost fork +
        -- CREATE2 also pays 6 gas a word to hash the init code, by EIP-1014.
        (scheme.kind.hashCost size.toNat) +
        -- From Shanghai, it also pays 2 gas a word of init code, by EIP-3860.
        (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      -- It also pays the growth of memory.
      (extendMemory evm.memory.size [(start, size)]).cost ≤ evm.gas) :
    -- The step succeeds and the frame goes on with a state `after`.
    ∃ after, createStep scheme.kind evm = .ok (.next after) ∧
      -- The code, its jump destinations and the message stay.
      after.code = evm.code ∧
      after.validJumpDestinations = evm.validJumpDestinations ∧
      after.message = evm.message ∧
      -- The counter moves to the next instruction.
      after.pc = evm.pc + 1 ∧
      -- The operands are replaced by 0, since no message is sent.
      after.stack.val = 0 :: rest ∧
      -- Memory grows to cover the init code.
      after.memory = memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy ∧
      -- It pays the price, the hash, the init code and memory, and keeps the rest of its gas.
      after.gas = evm.gas - (createBaseCost fork +
          (scheme.kind.hashCost size.toNat) +
          (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
        (extendMemory evm.memory.size [(start, size)]).cost) ∧
      -- The frame keeps its running flag, its error and its output.
      after.running = evm.running ∧
      after.error = evm.error ∧
      after.output = evm.output ∧
      -- The return data is empty.
      after.returnData = .empty ∧
      -- The state records a read of the current account.
      after.state = evm.state.recordAccountRead evm.message.currentTarget ∧
      -- The substate stays, so no address joins the accessed addresses.
      after.substate = evm.substate := by
  have hread := size_memoryReadBytes_le (memoryExtend evm.memory
    (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst hstatic hskip hgas hread ⊢
  subst hst
  have hlim := maxInitCodeSize_any_lt_eq_false hinit hread
  have hlen : rest.length ≠ STACK_LIMIT := by
    cases scheme <;> simp [CreateScheme.words] at hl <;> omega
  -- At every fork, the frame passes the static checks and the limit of init code, then skips.
  cases scheme <;>
  simp only [CreateScheme.kind, CreateScheme.words, CreateKind.hashCost,
    Nat.add_zero, ge_iff_le,
    List.nil_append, List.cons_append] at hgas ⊢ <;>
  simp [createStep, createStepUsing, hstatic, popWord, Stack.pop,
    CreateKind.popScheme, CreateKind.hashCost,
    bind, Except.bind, pure,
    Except.pure, chargeGasAndMemory, chargeGas, GasMeter.charge, Nat.not_lt.mpr hgas,
    genericCreateUsing, hlim, launchCreateUsing, recordAccountRead, hskip, skipCall,
    GasMeter.credit, pushWord, Stack.push, hlen, advance, Functor.map, Except.map]

/-- A step of CREATE or CREATE2 at an address with code or a nonce sends no message, by EIP-684. -/
theorem createStep_collision {scheme : CreateScheme}
    -- The frame, the operands, the stack below them, and the new address.
    {evm : Evm fork Nat} {value start size : U256} {rest : List U256} {address : Address}
    -- The stack holds the value, the start and the size of the init code, and the salt of CREATE2.
    (hst : evm.stack.val =
      value :: start :: size :: (scheme.words ++ rest))
    -- The frame may change the state.
    (hstatic : evm.message.isStatic = false)
    -- From Shanghai, the init code is at most the greatest size, by EIP-3860.
    (hinit : (maxInitCodeSize fork).all (size.toNat ≤ ·))
    -- The current account holds the value.
    (hbal : value ≤ (evm.state.getAccount evm.message.currentTarget).balance)
    -- Its nonce is not `2^64 - 1`.
    (hnonce : (evm.state.getAccount evm.message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The new address is the one that the specification derives.
    (haddr : scheme.address evm.message.currentTarget
      (evm.state.getAccount evm.message.currentTarget).nonce.toNat
      (memoryReadBytes (memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat) =
        .ok address)
    -- The address holds code or a nonce; storage alone is no collision, as no fork has EIP-7610.
    (hclash : evm.state.accountDeployable address = false)
    -- The gas covers the base price of a creation in the fork and the terms below.
    (hgas : createBaseCost fork +
        -- CREATE2 also pays 6 gas a word to hash the init code, by EIP-1014.
        (scheme.kind.hashCost size.toNat) +
        -- From Shanghai, it also pays 2 gas a word of init code, by EIP-3860.
        (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      -- It also pays the growth of memory.
      (extendMemory evm.memory.size [(start, size)]).cost ≤ evm.gas) :
    -- The step succeeds and the frame goes on with a state `after`.
    ∃ after, createStep scheme.kind evm = .ok (.next after) ∧
      -- The code, its jump destinations and the message stay.
      after.code = evm.code ∧
      after.validJumpDestinations = evm.validJumpDestinations ∧
      after.message = evm.message ∧
      -- The counter moves to the next instruction.
      after.pc = evm.pc + 1 ∧
      -- The operands are replaced by 0, since no message is sent.
      after.stack.val = 0 :: rest ∧
      -- Memory grows to cover the init code.
      after.memory = memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy ∧
      -- It pays the price, the hash, the init code and memory, then the burned message gas.
      after.gas = evm.gas - (createBaseCost fork +
          (scheme.kind.hashCost size.toNat) +
          (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
        (extendMemory evm.memory.size [(start, size)]).cost) -
        createMessageGas fork (evm.gas - (createBaseCost fork +
          (scheme.kind.hashCost size.toNat) +
          (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
        (extendMemory evm.memory.size [(start, size)]).cost)) ∧
      -- The frame keeps its running flag, its error and its output.
      after.running = evm.running ∧
      after.error = evm.error ∧
      after.output = evm.output ∧
      -- The return data is empty.
      after.returnData = .empty ∧
      -- The state reads both accounts, then the nonce of the current account grows.
      ((evm.state.recordAccountRead evm.message.currentTarget).recordAccountRead
        address).incrementNonce fork evm.message.currentTarget = .ok after.state ∧
      -- From Berlin, the new address joins the accessed addresses of EIP-2929.
      after.substate = if .berlin ≤ fork then { evm.substate with
        accessedAddresses := evm.substate.accessedAddresses.insert address } else evm.substate := by
  have hmg := not_lt_createMessageGas (fork := fork)
  have hgd : ∀ (tx : State.TransactionState) (x y : Address),
      (tx.recordAccountRead x).accountDeployable y = tx.accountDeployable y := fun _ _ _ => rfl
  have hread := size_memoryReadBytes_le (memoryExtend evm.memory
    (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst hstatic hbal hnonce hdepth haddr hclash hgas hread ⊢
  subst hst
  have hlim := maxInitCodeSize_any_lt_eq_false hinit hread
  have hlen : rest.length ≠ STACK_LIMIT := by
    cases scheme <;> simp [CreateScheme.words] at hl <;> omega
  -- An address with code or a nonce is alive, so the creation pays no state gas for it.
  have halive : state.isAccountAlive address = true := by
    cases h : state.isAccountAlive address
    · rw [State.TransactionState.accountDeployable,
        State.TransactionState.isAccountAlive_eq_false_iff_getAccount_eq_empty.mp h] at hclash
      simp [State.EMPTY_ACCOUNT] at hclash
    · rfl
  obtain ⟨state', hinc⟩ := State.TransactionState.incrementNonce_isOk fork
    ((state.recordAccountRead message.currentTarget).recordAccountRead address)
    message.currentTarget
  -- Before Berlin, the access to the new address changes nothing.
  by_cases hfork : Fork.berlin ≤ fork <;>
  cases scheme <;>
  simp only [CreateScheme.kind, CreateScheme.words, CreateKind.hashCost,
    Nat.add_zero, ge_iff_le,
    List.nil_append, List.cons_append] at haddr hgas ⊢ <;>
  simp [createStep, createStepUsing, popWord, Stack.pop,
    CreateKind.popScheme, CreateKind.hashCost,
    bind, Except.bind, pure,
    Except.pure, chargeGasAndMemory, chargeGas, GasMeter.charge, Nat.not_lt.mpr hgas,
    genericCreateUsing, hlim, hstatic, launchCreateUsing, recordAccountRead, hgd,
    BitVec.not_lt.mpr hbal, hnonce,
    Nat.not_lt.mpr hdepth, haddr, accessAddress, hfork, keepReads, createNewAccountStateGas,
    chargeStateGas, GasMeter.chargeState, hmg, hclash, halive, hinc, Except.mapError,
    GasMeter.gasLeft, refillStateGas, GasMeter.refill, pushWord, Stack.push, hlen, advance]

/-- With one counter of gas, a creation short of its price before its message ends in an error. -/
theorem createStep_eq_error_of_gas_lt
    -- The scheme of the new address, the frame, the operands and the stack below them.
    {scheme : CreateScheme}
    {evm : Evm fork Nat} {value start size : U256} {rest : List U256}
    -- The stack holds the value, the start and the size of the init code, and the salt of CREATE2.
    (hst : evm.stack.val = value :: start :: size :: (scheme.words ++ rest))
    -- The gas is below the base price and the terms below.
    (hgas : evm.gas < createBaseCost fork +
        -- CREATE2 also pays 6 gas a word to hash the init code, by EIP-1014.
        scheme.kind.hashCost size.toNat +
        -- From Shanghai, it also pays 2 gas a word of init code, by EIP-3860.
        (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      -- It also pays the growth of memory.
      (extendMemory evm.memory.size [(start, size)]).cost) :
    -- From Glamsterdam, a static frame fails before the pops, and otherwise the charge fails.
    createStep scheme.kind evm = .error (if fork ≥ .glamsterdam ∧ evm.message.isStatic then
      .writeInStaticContext else .outOfGas) := by
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only at hst hgas ⊢
  subst hst
  by_cases hS : fork ≥ .glamsterdam ∧ message.isStatic = true
  · rw [ite_eq_left hS]
    simp [createStep, createStepUsing, hS]
    rfl
  rw [ite_eq_right hS]
  cases scheme <;>
  simp only [CreateScheme.kind, CreateScheme.words, CreateKind.hashCost, Nat.add_zero,
    List.nil_append, List.cons_append] at hgas ⊢ <;>
  simp [createStep, createStepUsing, hS, popWord, Stack.pop, CreateKind.popScheme,
    CreateKind.hashCost, bind, Except.bind, pure, Except.pure, chargeGasAndMemory, chargeGas,
    GasMeter.charge, hgas]

/-- From Glamsterdam, with one counter of gas, a creation that cannot pay a new account fails. -/
theorem createStep_fails_of_newAccount
    -- The fork is Glamsterdam or later, so a new account costs state gas, by EIP-8037.
    (hfork : .glamsterdam ≤ fork)
    -- The scheme of the new address, the frame, the operands, the stack below them and the address.
    {scheme : CreateScheme}
    {evm : Evm fork Nat} {value start size : U256} {rest : List U256} {address : Address}
    -- The stack holds the value, the start and the size of the init code, and the salt of CREATE2.
    (hst : evm.stack.val = value :: start :: size :: (scheme.words ++ rest))
    -- The current account holds the value.
    (hbal : value ≤ (evm.state.getAccount evm.message.currentTarget).balance)
    -- Its nonce is not `2^64 - 1`.
    (hnonce : (evm.state.getAccount evm.message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : evm.message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The new address hashes the sender and its nonce, or for CREATE2 the sender, salt and code.
    (haddr : scheme.address evm.message.currentTarget
      (evm.state.getAccount evm.message.currentTarget).nonce.toNat
      (memoryReadBytes (memoryExtend evm.memory
        (extendMemory evm.memory.size [(start, size)]).expandBy) start.toNat size.toNat) =
        .ok address)
    -- No account is alive at the new address, so the creation pays for a new one.
    (halive : evm.state.isAccountAlive address = false)
    -- The gas is below the price before the message and the state gas of a new account.
    (hgas : evm.gas < createBaseCost fork +
        -- CREATE2 also pays 6 gas a word to hash the init code, by EIP-1014.
        scheme.kind.hashCost size.toNat +
        -- It also pays 2 gas a word of init code, by EIP-3860.
        initCodeCost size.toNat +
        -- It also pays the growth of memory.
        (extendMemory evm.memory.size [(start, size)]).cost +
      -- It also pays the state gas of a new account, by EIP-8037.
      NEW_ACCOUNT_STATE_GAS) :
    -- The step fails with an error, or halts the frame with an out-of-gas error.
    (∃ e, createStep scheme.kind evm = .error e) ∨
      ∃ b, createStep scheme.kind evm = .ok (.next b) ∧ b.running = false ∧
        b.error = some .outOfGas := by
  have hsh : Fork.shapella ≤ fork := Nat.le_trans (by decide) hfork
  have hbe : Fork.berlin ≤ fork := Nat.le_trans (by decide) hfork
  -- Short of the price before the message, the first rule applies.
  by_cases h1 : evm.gas < createBaseCost fork + scheme.kind.hashCost size.toNat +
      (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      (extendMemory evm.memory.size [(start, size)]).cost
  · exact .inl ⟨_, createStep_eq_error_of_gas_lt hst h1⟩
  rcases evm with ⟨pc, ⟨l, hl⟩, memory, code, valid, gas, running, message, output, returnData,
    state, substate, error⟩
  simp only [ge_iff_le, hsh, ite_true] at hst hbal hnonce hdepth haddr halive hgas h1 ⊢
  subst hst
  -- A static frame fails before the pops.
  by_cases hS : message.isStatic = true
  · left
    exact ⟨.writeInStaticContext, by simp [createStep, createStepUsing, hfork, hS]; rfl⟩
  have hS' : message.isStatic = false := by simpa using hS
  -- Init code over the limit of EIP-3860 fails as out of gas.
  by_cases hlim : (maxInitCodeSize fork).any (· < (memoryReadBytes (memoryExtend memory
      (extendMemory memory.size [(start, size)]).expandBy) start.toNat size.toNat).size) = true
  · left
    cases scheme <;>
    simp only [CreateScheme.kind, CreateScheme.words, CreateKind.hashCost, Nat.add_zero,
      List.nil_append, List.cons_append] at h1 hlim ⊢ <;>
    exact ⟨.outOfGas, by simp [createStep, createStepUsing, hS', popWord, Stack.pop,
      CreateKind.popScheme, CreateKind.hashCost, bind, Except.bind, pure, Except.pure,
      chargeGasAndMemory, chargeGas, GasMeter.charge, Nat.not_lt.mpr (Nat.le_of_not_lt h1),
      genericCreateUsing, hsh, hlim]⟩
  -- Otherwise the charge of the state gas of the new account fails, and the frame halts.
  right
  cases scheme <;>
  simp only [CreateScheme.kind, CreateScheme.words, CreateKind.hashCost, Nat.add_zero,
    List.nil_append, List.cons_append] at haddr hgas h1 hlim ⊢ <;>
  simp [createStep, createStepUsing, hS', popWord, Stack.pop, CreateKind.popScheme,
    CreateKind.hashCost, bind, Except.bind, pure, Except.pure, chargeGasAndMemory, chargeGas,
    GasMeter.charge, Nat.not_lt.mpr (Nat.le_of_not_lt h1), genericCreateUsing, hsh, hlim,
    launchCreateUsing, recordAccountRead, BitVec.not_lt.mpr hbal, hnonce,
    Nat.not_lt.mpr hdepth, haddr, accessAddress, hbe, keepReads, createNewAccountStateGas,
    hfork, halive, chargeStateGas, GasMeter.chargeState, GasMeter.gasLeft] <;>
  (rw [ite_eq_left]
   · simp [EvmError.aborts, exceptionalHalt]
   · omega)

/-- From Tangerine Whistle, a creation passes on all but one 64th of the gas left, by EIP-150. -/
theorem createMessageGas_of_tangerineWhistle (hfork : .tangerineWhistle ≤ fork) (gas : Nat) :
    createMessageGas fork gas = gas - gas / 64 := by
  simp [createMessageGas, hfork, maxMessageCallGas]

/-- A creator with room on its stack resumes from every frame that ends the creation.

It holds under any meter, with `newAccount` the state gas that it paid for the new account. -/
theorem resumeCreate_ok {Meter : Type} [GasMeter Meter] {caller child : Evm fork Meter}
    {newAccount : Nat} {address : Address}
    -- The stack of the creator holds fewer words than the limit.
    (hlen : caller.stack.val.length < STACK_LIMIT) :
    -- The creator resumes with a frame `after`.
    ∃ after, resumeCreate fork caller newAccount address child = .ok after ∧
      -- The code, its jump destinations and the message stay.
      after.code = caller.code ∧ after.validJumpDestinations = caller.validJumpDestinations ∧
      after.message = caller.message ∧
      -- The counter moves to the next instruction.
      after.pc = caller.pc + 1 ∧
      -- It pushes the new address for a frame with no error, and 0 otherwise.
      after.stack.val = (if child.error.isNone then address.toU256 else 0) :: caller.stack.val ∧
      -- Memory stays.
      after.memory = caller.memory ∧
      -- It takes back the meter of the frame that ends the creation.
      --
      -- A failure also refills the state gas of the new account, by EIP-8037.
      after.gas = (if child.error.isNone then GasMeter.absorb caller.gas child.gas true
        else GasMeter.refill (GasMeter.absorb caller.gas child.gas false) newAccount) ∧
      -- It keeps its running flag, its error and its output.
      after.running = caller.running ∧
      after.error = caller.error ∧
      after.output = caller.output ∧
      -- Its state is the one that taking in the frame gives.
      after.state = (incorporateChild fork caller child).state ∧
      -- Its substate is the one that taking in the frame gives.
      after.substate = (incorporateChild fork caller child).substate ∧
      -- The return data is empty on success, and the output of the frame otherwise.
      after.returnData = if child.error.isNone then .empty else child.output := by
  have hne : caller.stack.val.length ≠ STACK_LIMIT := Nat.ne_of_lt hlen
  unfold resumeCreate incorporateChild
  by_cases h : child.error.isNone <;>
    simp [pushWord, Stack.push, bind, Except.bind, pure, Except.pure, advance, refillStateGas, *]

/-- A creator with room on its stack resumes from every frame that ends the creation. -/
theorem resumeCreate_eq {caller child : Evm fork Nat} {address : Address}
    -- The stack of the creator holds fewer words than the limit.
    (hlen : caller.stack.val.length < STACK_LIMIT) :
    -- The creator resumes with a frame `after`.
    ∃ after, resumeCreate fork caller 0 address child = .ok after ∧
      -- The code, its jump destinations and the message stay.
      after.code = caller.code ∧ after.validJumpDestinations = caller.validJumpDestinations ∧
      after.message = caller.message ∧
      -- The counter moves to the next instruction.
      after.pc = caller.pc + 1 ∧
      -- It pushes the new address for a frame with no error, and 0 otherwise.
      after.stack.val = (if child.error.isNone then address.toU256 else 0) :: caller.stack.val ∧
      -- Memory stays.
      after.memory = caller.memory ∧
      -- It gets back the gas of the frame.
      after.gas = caller.gas + child.gas ∧
      -- It keeps its running flag, its error and its output.
      after.running = caller.running ∧
      after.error = caller.error ∧
      after.output = caller.output ∧
      -- Its state is the one that taking in the frame gives.
      after.state = (incorporateChild fork caller child).state ∧
      -- Its substate is the one that taking in the frame gives.
      after.substate = (incorporateChild fork caller child).substate ∧
      -- The return data is empty on success, and the output of the frame otherwise.
      after.returnData = if child.error.isNone then .empty else child.output := by
  obtain ⟨after, h, a1, a2, a3, a4, a5, a6, a7, rest⟩ :=
    resumeCreate_ok (child := child) (newAccount := 0) (address := address) hlen
  -- One counter takes back the gas of the frame, and refills nothing.
  refine ⟨after, h, a1, a2, a3, a4, a5, a6, ?_, rest⟩
  rw [a7]
  split <;> rfl

/-- CREATE is no instruction of the frame alone: it sends a message. -/
theorem instruction_create : instruction (Meter := Nat) fork .create = none := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
    selfdestructOpStep, frameStep, setselfdelegateOpStep, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse]

/-- CREATE2 is no instruction of the frame alone: it sends a message. -/
theorem instruction_create2 {Meter : Type} [GasMeter Meter] :
    instruction (Meter := Meter) fork .create2 = none := by
  simp [instruction, stackOnlyStep, controlFlowStep, memoryDataStep, returnOpStep,
    environmentStep, accountStep, storageStep, transientStorageStep, logOpStep,
    selfdestructOpStep, frameStep, setselfdelegateOpStep, HOrElse.hOrElse, OrElse.orElse,
    Option.orElse]

/-- CREATE runs the step of a creation. -/
theorem messageInstruction_create :
    messageInstruction (Meter := Nat) fork .create = some (createStep .create) := by
  simp [messageInstruction, callInstruction, callInstructionFor, createInstruction,
    HOrElse.hOrElse, OrElse.orElse, Option.orElse]

/-- From Constantinople, CREATE2 runs the step of a creation with a salt. -/
theorem messageInstruction_create2 {Meter : Type} [GasMeter Meter]
    (hfork : .constantinople ≤ fork) :
    messageInstruction (Meter := Meter) fork .create2 = some (createStep .create2) := by
  simp [messageInstruction, callInstruction, callInstructionFor, createInstruction,
    HOrElse.hOrElse, OrElse.orElse, Option.orElse, hfork]

variable {code : ByteArray} {message : Message fork} {pc : Nat} {memory : ByteArray} {gas : Nat}
  {state : State.TransactionState} {substate : Substate}
  {returnData : ByteArray}

/-- From Berlin to before Glamsterdam, CREATE, or CREATE2 with a salt, of init code in memory. -/
theorem createKindWith
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam, so the creation pays 32000 and no state gas.
    (hglam : fork < .glamsterdam)
    -- The scheme of the new address, the byte, its opcode, and the assumption on a callee.
    {scheme : CreateScheme}
    {byte : UInt8} {op : Op} {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    -- The operands, the stack below them, and the new address.
    {value start size : U256} {rest : List U256} {address : Address}
    -- The program counter is within the code.
    (hlt : pc < code.size)
    -- The byte there is `byte`.
    (hbyte : code[pc] = byte)
    -- At this fork, that byte decodes to the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- The opcode is no instruction of the frame alone.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- It runs the step of that creation.
    (hrun : messageInstruction (Meter := Nat) fork op = some (createStep scheme.kind))
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The init code fits the bound of the fork, which exists from Shanghai (EIP-3860).
    (hinit : (maxInitCodeSize fork).all (size.toNat ≤ ·))
    -- The current account holds the value.
    (hbal : value ≤ (state.getAccount message.currentTarget).balance)
    -- Its nonce is not `2^64 - 1`.
    (hnonce : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The new address hashes the sender and its nonce, or for CREATE2 the sender, salt and code.
    (haddr : scheme.address message.currentTarget
      (state.getAccount message.currentTarget).nonce.toNat
      (memoryReadBytes (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        start.toNat size.toNat) = .ok address)
    -- The address must hold no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable address = true)
    -- The gas covers the base price of 32000 and the terms below.
    (hgas : createBaseCost fork +
        -- CREATE2 also pays 6 gas a word to hash the init code, by EIP-1014.
        (scheme.kind.hashCost size.toNat) +
        -- From Shanghai, it also pays 2 gas a word of init code, by EIP-3860.
        (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      -- It also pays the growth of memory.
      (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- The callee runs arbitrary init code, so the rule holds under an assumption on its frame.
    HoareUnder fork callee
      -- The rule starts from a frame at the opcode, with its operands on top of the stack.
      (At code message pc (value :: start :: size :: (scheme.words ++ rest))
        memory gas state substate returnData)
      -- Some frame `caller`, message `msg` and frame `child` that ends it meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- That frame holds at most the gas of the message.
        child.gas ≤ msg.gas ∧
        -- The state of the creator has its nonce grown, after the reads of both accounts.
        ((state.recordAccountRead message.currentTarget).recordAccountRead address).incrementNonce
          fork message.currentTarget = .ok caller.state ∧
        -- The creation accesses the new address, by EIP-2929.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert address } ∧
        -- The caller passes on all but one 64th of the gas left after the price, by EIP-150.
        msg.gas = createMessageGas fork (gas - (createBaseCost fork +
            (scheme.kind.hashCost size.toNat) +
            (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
          (extendMemory memory.size [(start, size)]).cost)) ∧
        -- The message comes from the current account, has no target, and runs at the new address.
        msg.caller = message.currentTarget ∧
        msg.target = none ∧
        msg.currentTarget = address ∧
        -- It has no code address.
        msg.codeAddress = none ∧
        -- The init code is the range of memory that the operands name, once memory grows for it.
        msg.code = memoryReadBytes (memoryExtend memory
          (extendMemory memory.size [(start, size)]).expandBy) start.toNat size.toNat ∧
        -- The message has no data, and carries the value.
        msg.calldata = .empty ∧ msg.value = value ∧
        -- It is one frame deeper, and is not static.
        msg.depth = message.depth + 1 ∧ msg.isStatic = false ∧
        -- The creator pushes the new address when that frame ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then address.toU256 else 0) :: rest)
          -- Memory grows to cover the init code.
          (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          -- It pays the price and the message gas, then gets back the gas that the frame leaves.
          (gas - (createBaseCost fork +
              (scheme.kind.hashCost size.toNat) +
              (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
            (extendMemory memory.size [(start, size)]).cost) -
            createMessageGas fork (gas - (createBaseCost fork +
              (scheme.kind.hashCost size.toNat) +
              (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
            (extendMemory memory.size [(start, size)]).cost)) + child.gas)
          -- Its state and substate are those that taking in the frame gives; the rule says no more.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- The return data is empty on success, and the output of the frame otherwise.
          (if child.error.isNone then .empty else child.output) after := by
  apply HoareUnder.of_child
  rintro evm ⟨hc, hj, hm, hpc, hst, hmem, hg, hrun', herr, hout, hs, hss, -⟩
  subst hm hg hs hss hmem
  obtain ⟨caller, msg, hstep, c1, c2, c3, c4, c5, c6, c7, c8, c9, co, c10, c11, m1, m2, m3, m4,
      m5, m6, m7, m8, m9, m10⟩ :=
    createStep_child hfork hglam hst hstatic hinit hbal hnonce hdepth haddr hdeploy hgas
  refine ⟨hrun', caller, msg, resumeCreate fork caller 0 address, ?_, ?_⟩
  · rw [step_of_messageInstruction (by rw [hc, hpc]; exact hlt)
      (by simp only [hc, hpc, hbyte]; exact decoded) hnone hrun ?_]
    · exact hstep
    -- Before Glamsterdam, no frame is pure.
    · intro h
      simp only [TransactionEnvironment.pure, Bool.and_eq_true, decide_eq_true_eq] at h
      exact absurd (Nat.lt_of_le_of_lt h.1 hglam) (by decide : ¬Fork.hegota < .glamsterdam)
  · intro child hchild hcallee
    have hlen : caller.stack.val.length < STACK_LIMIT := by
      have := evm.stack.property
      rw [hst] at this
      rw [c5]
      cases scheme <;> simp [CreateScheme.words] at this <;> omega
    obtain ⟨after, hres, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, a10, a11, a12⟩ :=
      resumeCreate_eq (child := child) (address := address) hlen
    refine .inl ⟨after, hres, caller, msg, child, hcallee, hchild, c10, c11, m1, m2, m3, m4, m5,
      m6, m7, m8, m9, m10, ?_⟩
    exact ⟨by rw [a1, c1, hc], by rw [a2, c2, hj], by rw [a3, c3], by rw [a4, c4, hpc],
      by rw [a5, c5], by rw [a6, c6], by rw [a7, c7], by rw [a8, c8, hrun'], by rw [a9, c9, herr],
      by rw [ao, co, hout], a10, a11, a12⟩

/-- From Berlin to before Glamsterdam, CREATE of the init code in memory. -/
theorem createWith
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam, so the creation pays 32000 and no state gas.
    (hglam : fork < .glamsterdam)
    -- The assumption on a callee, the operands, the stack below them, and the new address.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    {value start size : U256} {rest : List U256} {address : Address}
    -- The program counter is within the code.
    (hlt : pc < code.size)
    -- The byte there is CREATE, 0xf0.
    (hbyte : code[pc] = 0xf0)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The init code fits the bound of the fork, which exists from Shanghai (EIP-3860).
    (hinit : (maxInitCodeSize fork).all (size.toNat ≤ ·))
    -- The current account holds the value.
    (hbal : value ≤ (state.getAccount message.currentTarget).balance)
    -- Its nonce is not `2^64 - 1`.
    (hnonce : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The new address is the one that the specification derives from the sender and its nonce.
    (haddr : CreateScheme.create.address message.currentTarget
      (state.getAccount message.currentTarget).nonce.toNat
      (memoryReadBytes (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        start.toNat size.toNat) = .ok address)
    -- The address must hold no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable address = true)
    -- The gas covers the base price of 32000 and the terms below.
    (hgas : createBaseCost fork +
        -- From Shanghai, it also pays 2 gas a word of init code, by EIP-3860.
        (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      -- It also pays the growth of memory.
      (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- The callee runs arbitrary init code, so the rule holds under an assumption on its frame.
    HoareUnder fork callee
      -- The rule starts from a frame at the opcode, with its operands on top of the stack.
      (At code message pc (value :: start :: size :: rest)
        memory gas state substate returnData)
      -- Some frame `caller`, message `msg` and frame `child` that ends it meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- That frame holds at most the gas of the message.
        child.gas ≤ msg.gas ∧
        -- The state of the creator has its nonce grown, after the reads of both accounts.
        ((state.recordAccountRead message.currentTarget).recordAccountRead address).incrementNonce
          fork message.currentTarget = .ok caller.state ∧
        -- The creation accesses the new address, by EIP-2929.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert address } ∧
        -- The caller passes on all but one 64th of the gas left after the price, by EIP-150.
        msg.gas = createMessageGas fork (gas - (createBaseCost fork +
            (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
          (extendMemory memory.size [(start, size)]).cost)) ∧
        -- The message comes from the current account, has no target, and runs at the new address.
        msg.caller = message.currentTarget ∧
        msg.target = none ∧
        msg.currentTarget = address ∧
        -- It has no code address.
        msg.codeAddress = none ∧
        -- The init code is the range of memory that the operands name, once memory grows for it.
        msg.code = memoryReadBytes (memoryExtend memory
          (extendMemory memory.size [(start, size)]).expandBy) start.toNat size.toNat ∧
        -- The message has no data, and carries the value.
        msg.calldata = .empty ∧ msg.value = value ∧
        -- It is one frame deeper, and is not static.
        msg.depth = message.depth + 1 ∧ msg.isStatic = false ∧
        -- The creator pushes the new address when that frame ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then address.toU256 else 0) :: rest)
          -- Memory grows to cover the init code.
          (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          -- It pays the price and the message gas, then gets back the gas that the frame leaves.
          (gas - (createBaseCost fork +
              (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
            (extendMemory memory.size [(start, size)]).cost) -
            createMessageGas fork (gas - (createBaseCost fork +
              (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
            (extendMemory memory.size [(start, size)]).cost)) + child.gas)
          -- Its state and substate are those that taking in the frame gives; the rule says no more.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- The return data is empty on success, and the output of the frame otherwise.
          (if child.error.isNone then .empty else child.output) after :=
  createKindWith (scheme := .create) hfork hglam hlt hbyte
    (ofByte_of_decode (op := .create) rfl (Fork.frontier_le _)) instruction_create
    messageInstruction_create hstatic hinit hbal hnonce hdepth haddr hdeploy hgas

/-- From Berlin to before Glamsterdam, CREATE2 with the salt `salt`, of the init code in memory. -/
theorem create2With
    -- The fork is Berlin or later, so the access of EIP-2929 is priced.
    (hfork : .berlin ≤ fork)
    -- The fork is before Glamsterdam, so the creation pays 32000 and no state gas.
    (hglam : fork < .glamsterdam)
    -- The assumption on a callee, the operands, the stack below them, and the new address.
    {callee : Evm fork Nat → Message fork → Evm fork Nat → Prop}
    {value start size salt : U256} {rest : List U256} {address : Address}
    -- The program counter is within the code.
    (hlt : pc < code.size)
    -- The byte there is CREATE2, 0xf5.
    (hbyte : code[pc] = 0xf5)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- The init code fits the bound of the fork, which exists from Shanghai (EIP-3860).
    (hinit : (maxInitCodeSize fork).all (size.toNat ≤ ·))
    -- The current account holds the value.
    (hbal : value ≤ (state.getAccount message.currentTarget).balance)
    -- Its nonce is not `2^64 - 1`.
    (hnonce : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The new address is the one that the specification derives from the sender, salt and code.
    (haddr : (CreateScheme.create2 salt).address message.currentTarget
      (state.getAccount message.currentTarget).nonce.toNat
      (memoryReadBytes (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        start.toNat size.toNat) = .ok address)
    -- The address must hold no code and a nonce of 0, as EIP-684 asks.
    (hdeploy : state.accountDeployable address = true)
    -- The gas covers the base price of 32000 and the terms below.
    (hgas : createBaseCost fork +
        -- It also pays 6 gas a word to hash the init code, by EIP-1014.
        OPCODE_KECCAK256_PER_WORD * wordCount size.toNat +
        -- From Shanghai, it also pays 2 gas a word of init code, by EIP-3860.
        (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      -- It also pays the growth of memory.
      (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- The callee runs arbitrary init code, so the rule holds under an assumption on its frame.
    HoareUnder fork callee
      -- The rule starts from a frame at the opcode, with its operands on top of the stack.
      (At code message pc (value :: start :: size :: salt :: rest)
        memory gas state substate returnData)
      -- Some frame `caller`, message `msg` and frame `child` that ends it meet the assumption.
      fun after => ∃ caller msg child, callee caller msg child ∧
        -- That frame holds at most the gas of the message.
        child.gas ≤ msg.gas ∧
        -- The state of the creator has its nonce grown, after the reads of both accounts.
        ((state.recordAccountRead message.currentTarget).recordAccountRead address).incrementNonce
          fork message.currentTarget = .ok caller.state ∧
        -- The creation accesses the new address, by EIP-2929.
        caller.substate = { substate with
          accessedAddresses := substate.accessedAddresses.insert address } ∧
        -- The caller passes on all but one 64th of the gas left after the price, by EIP-150.
        msg.gas = createMessageGas fork (gas - (createBaseCost fork +
            OPCODE_KECCAK256_PER_WORD * wordCount size.toNat +
            (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
          (extendMemory memory.size [(start, size)]).cost)) ∧
        -- The message comes from the current account, has no target, and runs at the new address.
        msg.caller = message.currentTarget ∧
        msg.target = none ∧
        msg.currentTarget = address ∧
        -- It has no code address.
        msg.codeAddress = none ∧
        -- The init code is the range of memory that the operands name, once memory grows for it.
        msg.code = memoryReadBytes (memoryExtend memory
          (extendMemory memory.size [(start, size)]).expandBy) start.toNat size.toNat ∧
        -- The message has no data, and carries the value.
        msg.calldata = .empty ∧ msg.value = value ∧
        -- It is one frame deeper, and is not static.
        msg.depth = message.depth + 1 ∧ msg.isStatic = false ∧
        -- The creator pushes the new address when that frame ends with no error, and 0 otherwise.
        At code message (pc + 1) ((if child.error.isNone then address.toU256 else 0) :: rest)
          -- Memory grows to cover the init code.
          (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          -- It pays the price and the message gas, then gets back the gas that the frame leaves.
          (gas - (createBaseCost fork +
              OPCODE_KECCAK256_PER_WORD * wordCount size.toNat +
              (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
            (extendMemory memory.size [(start, size)]).cost) -
            createMessageGas fork (gas - (createBaseCost fork +
              OPCODE_KECCAK256_PER_WORD * wordCount size.toNat +
              (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
            (extendMemory memory.size [(start, size)]).cost)) + child.gas)
          -- Its state and substate are those that taking in the frame gives; the rule says no more.
          (incorporateChild fork caller child).state (incorporateChild fork caller child).substate
          -- The return data is empty on success, and the output of the frame otherwise.
          (if child.error.isNone then .empty else child.output) after :=
  createKindWith (scheme := .create2 salt) hfork hglam hlt hbyte
    (ofByte_of_decode (op := .create2) rfl (Nat.le_trans (by decide) hfork)) instruction_create2
    (messageInstruction_create2 (Nat.le_trans (by decide) hfork)) hstatic hinit hbal hnonce hdepth
    haddr hdeploy hgas

/-- CREATE, or CREATE2 from Constantinople, that the balance, nonce or depth stops pushes 0. -/
theorem createKindSkip {scheme : CreateScheme} {byte : UInt8} {op : Op}
    -- The operands, and the stack below them.
    {value start size : U256} {rest : List U256}
    -- The program counter is within the code.
    (hlt : pc < code.size)
    -- The byte there is `byte`.
    (hbyte : code[pc] = byte)
    -- At this fork, that byte decodes to the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- The opcode is no instruction of the frame alone.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- It runs the step of that creation.
    (hrun : messageInstruction (Meter := Nat) fork op = some (createStep scheme.kind))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- From Shanghai, the init code is at most the greatest size, by EIP-3860.
    (hinit : (maxInitCodeSize fork).all (size.toNat ≤ ·))
    -- The current account lacks the value, its nonce is `2^64 - 1`, or the depth is at least 1024.
    (hskip : (state.getAccount message.currentTarget).balance < value ∨
      (state.getAccount message.currentTarget).nonce = MAX_NONCE ∨
      STACK_DEPTH_LIMIT < message.depth + 1)
    -- The gas covers the base price of a creation in the fork and the terms below.
    (hgas : createBaseCost fork +
        -- CREATE2 also pays 6 gas a word to hash the init code, by EIP-1014.
        (scheme.kind.hashCost size.toNat) +
        -- From Shanghai, it also pays 2 gas a word of init code, by EIP-3860.
        (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      -- It also pays the growth of memory.
      (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- From each frame of the first condition, the steps reach a frame of the second.
    Hoare fork
      -- The frame runs the creation, with its operands on the stack.
      (At code message pc (value :: start :: size :: (scheme.words ++ rest))
        memory gas state substate returnData)
      -- It goes on at the next instruction with 0 on the stack, and sends no message.
      (At code message (pc + 1) (0 :: rest)
        -- Memory grows to cover the init code.
        (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        -- It pays the price, the hash, the init code and memory, and keeps the rest of its gas.
        (gas - (createBaseCost fork +
            (scheme.kind.hashCost size.toNat) +
            (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
          (extendMemory memory.size [(start, size)]).cost))
        -- The state records a read of the current account, and the substate stays.
        (state.recordAccountRead message.currentTarget) substate
        -- The return data is empty.
        .empty) := by
  apply Triple.of_step
  rintro evm ⟨hc, hj, hm, hpc, hst, hmem, hg, hrun', herr, hout, hs, hss, -⟩
  subst hm hg hs hss hmem
  obtain ⟨after, hstep, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, ar, a10, a11⟩ :=
    createStep_skip hst hstatic hinit hskip hgas
  refine ⟨after, .next hrun' ?_, by rw [a1, hc], by rw [a2, hj], a3, by rw [a4, hpc], a5, a6, a7,
    by rw [a8, hrun'], by rw [a9, herr], by rw [ao, hout], a10, a11, ar⟩
  rw [step_of_messageInstruction (by rw [hc, hpc]; exact hlt)
    (by simp only [hc, hpc, hbyte]; exact decoded) hnone hrun admitted]
  exact hstep

/-- CREATE, or CREATE2 from Constantinople, at an address with code or a nonce pushes 0. -/
theorem createKindCollision {scheme : CreateScheme} {byte : UInt8} {op : Op}
    -- The operands, the stack below them, and the new address.
    {value start size : U256} {rest : List U256} {address : Address}
    -- The program counter is within the code.
    (hlt : pc < code.size)
    -- The byte there is `byte`.
    (hbyte : code[pc] = byte)
    -- At this fork, that byte decodes to the opcode `op`.
    (decoded : Op.ofByte fork byte = some op)
    -- The opcode is no instruction of the frame alone.
    (hnone : instruction (Meter := Nat) fork op = none)
    -- It runs the step of that creation.
    (hrun : messageInstruction (Meter := Nat) fork op = some (createStep scheme.kind))
    -- A pure context admits the opcode, by EIP-8141.
    (admitted : message.txEnv.pure = true → op.pureAdmitted = true)
    -- The frame may change the state.
    (hstatic : message.isStatic = false)
    -- From Shanghai, the init code is at most the greatest size, by EIP-3860.
    (hinit : (maxInitCodeSize fork).all (size.toNat ≤ ·))
    -- The current account holds the value.
    (hbal : value ≤ (state.getAccount message.currentTarget).balance)
    -- Its nonce is not `2^64 - 1`.
    (hnonce : (state.getAccount message.currentTarget).nonce ≠ MAX_NONCE)
    -- The depth of the frame leaves room for one more frame.
    (hdepth : message.depth + 1 ≤ STACK_DEPTH_LIMIT)
    -- The new address is the one that the specification derives.
    (haddr : scheme.address message.currentTarget
      (state.getAccount message.currentTarget).nonce.toNat
      (memoryReadBytes (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
        start.toNat size.toNat) = .ok address)
    -- The address holds code or a nonce; storage alone is no collision, as no fork has EIP-7610.
    (hclash : state.accountDeployable address = false)
    -- The gas covers the base price of a creation in the fork and the terms below.
    (hgas : createBaseCost fork +
        -- CREATE2 also pays 6 gas a word to hash the init code, by EIP-1014.
        (scheme.kind.hashCost size.toNat) +
        -- From Shanghai, it also pays 2 gas a word of init code, by EIP-3860.
        (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
      -- It also pays the growth of memory.
      (extendMemory memory.size [(start, size)]).cost ≤ gas) :
    -- From each frame of the first condition, the steps reach a frame `after` of the second.
    Hoare fork
      -- The frame runs the creation, with its operands on the stack.
      (At code message pc (value :: start :: size :: (scheme.words ++ rest))
        memory gas state substate returnData)
      fun after =>
        -- The state reads both accounts, then the nonce of the current account grows.
        ((state.recordAccountRead message.currentTarget).recordAccountRead address).incrementNonce
          fork message.currentTarget = .ok after.state ∧
        -- The frame goes on at the next instruction with 0 on the stack, and sends no message.
        At code message (pc + 1) (0 :: rest)
          -- Memory grows to cover the init code.
          (memoryExtend memory (extendMemory memory.size [(start, size)]).expandBy)
          -- It pays the price, the hash, the init code and memory, then the burned message gas.
          (gas - (createBaseCost fork +
              (scheme.kind.hashCost size.toNat) +
              (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
            (extendMemory memory.size [(start, size)]).cost) -
            createMessageGas fork (gas - (createBaseCost fork +
              (scheme.kind.hashCost size.toNat) +
              (if fork ≥ .shapella then initCodeCost size.toNat else 0) +
            (extendMemory memory.size [(start, size)]).cost)))
          -- The state is that of `after`, given above.
          after.state
          -- From Berlin, the new address joins the accessed addresses of EIP-2929.
          (if .berlin ≤ fork then
            { substate with accessedAddresses := substate.accessedAddresses.insert address }
          else substate)
          -- The return data is empty.
          .empty after := by
  apply Triple.of_step
  rintro evm ⟨hc, hj, hm, hpc, hst, hmem, hg, hrun', herr, hout, hs, hss, -⟩
  subst hm hg hs hss hmem
  obtain ⟨after, hstep, a1, a2, a3, a4, a5, a6, a7, a8, a9, ao, ar, a10, a11⟩ :=
    createStep_collision hst hstatic hinit hbal hnonce hdepth haddr hclash hgas
  refine ⟨after, .next hrun' ?_, a10, by rw [a1, hc], by rw [a2, hj], a3, by rw [a4, hpc], a5,
    a6, a7, by rw [a8, hrun'], by rw [a9, herr], by rw [ao, hout], rfl, a11, ar⟩
  rw [step_of_messageInstruction (by rw [hc, hpc]; exact hlt)
    (by simp only [hc, hpc, hbyte]; exact decoded) hnone hrun admitted]
  exact hstep

end EthLib.Execution.Evm.Logic
