module

public import EthLib.Execution.Evm.Instructions.TransientStorage
public import EthLib.Execution.Proofs.Evm.Step
public import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: `Evm.Instructions.TransientStorage`

TSTORE pays before it checks for a static frame, so lack of gas fails first.

A successful TSTORE sets one transient word, and keeps the others and the read sets.

A TLOAD of that key by the same account, on the state TSTORE left, reads the word back.

From Hegotá, VOUCH has the same stack, gas and static checks and writes a separate store.

Each instruction exists exactly from the fork that adds it, and keeps memory.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- TLOAD on a key: pay, then put the transient word at the key in its place. -/
theorem tloadStep_cons {evm : Evm fork Meter} {word : U256} {rest : List U256}
    -- The stack holds the key on top of `rest`.
    (h : evm.stack.val = word :: rest) :
    -- The step charges the price of TLOAD, and on success it gives the frame below.
    tloadStep evm = (GasMeter.charge evm.gas OPCODE_TLOAD).map fun gas =>
      { evm with
        -- The transient word of the current account at the key takes the place of the key.
        stack := ⟨evm.state.getTransientStorage evm.message.currentTarget (U256.toBeBytes word) ::
            rest, length_cons_le (dropped := [word]) h (by simp)⟩,
        -- The gas is what remains after the charge.
        gas,
        -- The program counter moves past the opcode.
        pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨word :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := length_cons_le (x := word) (dropped := [word]) h (by simp)
    simp only [List.length_cons] at this
    omega
  simp only [tloadStep, popWord, chargeGas, pushWord, advance, hstack, Stack.pop, Stack.push]
  rcases hc : GasMeter.charge evm.gas OPCODE_TLOAD with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, room]

/-- With a key on the stack, TLOAD fails with the error of a charge it cannot pay. -/
theorem tloadStep_of_charge_eq_error {evm : Evm fork Meter} {key : U256} {rest : List U256}
    {e : EvmError} (stack : evm.stack.val = key :: rest)
    (short : GasMeter.charge evm.gas OPCODE_TLOAD = .error e) :
    tloadStep evm = .error e := by
  rw [tloadStep_cons stack]
  simp [short, Except.map]

/-- With one counter of gas, TLOAD of a key fails out of gas when the frame has under 100 gas. -/
theorem tloadStep_of_gas_lt {evm : Evm fork Nat} {key : U256} {rest : List U256}
    (stack : evm.stack.val = key :: rest) (short : evm.gas < OPCODE_TLOAD) :
    tloadStep evm = .error .outOfGas :=
  tloadStep_of_charge_eq_error stack (by simp [GasMeter.charge, short])

/-- A successful TLOAD replaces its key with the transient word of the current account. -/
theorem tloadStep_stack {evm after : Evm fork Meter} {key : U256} {rest : List U256}
    (stack : evm.stack.val = key :: rest) (loaded : tloadStep evm = .ok after) :
    after.stack.val =
      evm.state.getTransientStorage evm.message.currentTarget (U256.toBeBytes key) :: rest := by
  rw [tloadStep_cons stack] at loaded
  cases charged : GasMeter.charge evm.gas OPCODE_TLOAD <;>
    simp only [charged, Except.map, reduceCtorEq, Except.ok.injEq] at loaded
  subst after
  rfl

/-- With a key and a value on the stack, TSTORE pays, fails in a static frame, else writes. -/
theorem tstoreStep_cons {evm : Evm fork Meter} {key value : U256} {rest : List U256}
    -- The stack holds the key and the value on top of `rest`.
    (stack : evm.stack.val = key :: value :: rest) :
    -- TSTORE runs as below.
    tstoreStep evm = (do
      -- The step first charges the price of TSTORE.
      let gas ← GasMeter.charge evm.gas OPCODE_TSTORE
      -- In a static frame, it then fails with a write in a static context.
      if evm.message.isStatic then throw .writeInStaticContext
      else
        return { evm with
          -- Otherwise the two operands leave the stack.
          stack := ⟨rest, by
            -- The new stack is shorter than the old one, so it stays within the limit.
            have size := evm.stack.property
            rw [stack] at size
            simp only [List.length_cons] at size
            omega⟩
          -- The gas is what remains after the charge.
          gas
          -- The program counter moves past the opcode.
          pc := evm.pc + 1
          -- The transient storage of the current account holds the value at the key.
          state := evm.state.setTransientStorage evm.message.currentTarget (U256.toBeBytes key)
            value }) := by
  have fullStack : evm.stack = ⟨key :: value :: rest, stack ▸ evm.stack.property⟩ :=
    Subtype.ext stack
  cases charged : GasMeter.charge evm.gas OPCODE_TSTORE <;>
    simp [tstoreStep, popWord, chargeGas, fullStack, Stack.pop, advance, charged, bind,
      Except.bind, pure, Except.pure]

/-- With a key and a value on the stack, VOUCH pays, fails in a static frame, else writes. -/
theorem vouchStep_cons {evm : Evm fork Meter} {key value : U256} {rest : List U256}
    -- The key is on top of the value.
    (stack : evm.stack.val = key :: value :: rest) :
    -- The instruction performs these checks and writes in order.
    vouchStep evm = (do
      -- Charge for the write, including a write of zero.
      let gas ← GasMeter.charge evm.gas OPCODE_VOUCH
      -- Reject a static write after charging.
      if evm.message.isStatic then throw .writeInStaticContext
      else
        return { evm with
          -- The write pops both operands.
          stack := ⟨rest, by
            have size := evm.stack.property
            rw [stack] at size
            simp only [List.length_cons] at size
            omega⟩
          -- The frame keeps the remaining gas.
          gas
          -- The next instruction follows the opcode byte.
          pc := evm.pc + 1
          -- The executing account owns the vouch.
          state := evm.state.setVouchStorage evm.message.currentTarget (U256.toBeBytes key)
            value }) := by
  have fullStack : evm.stack = ⟨key :: value :: rest, stack ▸ evm.stack.property⟩ :=
    Subtype.ext stack
  cases charged : GasMeter.charge evm.gas OPCODE_VOUCH <;>
    simp [vouchStep, popWord, chargeGas, fullStack, Stack.pop, advance, charged, bind,
      Except.bind, pure, Except.pure]

/-- With a key and a value on the stack, TSTORE fails with the error of a charge it cannot pay.

That holds in any frame, static or not. -/
theorem tstoreStep_of_charge_eq_error {evm : Evm fork Meter} {key value : U256}
    {rest : List U256} {e : EvmError} (stack : evm.stack.val = key :: value :: rest)
    (short : GasMeter.charge evm.gas OPCODE_TSTORE = .error e) :
    tstoreStep evm = .error e := by
  rw [tstoreStep_cons stack]
  simp [short, bind, Except.bind]

/-- With a key and a value on the stack, VOUCH fails with the error of a charge it cannot pay.

That holds in any frame, static or not. -/
theorem vouchStep_of_charge_eq_error {evm : Evm fork Meter} {key value : U256}
    {rest : List U256} {e : EvmError} (stack : evm.stack.val = key :: value :: rest)
    (short : GasMeter.charge evm.gas OPCODE_VOUCH = .error e) :
    vouchStep evm = .error e := by
  rw [vouchStep_cons stack]
  simp [short, bind, Except.bind]

/-- With one counter of gas, TSTORE of a key and a value fails out of gas below 100 gas.

That holds in any frame, static or not. -/
theorem tstoreStep_of_gas_lt {evm : Evm fork Nat} {key value : U256} {rest : List U256}
    (stack : evm.stack.val = key :: value :: rest) (short : evm.gas < OPCODE_TSTORE) :
    tstoreStep evm = .error .outOfGas :=
  tstoreStep_of_charge_eq_error stack (by simp [GasMeter.charge, short])

/-- With one counter of gas, VOUCH of a key and a value fails out of gas below 100 gas.

That holds in any frame, static or not. -/
theorem vouchStep_of_gas_lt {evm : Evm fork Nat} {key value : U256} {rest : List U256}
    (stack : evm.stack.val = key :: value :: rest) (short : evm.gas < OPCODE_VOUCH) :
    vouchStep evm = .error .outOfGas :=
  vouchStep_of_charge_eq_error stack (by simp [GasMeter.charge, short])

/-- A successful TSTORE sets the transient word of the current account at the key to the value. -/
theorem tstoreStep_state {evm after : Evm fork Meter} {key value : U256}
    {rest : List U256} (stack : evm.stack.val = key :: value :: rest)
    (stored : tstoreStep evm = .ok after) :
    after.state =
      evm.state.setTransientStorage evm.message.currentTarget (U256.toBeBytes key) value := by
  rw [tstoreStep_cons stack] at stored
  obtain ⟨_, _, stored⟩ := Base.bind_ok_iff.mp stored
  split at stored
  · cases stored
  · cases stored
    rfl

/-- A successful VOUCH sets the vouch of the current account at the key to the value. -/
theorem vouchStep_state {evm after : Evm fork Meter} {key value : U256}
    {rest : List U256} (stack : evm.stack.val = key :: value :: rest)
    (stored : vouchStep evm = .ok after) :
    after.state =
      evm.state.setVouchStorage evm.message.currentTarget (U256.toBeBytes key) value := by
  rw [vouchStep_cons stack] at stored
  obtain ⟨_, _, stored⟩ := Base.bind_ok_iff.mp stored
  split at stored
  · cases stored
  · cases stored
    rfl

/-- After TSTORE of `value` at `key`, the transient storage holds `value` at `key`. -/
theorem tstoreStep_getTransientStorage {evm after : Evm fork Meter} {key value : U256}
    {rest : List U256} (hs : evm.stack.val = key :: value :: rest)
    (h : tstoreStep evm = .ok after) :
    after.state.getTransientStorage evm.message.currentTarget (U256.toBeBytes key) = value := by
  rw [tstoreStep_state hs h]
  exact State.TransactionState.getTransientStorage_setTransientStorage_self _ _ _ _

/-- After VOUCH of `value` at `key`, the vouch storage holds `value` at `key`. -/
theorem vouchStep_getVouchStorage {evm after : Evm fork Meter} {key value : U256}
    {rest : List U256} (hs : evm.stack.val = key :: value :: rest)
    (h : vouchStep evm = .ok after) :
    after.state.getVouchStorage evm.message.currentTarget (U256.toBeBytes key) = value := by
  rw [vouchStep_state hs h]
  exact State.TransactionState.getVouchStorage_setVouchStorage_self _ _ _ _

/-- A successful TSTORE leaves the transient word of any other account, or other key, as it was. -/
theorem tstoreStep_getTransientStorage_of_ne {evm after : Evm fork Meter}
    {key value : U256} {rest : List U256} {other : Base.Address} {otherKey : Base.Bytes32}
    (stack : evm.stack.val = key :: value :: rest) (stored : tstoreStep evm = .ok after)
    (different : other ≠ evm.message.currentTarget ∨ otherKey ≠ U256.toBeBytes key) :
    after.state.getTransientStorage other otherKey =
      evm.state.getTransientStorage other otherKey := by
  rw [tstoreStep_state stack stored]
  exact State.TransactionState.getTransientStorage_setTransientStorage_of_ne evm.state value
    different

/-- A successful VOUCH leaves the vouch of any other account, or other key, as it was. -/
theorem vouchStep_getVouchStorage_of_ne {evm after : Evm fork Meter}
    {key value : U256} {rest : List U256} {other : Base.Address} {otherKey : Base.Bytes32}
    (stack : evm.stack.val = key :: value :: rest) (stored : vouchStep evm = .ok after)
    (different : other ≠ evm.message.currentTarget ∨ otherKey ≠ U256.toBeBytes key) :
    after.state.getVouchStorage other otherKey =
      evm.state.getVouchStorage other otherKey := by
  rw [vouchStep_state stack stored]
  exact State.TransactionState.getVouchStorage_setVouchStorage_of_ne evm.state value
    different

/-- A successful TSTORE keeps the transaction's account and storage read sets. -/
theorem tstoreStep_reads {evm after : Evm fork Meter} {key value : U256}
    {rest : List U256} (stack : evm.stack.val = key :: value :: rest)
    (stored : tstoreStep evm = .ok after) :
    after.state.accountReads = evm.state.accountReads ∧
      after.state.storageReads = evm.state.storageReads := by
  rw [tstoreStep_state stack stored]
  exact State.TransactionState.reads_setTransientStorage _ _ _ _

/-- A successful VOUCH keeps the transaction's account and storage read sets. -/
theorem vouchStep_reads {evm after : Evm fork Meter} {key value : U256}
    {rest : List U256} (stack : evm.stack.val = key :: value :: rest)
    (stored : vouchStep evm = .ok after) :
    after.state.accountReads = evm.state.accountReads ∧
      after.state.storageReads = evm.state.storageReads := by
  rw [vouchStep_state stack stored]
  exact State.TransactionState.reads_setVouchStorage _ _ _ _

/-- A successful TSTORE preserves all vouches, including any at the same key. -/
theorem tstoreStep_vouchStorage {evm after : Evm fork Meter} {key value : U256}
    {rest : List U256} (stack : evm.stack.val = key :: value :: rest)
    (stored : tstoreStep evm = .ok after) :
    after.state.vouchStorage = evm.state.vouchStorage := by
  rw [tstoreStep_state stack stored]
  rfl

/-- A successful VOUCH leaves all words visible to TLOAD unchanged. -/
theorem vouchStep_transientStorage {evm after : Evm fork Meter} {key value : U256}
    {rest : List U256} (stack : evm.stack.val = key :: value :: rest)
    (stored : vouchStep evm = .ok after) :
    after.state.transientStorage = evm.state.transientStorage := by
  rw [vouchStep_state stack stored]
  rfl

/-- On the state a successful TSTORE left, a TLOAD of its key by the same account reads its word. -/
theorem tloadStep_stack_of_tstoreStep {evm stored load after : Evm fork Meter} {key value : U256}
    {storeRest loadRest : List U256} (storeStack : evm.stack.val = key :: value :: storeRest)
    (storeOk : tstoreStep evm = .ok stored) (stateEq : load.state = stored.state)
    (targetEq : load.message.currentTarget = evm.message.currentTarget)
    (loadStack : load.stack.val = key :: loadRest) (loadOk : tloadStep load = .ok after) :
    after.stack.val = value :: loadRest := by
  rw [tloadStep_stack loadStack loadOk, stateEq, targetEq,
    tstoreStep_getTransientStorage storeStack storeOk]

/-- TSTORE never succeeds in a static frame. -/
theorem tstoreStep_ne_ok_of_isStatic {evm after : Evm fork Meter}
    (static : evm.message.isStatic = true) : tstoreStep evm ≠ .ok after := by
  intro h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  have m : e3.message = evm.message := (chargeGas_sameContext h3).message.trans
    ((popWord_sameContext h2).message.trans (popWord_sameContext h1).message)
  simp [m, static, throw, throwThe, MonadExceptOf.throw] at h

/-- VOUCH never succeeds in a static frame. -/
theorem vouchStep_ne_ok_of_isStatic {evm after : Evm fork Meter}
    (static : evm.message.isStatic = true) : vouchStep evm ≠ .ok after := by
  intro h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
  have m : e3.message = evm.message := (chargeGas_sameContext h3).message.trans
    ((popWord_sameContext h2).message.trans (popWord_sameContext h1).message)
  simp [m, static, throw, throwThe, MonadExceptOf.throw] at h

/-- Once TSTORE of a key and a value is paid, it fails as a write in a static frame. -/
theorem tstoreStep_of_isStatic {evm : Evm fork Meter} {key value : U256}
    {rest : List U256} {gas : Meter} (stack : evm.stack.val = key :: value :: rest)
    (paid : GasMeter.charge evm.gas OPCODE_TSTORE = .ok gas)
    (static : evm.message.isStatic = true) :
    tstoreStep evm = .error .writeInStaticContext := by
  rw [tstoreStep_cons stack]
  simp [paid, bind, Except.bind, static, throw, throwThe, MonadExceptOf.throw]

/-- Once VOUCH of a key and a value is paid, it fails as a write in a static frame. -/
theorem vouchStep_of_isStatic {evm : Evm fork Meter} {key value : U256}
    {rest : List U256} {gas : Meter} (stack : evm.stack.val = key :: value :: rest)
    (paid : GasMeter.charge evm.gas OPCODE_VOUCH = .ok gas)
    (static : evm.message.isStatic = true) :
    vouchStep evm = .error .writeInStaticContext := by
  rw [vouchStep_cons stack]
  simp [paid, bind, Except.bind, static, throw, throwThe, MonadExceptOf.throw]

/-- TLOAD keeps the message, the state, the substate and the code. -/
theorem tloadStep_sameContext {evm after : Evm fork Meter} (h : tloadStep evm = .ok after) :
    SameContext evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (((popWord_sameContext h1).trans (chargeGas_sameContext h2)).trans
    (pushWord_sameContext h3)).advance

/-- The opcodes of transient and vouch storage run from the fork that adds them. -/
theorem isSome_transientStorageStep {op : Op} :
    (transientStorageStep (Meter := Meter) fork op).isSome ↔
      op ∈ [.tload, .tstore, .vouch] ∧ op.since ≤ fork := by
  cases op <;> simp [transientStorageStep, Op.since] <;> split <;> simp_all

/-- Each instruction of transient or vouch storage keeps memory. -/
theorem memory_transientStorageStep {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : transientStorageStep fork op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : after.memory = evm.memory := by
  cases op <;> simp only [transientStorageStep, reduceCtorEq] at hstep <;> split at hstep <;>
    simp only [Option.some.injEq, reduceCtorEq] at hstep <;> subst hstep
  case tload =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    cases h
    simp only [advance, memory_pushWord h3, memory_chargeGas h2, (popWord_eq_ok h1).2.1]
  case tstore =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · cases h
    · cases h
      simp only [advance, memory_chargeGas h3, (popWord_eq_ok h2).2.1, (popWord_eq_ok h1).2.1]
  case vouch =>
    obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · cases h
    · cases h
      simp only [advance, memory_chargeGas h3, (popWord_eq_ok h2).2.1, (popWord_eq_ok h1).2.1]

end EthLib.Execution.Evm
