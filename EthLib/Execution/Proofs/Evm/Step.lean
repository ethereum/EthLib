module

public import EthLib.Execution.Evm.Step
public import EthLib.Execution.Proofs.Evm.Machine.Frame
public import EthLib.Execution.Proofs.Evm.Machine.Memory
public import EthLib.Execution.Proofs.Evm.Machine.Stack

/-!
# Proofs: `Evm.Step`

This file proves what the parts of an instruction do to the stack and to memory.

The parts are pops, pushes, charges, and instructions of up to three operands.

Each part keeps the message, the state, the substate and the code of the frame.

It also gives rules under which a relation of two frames holds across each of these parts.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256 byteAtOrZero)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The rest of an instruction that keeps its reads fails only with an error that aborts the run.

That error is the error of the rest. -/
theorem keepReads_eq_error {α : Type} {evm : Evm fork Meter} {halted : Evm fork Meter → α}
    {rest : Except EvmError α} {e : EvmError} :
    keepReads evm halted rest = .error e ↔ rest = .error e ∧ e.aborts = true := by
  unfold keepReads
  split
  · split <;> simp_all <;> rintro rfl <;> assumption
  · simp

/-- A stack that drops `k` words and gains one stays within the limit, for `k ≥ 1`. -/
theorem length_cons_le {stack : Stack} {dropped rest : List U256} {x : U256}
    (h : stack.val = dropped ++ rest) (nonempty : dropped ≠ []) :
    (x :: rest).length ≤ STACK_LIMIT := by
  have := stack.property
  rw [h, List.length_append] at this
  have := List.length_pos_iff.mpr nonempty
  simp only [List.length_cons]
  omega

/-- A one-operand instruction on `x`: pay, then put `f x` in place of `x`. -/
theorem unaryOp_cons {cost : Nat} {f : U256 → U256} {evm : Evm fork Meter} {x : U256}
    {rest : List U256} (h : evm.stack.val = x :: rest) :
    unaryOp cost f evm = (GasMeter.charge evm.gas cost).map fun gas =>
      { evm with stack := ⟨f x :: rest, length_cons_le (dropped := [x]) h (by simp)⟩,
                 gas, pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨x :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := length_cons_le (x := x) (dropped := [x]) h (by simp)
    simp only [List.length_cons] at this
    omega
  simp only [unaryOp, popWord, chargeGas, pushWord, advance, hstack, Stack.pop, Stack.push]
  rcases hc : GasMeter.charge evm.gas cost with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, room]

/-- A two-operand instruction on `x` then `y`: pay, then put `f x y` in place of both. -/
theorem binaryOp_cons {cost : Nat} {f : U256 → U256 → U256} {evm : Evm fork Meter} {x y : U256}
    {rest : List U256} (h : evm.stack.val = x :: y :: rest) :
    binaryOp cost f evm = (GasMeter.charge evm.gas cost).map fun gas =>
      { evm with stack := ⟨f x y :: rest, length_cons_le (dropped := [x, y]) h (by simp)⟩,
                 gas, pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨x :: y :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := length_cons_le (x := x) (dropped := [x, y]) h (by simp)
    simp only [List.length_cons] at this
    omega
  simp only [binaryOp, popWord, chargeGas, pushWord, advance, hstack, Stack.pop, Stack.push]
  rcases hc : GasMeter.charge evm.gas cost with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, room]

/-- A three-operand instruction on `x`, `y` then `z`: pay, then put `f x y z` in their place. -/
theorem ternaryOp_cons {cost : Nat} {f : U256 → U256 → U256 → U256} {evm : Evm fork Meter}
    {x y z : U256} {rest : List U256} (h : evm.stack.val = x :: y :: z :: rest) :
    ternaryOp cost f evm = (GasMeter.charge evm.gas cost).map fun gas =>
      { evm with stack := ⟨f x y z :: rest, length_cons_le (dropped := [x, y, z]) h (by simp)⟩,
                 gas, pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨x :: y :: z :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := length_cons_le (x := x) (dropped := [x, y, z]) h (by simp)
    simp only [List.length_cons] at this
    omega
  simp only [ternaryOp, popWord, chargeGas, pushWord, advance, hstack, Stack.pop, Stack.push]
  rcases hc : GasMeter.charge evm.gas cost with _ | _ <;>
    simp [hc, bind, Except.bind, pure, Except.pure, Except.map, room]

/-- A one-operand instruction on the empty stack fails with an underflow. -/
theorem unaryOp_of_length_lt {cost : Nat} {f : U256 → U256} {evm : Evm fork Meter}
    (h : evm.stack.val.length < 1) : unaryOp cost f evm = .error .stackUnderflow := by
  rcases hs : evm.stack with ⟨_ | _, _⟩
  · simp [unaryOp, popWord, hs, Stack.pop, bind, Except.bind]
  · rw [hs] at h
    simp only [List.length_cons] at h
    omega

/-- A two-operand instruction on a stack of fewer than two words fails with an underflow. -/
theorem binaryOp_of_length_lt {cost : Nat} {f : U256 → U256 → U256} {evm : Evm fork Meter}
    (h : evm.stack.val.length < 2) : binaryOp cost f evm = .error .stackUnderflow := by
  rcases hs : evm.stack with ⟨_ | ⟨_, _ | _⟩, _⟩
  · simp [binaryOp, popWord, hs, Stack.pop, bind, Except.bind]
  · simp [binaryOp, popWord, hs, Stack.pop, bind, Except.bind, pure, Except.pure]
  · rw [hs] at h
    simp only [List.length_cons] at h
    omega

/-- A three-operand instruction on a stack of fewer than three words fails with an underflow. -/
theorem ternaryOp_of_length_lt {cost : Nat} {f : U256 → U256 → U256 → U256} {evm : Evm fork Meter}
    (h : evm.stack.val.length < 3) : ternaryOp cost f evm = .error .stackUnderflow := by
  rcases hs : evm.stack with ⟨_ | ⟨_, _ | ⟨_, _ | _⟩⟩, _⟩
  · simp [ternaryOp, popWord, hs, Stack.pop, bind, Except.bind]
  · simp [ternaryOp, popWord, hs, Stack.pop, bind, Except.bind, pure, Except.pure]
  · simp [ternaryOp, popWord, hs, Stack.pop, bind, Except.bind, pure, Except.pure]
  · rw [hs] at h
    simp only [List.length_cons] at h
    omega

/-- The second frame has the message, the state, the substate and the code of the first. -/
structure SameContext {Meter : Type} (before after : Evm fork Meter) : Prop where
  message : after.message = before.message
  state : after.state = before.state
  substate : after.substate = before.substate
  code : after.code = before.code

omit [GasMeter Meter] in
/-- A frame has its own message, state, substate and code. -/
theorem SameContext.refl (evm : Evm fork Meter) : SameContext evm evm := ⟨rfl, rfl, rfl, rfl⟩

omit [GasMeter Meter] in
/-- Two steps that each keep the message, state, substate and code keep them together. -/
theorem SameContext.trans {a b c : Evm fork Meter} (hab : SameContext a b)
    (hbc : SameContext b c) : SameContext a c :=
  ⟨hbc.message.trans hab.message, hbc.state.trans hab.state, hbc.substate.trans hab.substate,
    hbc.code.trans hab.code⟩

omit [GasMeter Meter] in
/-- A move of the program counter keeps the message, the state, the substate and the code. -/
theorem SameContext.advance {a b : Evm fork Meter} (h : SameContext a b) (n : Nat := 1) :
    SameContext a (Evm.advance b n) :=
  ⟨h.message, h.state, h.substate, h.code⟩

omit [GasMeter Meter] in
/-- A pop keeps the message, the state, the substate and the code. -/
theorem popWord_sameContext {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) : SameContext evm after := by
  obtain ⟨⟨_, _⟩, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

omit [GasMeter Meter] in
/-- A push keeps the message, the state, the substate and the code. -/
theorem pushWord_sameContext {evm after : Evm fork Meter} {x : U256}
    (h : pushWord evm x = .ok after) : SameContext evm after := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A charge keeps the message, the state, the substate and the code. -/
theorem chargeGas_sameContext {evm after : Evm fork Meter} {amount : Nat}
    (h : chargeGas evm amount = .ok after) : SameContext evm after := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A charge of state gas keeps the message, the state, the substate and the code. -/
theorem chargeStateGas_sameContext {evm after : Evm fork Meter} {amount : Nat}
    (h : chargeStateGas evm amount = .ok after) : SameContext evm after := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A charge of state gas for a slot is a charge of state gas, then new records of the frame. -/
theorem chargeSlotStateGas_eq_ok {evm after : Evm fork Meter} {address : Base.Address}
    {key : Base.Bytes32} {amount : Nat}
    (h : chargeSlotStateGas evm address key amount = .ok after) :
    ∃ mid st, chargeStateGas evm amount = .ok mid ∧
      after = { mid with substate := { mid.substate with frame := st } } := by
  obtain ⟨mid, hc, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · split at h
    · cases h
      exact ⟨_, _, hc, rfl⟩
    · cases h
      exact ⟨_, _, hc, rfl⟩
  · cases h
    exact ⟨_, _, hc, rfl⟩

/-- A refill of state gas for a slot changes only the meter and the records of the frame. -/
theorem refillSlotStateGas_eq (evm : Evm fork Meter) (address : Base.Address)
    (key : Base.Bytes32) (amount : Nat) :
    ∃ gas st, refillSlotStateGas evm address key amount =
      { evm with gas, substate := { evm.substate with frame := st } } := by
  unfold refillSlotStateGas
  split
  · exact ⟨_, evm.substate.frame, rfl⟩
  · dsimp only
    split
    · exact ⟨evm.gas, evm.substate.frame, rfl⟩
    · split
      · exact ⟨_, _, rfl⟩
      · exact ⟨evm.gas, _, rfl⟩

/-- A refill of state gas for a slot keeps the message. -/
@[simp] theorem message_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).message =
      evm.message := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the state. -/
@[simp] theorem state_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).state =
      evm.state := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the code. -/
@[simp] theorem code_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).code =
      evm.code := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the memory. -/
@[simp] theorem memory_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).memory =
      evm.memory := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the stack. -/
@[simp] theorem stack_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).stack =
      evm.stack := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the program counter. -/
@[simp] theorem pc_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).pc =
      evm.pc := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the valid jump destinations. -/
@[simp] theorem validJumpDestinations_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).validJumpDestinations =
      evm.validJumpDestinations := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the running flag. -/
@[simp] theorem running_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).running =
      evm.running := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the output. -/
@[simp] theorem output_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).output =
      evm.output := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the return data. -/
@[simp] theorem returnData_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).returnData =
      evm.returnData := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the error. -/
@[simp] theorem error_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).error =
      evm.error := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the accounts to delete. -/
@[simp] theorem accountsToDelete_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).substate.accountsToDelete =
      evm.substate.accountsToDelete := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the logs. -/
@[simp] theorem logs_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).substate.logs =
      evm.substate.logs := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the simulated logs. -/
@[simp] theorem simulatedLogs_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).substate.simulatedLogs =
      evm.substate.simulatedLogs := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the touched accounts. -/
@[simp] theorem touchedAccounts_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).substate.touchedAccounts =
      evm.substate.touchedAccounts := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the refund counter. -/
@[simp] theorem refundCounter_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).substate.refundCounter =
      evm.substate.refundCounter := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the accessed addresses. -/
@[simp] theorem accessedAddresses_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).substate.accessedAddresses =
      evm.substate.accessedAddresses := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A refill of state gas for a slot keeps the accessed storage keys. -/
@[simp] theorem accessedStorageKeys_refillSlotStateGas
    (evm : Evm fork Meter) (address : Base.Address) (key : Base.Bytes32) (amount : Nat) :
    (refillSlotStateGas evm address key amount).substate.accessedStorageKeys =
      evm.substate.accessedStorageKeys := by
  obtain ⟨_, _, h⟩ := refillSlotStateGas_eq evm address key amount
  rw [h]

/-- A charge for a price and memory keeps the message, the state, the substate and the code. -/
theorem chargeGasAndMemory_sameContext {evm after : Evm fork Meter} {cost : Nat}
    {ranges : List (U256 × U256)} (h : chargeGasAndMemory evm cost ranges = .ok after) :
    SameContext evm after := by
  obtain ⟨_, hc, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have := chargeGas_sameContext hc
  exact ⟨this.message, this.state, this.substate, this.code⟩

/-- An instruction that reads a number and succeeds is the one that reads that number as a word.

So every fact about an instruction that reads the frame holds for it. -/
theorem readFrame_of_readNumber {cost : Nat} {value : Evm fork Meter → Nat}
    {evm after : Evm fork Meter} (h : readNumber cost value evm = .ok after) :
    readFrame cost (fun _ => BitVec.ofNat 256 (value evm)) evm = .ok after := by
  unfold readNumber at h
  split at h
  · exact h
  · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    cases h

omit [GasMeter Meter] in
/-- A pop from a stack with `word` on top gives `word` and the frame with the rest. -/
theorem popWord_of_cons {evm : Evm fork Meter} {word : U256} {rest : List U256}
    (stack : evm.stack.val = word :: rest) :
    popWord evm = .ok (word, { evm with stack := ⟨rest, by
      have bounded := evm.stack.property
      rw [stack, List.length_cons] at bounded
      omega⟩ }) := by
  have full : evm.stack = ⟨word :: rest, stack ▸ evm.stack.property⟩ := Subtype.ext stack
  simp [popWord, full, Stack.pop, bind, Except.bind, pure, Except.pure]

omit [GasMeter Meter] in
/-- A pop from an empty stack fails with a stack underflow. -/
theorem popWord_of_nil {evm : Evm fork Meter} (stack : evm.stack.val = []) :
    popWord evm = .error .stackUnderflow := by
  have empty : evm.stack = ⟨[], stack ▸ evm.stack.property⟩ := Subtype.ext stack
  simp [popWord, empty, Stack.pop, bind, Except.bind]

omit [GasMeter Meter] in
/-- A pop takes the word on top of the stack and leaves the rest.

It keeps memory and the return data. -/
theorem popWord_eq_ok {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) :
    evm.stack.val = x :: after.stack.val ∧ after.memory = evm.memory ∧
      after.returnData = evm.returnData := by
  obtain ⟨⟨y, st⟩, hp, h⟩ := Base.bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨Stack.pop_eq_ok_iff.mp hp, rfl, rfl⟩

omit [GasMeter Meter] in
/-- A pop from a stack with `a` on top gives `a` and leaves the rest.

It keeps memory and the return data. -/
theorem popWord_of_stack {evm after : Evm fork Meter} {a x : U256} {rest : List U256}
    (hstack : evm.stack.val = a :: rest) (h : popWord evm = .ok (x, after)) :
    a = x ∧ after.stack.val = rest ∧ after.memory = evm.memory ∧
      after.returnData = evm.returnData := by
  obtain ⟨s, m, d⟩ := popWord_eq_ok h
  rw [hstack] at s
  obtain ⟨rfl, hr⟩ := List.cons.inj s
  exact ⟨rfl, hr.symm, m, d⟩

omit [GasMeter Meter] in
/-- A push keeps memory. -/
theorem memory_pushWord {evm after : Evm fork Meter} {x : U256}
    (h : pushWord evm x = .ok after) : after.memory = evm.memory := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rfl

/-- A charge keeps memory. -/
theorem memory_chargeGas {evm after : Evm fork Meter} {amount : Nat}
    (h : chargeGas evm amount = .ok after) : after.memory = evm.memory := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rfl

/-- A charge of state gas keeps memory. -/
theorem memory_chargeStateGas {evm after : Evm fork Meter} {amount : Nat}
    (h : chargeStateGas evm amount = .ok after) : after.memory = evm.memory := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rfl

/-! ## Rules for a relation across the steps that keep the context and memory -/

/-- The rules for a relation `R` to hold of each successful step that keeps context and memory. -/
structure ContextRules (R : Evm fork Meter → Evm fork Meter → Prop) : Prop where
  /-- The relation is transitive. -/
  trans : ∀ {a b c}, R a b → R b c → R a c
  /-- Frames with the same message, state, substate, code, meter, error and memory are related. -/
  keep : ∀ {a b}, SameContext a b → b.gas = a.gas → b.error = a.error → b.memory = a.memory →
    R a b
  /-- A charge of execution gas keeps the relation. -/
  charge : ∀ {a b : Evm fork Meter} {amount : Nat}, chargeGas a amount = .ok b → R a b

/-- Keeping the message, state, substate and code meets the rules of a step that keeps memory. -/
theorem ContextRules.sameContext : ContextRules (SameContext (fork := fork) (Meter := Meter)) where
  trans := SameContext.trans
  keep same _ _ _ := same
  charge := chargeGas_sameContext

/-- Keeping memory meets the rules of a step that keeps memory. -/
theorem ContextRules.sameMemory :
    ContextRules (fun a b : Evm fork Meter => b.memory = a.memory) where
  trans hab hbc := hbc.trans hab
  keep _ _ _ memory := memory
  charge := memory_chargeGas

namespace ContextRules

variable {R : Evm fork Meter → Evm fork Meter → Prop}

/-- Every frame is related to itself. -/
theorem refl (rules : ContextRules R) (evm : Evm fork Meter) : R evm evm :=
  rules.keep (.refl evm) rfl rfl rfl

/-- A related step, then a step that keeps the context, meter, error and memory, is related.

The second step keeps the message, state, substate, code, meter, error and memory. -/
theorem post (rules : ContextRules R) {a b c : Evm fork Meter} (hab : R a b)
    (same : SameContext b c := by exact ⟨rfl, rfl, rfl, rfl⟩) (gas : c.gas = b.gas := by rfl)
    (error : c.error = b.error := by rfl) (memory : c.memory = b.memory := by rfl) : R a c :=
  rules.trans hab (rules.keep same gas error memory)

/-- A pop keeps the relation. -/
theorem popWord_keeps (rules : ContextRules R) {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) : R evm after := by
  obtain ⟨⟨_, _⟩, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.post (rules.refl _)

/-- A push keeps the relation. -/
theorem pushWord_keeps (rules : ContextRules R) {evm after : Evm fork Meter} {x : U256}
    (h : pushWord evm x = .ok after) : R evm after := by
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.post (rules.refl _)

/-- An instruction that reads the frame keeps the relation. -/
theorem readFrame_keeps (rules : ContextRules R) {cost : Nat} {value : Evm fork Meter → U256}
    {evm after : Evm fork Meter} (h : readFrame cost value evm = .ok after) : R evm after := by
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.post (rules.trans (rules.charge h1) (rules.pushWord_keeps h2))

/-- An instruction that reads a number keeps the relation. -/
theorem readNumber_keeps (rules : ContextRules R) {cost : Nat} {value : Evm fork Meter → Nat}
    {evm after : Evm fork Meter} (h : readNumber cost value evm = .ok after) : R evm after :=
  rules.readFrame_keeps (readFrame_of_readNumber h)

/-- A one-operand instruction keeps the relation. -/
theorem unaryOp_keeps (rules : ContextRules R) {cost : Nat} {f : U256 → U256}
    {evm after : Evm fork Meter} (h : unaryOp cost f evm = .ok after) : R evm after := by
  obtain ⟨⟨x, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  exact rules.trans (rules.popWord_keeps h1) (rules.readFrame_keeps (cost := cost)
    (value := fun _ => f x) h)

/-- A two-operand instruction keeps the relation. -/
theorem binaryOp_keeps (rules : ContextRules R) {cost : Nat} {f : U256 → U256 → U256}
    {evm after : Evm fork Meter} (h : binaryOp cost f evm = .ok after) : R evm after := by
  obtain ⟨⟨x, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  exact rules.trans (rules.popWord_keeps h1) (rules.unaryOp_keeps (cost := cost) (f := f x) h)

/-- A three-operand instruction keeps the relation. -/
theorem ternaryOp_keeps (rules : ContextRules R) {cost : Nat} {f : U256 → U256 → U256 → U256}
    {evm after : Evm fork Meter} (h : ternaryOp cost f evm = .ok after) : R evm after := by
  obtain ⟨⟨x, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  exact rules.trans (rules.popWord_keeps h1) (rules.binaryOp_keeps (cost := cost) (f := f x) h)

end ContextRules

/-- A three-operand instruction keeps the message, the state, the substate and the code. -/
theorem ternaryOp_sameContext {cost : Nat} {f : U256 → U256 → U256 → U256}
    {evm after : Evm fork Meter} (h : ternaryOp cost f evm = .ok after) :
    SameContext evm after :=
  ContextRules.sameContext.ternaryOp_keeps h

/-- A three-operand instruction keeps memory. -/
theorem memory_ternaryOp {cost : Nat} {f : U256 → U256 → U256 → U256}
    {evm after : Evm fork Meter} (h : ternaryOp cost f evm = .ok after) :
    after.memory = evm.memory :=
  ContextRules.sameMemory.ternaryOp_keeps h

/-- An instruction that reads the frame keeps the message, the state, the substate and the code. -/
theorem readFrame_sameContext {cost : Nat} {value : Evm fork Meter → U256}
    {evm after : Evm fork Meter} (h : readFrame cost value evm = .ok after) :
    SameContext evm after :=
  ContextRules.sameContext.readFrame_keeps h

/-- An instruction that reads a number keeps the message, the state, the substate and the code. -/
theorem readNumber_sameContext {cost : Nat} {value : Evm fork Meter → Nat}
    {evm after : Evm fork Meter} (h : readNumber cost value evm = .ok after) :
    SameContext evm after :=
  readFrame_sameContext (readFrame_of_readNumber h)

/-- A one-operand instruction keeps the message, the state, the substate and the code. -/
theorem unaryOp_sameContext {cost : Nat} {f : U256 → U256} {evm after : Evm fork Meter}
    (h : unaryOp cost f evm = .ok after) : SameContext evm after :=
  ContextRules.sameContext.unaryOp_keeps h

/-- A two-operand instruction keeps the message, the state, the substate and the code. -/
theorem binaryOp_sameContext {cost : Nat} {f : U256 → U256 → U256} {evm after : Evm fork Meter}
    (h : binaryOp cost f evm = .ok after) : SameContext evm after :=
  ContextRules.sameContext.binaryOp_keeps h

/-- An instruction that reads the frame keeps memory. -/
theorem memory_readFrame {cost : Nat} {value : Evm fork Meter → U256}
    {evm after : Evm fork Meter} (h : readFrame cost value evm = .ok after) :
    after.memory = evm.memory :=
  ContextRules.sameMemory.readFrame_keeps h

/-- An instruction that reads a number keeps memory. -/
theorem memory_readNumber {cost : Nat} {value : Evm fork Meter → Nat}
    {evm after : Evm fork Meter} (h : readNumber cost value evm = .ok after) :
    after.memory = evm.memory :=
  memory_readFrame (readFrame_of_readNumber h)

/-- A one-operand instruction keeps memory. -/
theorem memory_unaryOp {cost : Nat} {f : U256 → U256} {evm after : Evm fork Meter}
    (h : unaryOp cost f evm = .ok after) : after.memory = evm.memory :=
  ContextRules.sameMemory.unaryOp_keeps h

/-- A two-operand instruction keeps memory. -/
theorem memory_binaryOp {cost : Nat} {f : U256 → U256 → U256} {evm after : Evm fork Meter}
    (h : binaryOp cost f evm = .ok after) : after.memory = evm.memory :=
  ContextRules.sameMemory.binaryOp_keeps h

/-! ## A charge for gas and memory -/

/-- A charge for gas and memory charges the price and the growth, then grows memory. -/
theorem chargeGasAndMemory_eq_ok_iff {evm after : Evm fork Meter} {cost : Nat}
    -- The list `ranges` holds the ranges of memory that the charge covers.
    {ranges : List (U256 × U256)} :
    -- The charge for the price and for memory gives the frame `after` exactly in this case.
    chargeGasAndMemory evm cost ranges = .ok after ↔
      -- The meter pays the price plus the cost of the growth, and has `gas` left.
      ∃ gas, GasMeter.charge evm.gas (cost + (extendMemory evm.memory.size ranges).cost) =
          .ok gas ∧
        -- The frame `after` has that gas, and its memory grows to cover the ranges.
        after = { evm with
          gas := gas
          memory := memoryExtend evm.memory (extendMemory evm.memory.size ranges).expandBy } := by
  constructor
  · intro h
    obtain ⟨_, hc, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨gas, hg, rfl⟩ := chargeGas_eq_ok_iff_charge.mp hc
    cases h
    exact ⟨gas, hg, rfl⟩
  · rintro ⟨gas, hg, rfl⟩
    simp only [chargeGasAndMemory, chargeGas_eq_ok_iff_charge.mpr ⟨gas, hg, rfl⟩]
    rfl

/-- A charge of the price and the growth, followed by that growth, is a charge for gas and memory.

The growth is the one from the size of memory before the charge. -/
theorem chargeGasAndMemory_of_chargeGas {evm after : Evm fork Meter} {cost : Nat}
    {ranges : List (U256 × U256)}
    (h : chargeGas evm (cost + (extendMemory evm.memory.size ranges).cost) = .ok after) :
    chargeGasAndMemory evm cost ranges = .ok { after with
      memory := memoryExtend after.memory (extendMemory evm.memory.size ranges).expandBy } := by
  simp only [chargeGasAndMemory, h]
  rfl

/-- A charge for gas and memory grows memory by the growth for its ranges. -/
theorem memory_chargeGasAndMemory {evm after : Evm fork Meter} {cost : Nat}
    {ranges : List (U256 × U256)} (h : chargeGasAndMemory evm cost ranges = .ok after) :
    after.memory = memoryExtend evm.memory (extendMemory evm.memory.size ranges).expandBy := by
  obtain ⟨charged, hc, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, rfl⟩ := chargeGas_eq_ok_iff_charge.mp hc
  cases h
  rfl

/-- A charge for gas and memory keeps the size of memory a multiple of 32. -/
theorem size_chargeGasAndMemory_mod {evm after : Evm fork Meter} {cost : Nat}
    {ranges : List (U256 × U256)} (hmod : evm.memory.size % 32 = 0)
    (h : chargeGasAndMemory evm cost ranges = .ok after) : after.memory.size % 32 = 0 := by
  rw [memory_chargeGasAndMemory h]
  exact size_memoryExtend_mod hmod ranges

/-- After a charge for gas and memory, memory holds every range that is not empty.

The charge must leave the size of memory a multiple of 32. -/
theorem le_size_chargeGasAndMemory_of_mod {evm after : Evm fork Meter} {cost : Nat}
    {ranges : List (U256 × U256)} (hmod : after.memory.size % 32 = 0)
    (h : chargeGasAndMemory evm cost ranges = .ok after) :
    ∀ r ∈ ranges, r.2 ≠ 0 → r.1.toNat + r.2.toNat ≤ after.memory.size := by
  intro r hr hnz
  rw [memory_chargeGasAndMemory h, size_memoryExtend] at hmod ⊢
  have cover := le_ceil32_add_expandBy evm.memory.size ranges r hr hnz
  have aligned := ceil32_add_expandBy_mod evm.memory.size ranges
  have above := le_ceil32 evm.memory.size
  have below : ceil32 evm.memory.size < evm.memory.size + 32 := by
    unfold ceil32 WORD_BYTES
    split <;> omega
  -- Both sums are multiples of 32 less than 32 apart, so the size was already rounded.
  omega

/-- After a charge for gas and memory, memory holds every range that is not empty.

Memory must start at a size that is a multiple of 32, as every frame keeps it. -/
theorem le_size_chargeGasAndMemory {evm after : Evm fork Meter} {cost : Nat}
    {ranges : List (U256 × U256)} (hmod : evm.memory.size % 32 = 0)
    (h : chargeGasAndMemory evm cost ranges = .ok after) :
    ∀ r ∈ ranges, r.2 ≠ 0 → r.1.toNat + r.2.toNat ≤ after.memory.size :=
  le_size_chargeGasAndMemory_of_mod (size_chargeGasAndMemory_mod hmod h) h

/-- A write of the range that a charge for gas and memory covers keeps the size of memory.

The charge must leave the size a multiple of 32.

The value must have as many bytes as the range has. -/
theorem size_memoryWrite_chargeGasAndMemory {evm after : Evm fork Meter} {cost : Nat}
    {start size : U256} {value : ByteArray} (hmod : after.memory.size % 32 = 0)
    (h : chargeGasAndMemory evm cost [(start, size)] = .ok after)
    (hsize : value.size = size.toNat) :
    (memoryWrite after.memory start.toNat value).size = after.memory.size :=
  size_memoryWrite_of_fit fun hz =>
    hsize ▸ le_size_chargeGasAndMemory_of_mod hmod h (start, size) (by simp)
      (fun e => hz (by simp only at e; rw [hsize, e]; rfl))

/-- A write of the range that a charge for gas and memory covers keeps the size a multiple of 32.

The value must have as many bytes as the range has. -/
theorem size_memoryWrite_chargeGasAndMemory_mod {evm after : Evm fork Meter} {cost : Nat}
    {start size : U256} {value : ByteArray} (hmod : evm.memory.size % 32 = 0)
    (h : chargeGasAndMemory evm cost [(start, size)] = .ok after)
    (hsize : value.size = size.toNat) :
    (memoryWrite after.memory start.toNat value).size % 32 = 0 := by
  have aligned := size_chargeGasAndMemory_mod hmod h
  rw [size_memoryWrite_chargeGasAndMemory aligned h hsize]
  exact aligned

/-- A charge for gas and memory keeps every byte of memory. -/
theorem byteAtOrZero_chargeGasAndMemory {evm after : Evm fork Meter} {cost : Nat}
    {ranges : List (U256 × U256)} (h : chargeGasAndMemory evm cost ranges = .ok after) (i : Nat) :
    byteAtOrZero after.memory i = byteAtOrZero evm.memory i := by
  rw [memory_chargeGasAndMemory h, byteAtOrZero_memoryExtend]

/-! ## Rules for a relation across the steps that write memory -/

/-- The rules for a relation `R` to hold of each successful step that writes memory. -/
structure MemoryRules (R : Evm fork Meter → Evm fork Meter → Prop) : Prop
    extends ContextRules R where
  /-- A charge for gas and memory keeps the relation. -/
  grow : ∀ {a b : Evm fork Meter} {cost : Nat} {ranges : List (U256 × U256)},
    chargeGasAndMemory a cost ranges = .ok b → R a b
  /-- Two frames with the same message, state, substate, code, meter and error are related.

  The size of memory must stay the same when the size before is a multiple of 32. -/
  write : ∀ {a b}, SameContext a b → b.gas = a.gas → b.error = a.error →
    (a.memory.size % 32 = 0 → b.memory.size = a.memory.size) → R a b

/-- Keeping the message, state, substate and code meets the rules of a step that writes memory. -/
theorem MemoryRules.sameContext : MemoryRules (SameContext (fork := fork) (Meter := Meter)) where
  toContextRules := ContextRules.sameContext
  grow := chargeGasAndMemory_sameContext
  write same _ _ _ := same

/-- Keeping the size of memory a multiple of 32 meets the rules of a step that writes memory. -/
theorem MemoryRules.alignedMemorySize :
    MemoryRules (fun a b : Evm fork Meter => a.memory.size % 32 = 0 → b.memory.size % 32 = 0) where
  trans hab hbc ha := hbc (hab ha)
  keep _ _ _ memory ha := by rw [memory]; exact ha
  charge h ha := by rw [memory_chargeGas h]; exact ha
  grow h ha := size_chargeGasAndMemory_mod ha h
  write _ _ _ size ha := by rw [size ha]; exact ha

/-- A related step, then a step that keeps the context, meter and error, is related.

The second step keeps the message, state, substate, code, meter and error.

It keeps the size of memory when that size is a multiple of 32. -/
theorem MemoryRules.postWrite {R : Evm fork Meter → Evm fork Meter → Prop}
    (rules : MemoryRules R) {a b c : Evm fork Meter} (hab : R a b)
    (same : SameContext b c := by exact ⟨rfl, rfl, rfl, rfl⟩) (gas : c.gas = b.gas := by rfl)
    (error : c.error = b.error := by rfl)
    (size : b.memory.size % 32 = 0 → c.memory.size = b.memory.size) : R a c :=
  rules.trans hab (rules.write same gas error size)

/-! ## The size of memory after a step -/

/-- The size of memory is a multiple of 32 after a step that gives `result`.

Either the next frame has such a size, or each frame that the resume gives has it.

The resume must give it from every frame that ends the message, whatever its memory. -/
def StepResult.MemoryAligned : StepResult fork Meter → Prop
  | .next evm => evm.memory.size % 32 = 0
  | .child _ _ resume => ∀ child after, resume child = .ok after → after.memory.size % 32 = 0

/-- The rest of an instruction that keeps its reads keeps the size of memory a multiple of 32.

The rest must keep it, and so must the frame that a halt starts from. -/
theorem memoryAligned_keepReads {evm : Evm fork Meter}
    {rest : Except EvmError (StepResult fork Meter)} {result : StepResult fork Meter}
    (hmod : evm.memory.size % 32 = 0) (hrest : ∀ r, rest = .ok r → r.MemoryAligned)
    (h : keepReads evm .next rest = .ok result) : result.MemoryAligned := by
  rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
  · exact hrest _ h
  · exact hmod

end EthLib.Execution.Evm
