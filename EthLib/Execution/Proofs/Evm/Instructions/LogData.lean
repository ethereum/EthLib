module

public import EthLib.Execution.Evm.Instructions.LogData
public import EthLib.Execution.Proofs.Evm.Gas.StateGas
public import EthLib.Execution.Proofs.Evm.Machine.Memory
public import EthLib.Execution.Proofs.Evm.Step

/-!
# Proofs: `Evm.Instructions.LogData`

A LOG instruction appends exactly one log to the logs of the substate.

That log has the address of the current account and as many topics as the opcode names.

The message, the state and the rest of the substate stay as they are.

A LOG instruction never succeeds in a static frame.

With its operands on the stack, it pays before it checks for a static frame, at any gas meter.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork Hash32 U256 byteAtOrZero byteAtOrZero_of_size_le)
open EthLib.Execution.Blocks (Log)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

omit [GasMeter Meter] in
/-- Popping topics gives as many topics as asked, and keeps the context of the frame. -/
theorem popTopics_eq_ok {evm after : Evm fork Meter} {n : Nat} {topics : List Hash32}
    (h : popTopics evm n = .ok (topics, after)) :
    topics.length = n ∧ SameContext evm after := by
  induction n generalizing evm topics with
  | zero =>
    cases h
    exact ⟨rfl, SameContext.refl _⟩
  | succ k ih =>
    obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨ts, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    cases h
    obtain ⟨hlen, hctx⟩ := ih h2
    exact ⟨by simp [hlen], (popWord_sameContext h1).trans hctx⟩

/-- LOGn appends one log of the current account with `n` topics.

It keeps the message, the code and the state of the frame. -/
theorem logStep_eq_ok {n : Nat} {evm after : Evm fork Meter} (h : logStep n evm = .ok after) :
    ∃ log : Log, log.address = evm.message.currentTarget ∧ log.topics.length = n ∧
      after.message = evm.message ∧ after.code = evm.code ∧ after.state = evm.state ∧
      after.substate = { evm.substate with
        logs := evm.substate.logs.push log
        simulatedLogs := evm.substate.simulatedLogs.push log } := by
  obtain ⟨⟨st, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨sz, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨topics, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨hlen, c3⟩ := popTopics_eq_ok h3
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans c3).trans
    (chargeGasAndMemory_sameContext h4)
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · cases h
    refine ⟨⟨e4.message.currentTarget, topics, memoryReadBytes e4.memory st.toNat sz.toNat⟩,
      by rw [c.message], hlen, c.message, c.code, c.state, ?_⟩
    simp only [advance, c.substate]

/-- LOGn never succeeds in a static frame. -/
theorem logStep_ne_ok_of_isStatic {n : Nat} {evm after : Evm fork Meter}
    (static : evm.message.isStatic = true) : logStep n evm ≠ .ok after := by
  intro h
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popTopics_eq_ok h3).2).trans (chargeGasAndMemory_sameContext h4)
  simp [c.message, static, throw, throwThe, MonadExceptOf.throw] at h

omit [GasMeter Meter] in
/-- Popping topics keeps memory. -/
theorem popTopics_memory {evm after : Evm fork Meter} {n : Nat} {topics : List Hash32}
    (h : popTopics evm n = .ok (topics, after)) : after.memory = evm.memory := by
  induction n generalizing evm topics with
  | zero =>
    cases h
    rfl
  | succ k ih =>
    obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨ts, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    cases h
    rw [ih h2, (popWord_eq_ok h1).2.1]

/-- LOGn appends one log whose data is the range of memory it names.

The data has `size` bytes, and each is the byte of memory at its place from `start`.

Memory must start at a size that is a multiple of 32. -/
theorem logStep_data {n : Nat} {evm after : Evm fork Meter} {start size : U256}
    {rest : List U256} (hstack : evm.stack.val = start :: size :: rest)
    (hmod : evm.memory.size % 32 = 0) (h : logStep n evm = .ok after) :
    ∃ log : Log, after.substate.logs = evm.substate.logs.push log ∧
      log.data.size = size.toNat ∧ ∀ i,
        byteAtOrZero log.data i =
          if i < size.toNat then byteAtOrZero evm.memory (start.toNat + i) else 0 := by
  obtain ⟨⟨st, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨sz, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨topics, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨s1, m1, -⟩ := popWord_eq_ok h1
  obtain ⟨s2, m2, -⟩ := popWord_eq_ok h2
  rw [hstack] at s1
  obtain ⟨rfl, r1⟩ := List.cons.inj s1
  rw [← r1] at s2
  obtain ⟨rfl, -⟩ := List.cons.inj s2
  have c := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popTopics_eq_ok h3).2).trans (chargeGasAndMemory_sameContext h4)
  have hm3 : e3.memory = evm.memory := by rw [popTopics_memory h3, m2, m1]
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · cases h
    refine ⟨⟨e4.message.currentTarget, topics,
      memoryReadBytes e4.memory start.toNat size.toNat⟩, by simp only [advance, c.substate], ?_⟩
    by_cases hz : size = 0
    · subst hz
      have he : memoryReadBytes e4.memory start.toNat (0 : U256).toNat = .empty := by
        simp [memoryReadBytes]
      simp only [he]
      refine ⟨rfl, fun i => ?_⟩
      rw [byteAtOrZero_of_size_le (by simp), ite_eq_right_iff.mpr (fun hi => absurd hi (by simp))]
    · have fit := le_size_chargeGasAndMemory (by rw [hm3]; exact hmod) h4 (start, size)
        (by simp) hz
      simp only at fit
      refine ⟨size_memoryReadBytes fit, fun i => ?_⟩
      rw [byteAtOrZero_memoryReadBytes fit, byteAtOrZero_chargeGasAndMemory h4, hm3]

/-- LOGn keeps the size of memory a multiple of 32. -/
theorem size_logStep_mod {n : Nat} {evm after : Evm fork Meter}
    (hmod : evm.memory.size % 32 = 0) (h : logStep n evm = .ok after) :
    after.memory.size % 32 = 0 := by
  obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
  have m4 := size_chargeGasAndMemory_mod (by
    rw [popTopics_memory h3, (popWord_eq_ok h2).2.1, (popWord_eq_ok h1).2.1]; exact hmod) h4
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  · cases h
    exact m4

/-- Each LOG instruction keeps the size of memory a multiple of 32. -/
theorem size_logOpStep_mod {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : logOpStep op = some step) {evm after : Evm fork Meter}
    (hmod : evm.memory.size % 32 = 0) (h : step evm = .ok after) :
    after.memory.size % 32 = 0 := by
  cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hstep
  subst hstep
  exact size_logStep_mod hmod h

/-! ## Execution from the stack operands -/

omit [GasMeter Meter] in
private theorem popWord_of_cons {evm : Evm fork Meter} {word : U256} {rest : List U256}
    (stack : evm.stack.val = word :: rest) :
    popWord evm = .ok (word, { evm with stack := ⟨rest, by
      have bounded := evm.stack.property
      rw [stack, List.length_cons] at bounded
      omega⟩ }) := by
  have full : evm.stack = ⟨word :: rest, stack ▸ evm.stack.property⟩ := Subtype.ext stack
  simp [popWord, full, Stack.pop, bind, Except.bind, pure, Except.pure]

omit [GasMeter Meter] in
private theorem popWord_of_nil {evm : Evm fork Meter} (stack : evm.stack.val = []) :
    popWord evm = .error .stackUnderflow := by
  have empty : evm.stack = ⟨[], stack ▸ evm.stack.property⟩ := Subtype.ext stack
  simp [popWord, empty, Stack.pop, bind, Except.bind]

omit [GasMeter Meter] in
/-- The pops of the topics take the words on top of the stack, in order, as the topics. -/
theorem popTopics_append {evm : Evm fork Meter} {words rest : List U256}
    (h : evm.stack.val = words ++ rest) :
    popTopics evm words.length = .ok (words.map U256.toBeBytes, { evm with stack := ⟨rest, by
      have := evm.stack.property; rw [h] at this; simp at this; omega⟩ }) := by
  induction words generalizing evm with
  | nil =>
    simp only [List.nil_append] at h
    simp only [popTopics, List.map_nil, List.length_nil]
    rcases evm with ⟨pc, ⟨l, hl⟩⟩
    simp only at h
    subst h
    rfl
  | cons w words ih =>
    simp only [List.cons_append] at h
    have hs : evm.stack = ⟨w :: (words ++ rest), h ▸ evm.stack.property⟩ := Subtype.ext h
    simp only [List.length_cons, popTopics, popWord, hs, Stack.pop, bind, Except.bind, pure,
      Except.pure]
    rw [ih (evm := { evm with stack := ⟨words ++ rest, _⟩ }) rfl]
    rfl

omit [GasMeter Meter] in
private theorem popTopics_of_length_lt {evm : Evm fork Meter} {n : Nat}
    (short : evm.stack.val.length < n) : popTopics evm n = .error .stackUnderflow := by
  induction n generalizing evm with
  | zero => omega
  | succ k ih =>
    match full : evm.stack.val with
    | [] => simp [popTopics, popWord_of_nil full, bind, Except.bind]
    | word :: rest =>
      rw [full, List.length_cons] at short
      have short' : rest.length < k := by omega
      rw [popTopics, popWord_of_cons full]
      simp only [bind, Except.bind]
      rw [ih (show rest.length < k from short')]

/-- LOGn fails with a stack underflow on a stack of fewer than `n + 2` words.

That holds in any frame, whatever its gas. -/
theorem logStep_of_length_lt {n : Nat} {evm : Evm fork Meter}
    (short : evm.stack.val.length < n + 2) : logStep n evm = .error .stackUnderflow := by
  match full : evm.stack.val with
  | [] => simp [logStep, popWord_of_nil full, bind, Except.bind]
  | [start] =>
    rw [logStep, popWord_of_cons full]
    simp only [bind, Except.bind]
    rw [popWord_of_nil rfl]
  | start :: size :: rest =>
    rw [full] at short
    simp only [List.length_cons] at short
    have short' : rest.length < n := by omega
    rw [logStep, popWord_of_cons full]
    simp only [bind, Except.bind]
    rw [popWord_of_cons rfl]
    simp only
    rw [popTopics_of_length_lt (show rest.length < n from short')]

/-- With its operands on the stack, LOGn pays, then fails in a static frame.

It pays for the log and the growth of memory.

Otherwise it consumes its operands and appends its log.

The topics are the words below the range, top first; the data is read after memory grows. -/
theorem logStep_cons {evm : Evm fork Meter} {start size : U256}
    {words rest : List U256} (stack : evm.stack.val = start :: size :: (words ++ rest)) :
    logStep words.length evm = (do
      let growth := extendMemory evm.memory.size [(start, size)]
      let gas ← GasMeter.charge evm.gas (logCost words.length size + growth.cost)
      if evm.message.isStatic then throw .writeInStaticContext
      else
        let memory := memoryExtend evm.memory growth.expandBy
        let log : Log := ⟨evm.message.currentTarget, words.map U256.toBeBytes,
          memoryReadBytes memory start.toNat size.toNat⟩
        return { evm with
          stack := ⟨rest, by
            have bounded := evm.stack.property
            rw [stack, List.length_cons, List.length_cons, List.length_append] at bounded
            omega⟩
          gas
          memory
          pc := evm.pc + 1
          substate := { evm.substate with
            logs := evm.substate.logs.push log
            simulatedLogs := evm.substate.simulatedLogs.push log } }) := by
  rw [logStep, popWord_of_cons stack]
  simp only [bind, Except.bind]
  rw [popWord_of_cons rfl]
  simp only
  rw [popTopics_append rfl]
  simp only [chargeGasAndMemory, chargeGas, bind, Except.bind]
  cases charged : GasMeter.charge evm.gas
      (logCost words.length size + (extendMemory evm.memory.size [(start, size)]).cost) <;>
    cases static : evm.message.isStatic <;>
    simp [static, advance, pure, Except.pure]

/-- With its operands on the stack, LOGn fails with the error of a charge it cannot pay.

That holds in any frame, static or not. -/
theorem logStep_of_charge_eq_error {evm : Evm fork Meter} {start size : U256}
    {words rest : List U256} {e : EvmError}
    (stack : evm.stack.val = start :: size :: (words ++ rest))
    (short : GasMeter.charge evm.gas (logCost words.length size +
      (extendMemory evm.memory.size [(start, size)]).cost) = .error e) :
    logStep words.length evm = .error e := by
  rw [logStep_cons stack]
  simp [short, bind, Except.bind]

/-- With one counter of gas, LOGn fails out of gas when the frame holds less than its price.

The price is 375, 8 for each byte of data, 375 for each topic, and the growth of memory.

That holds in any frame, static or not. -/
theorem logStep_of_gas_lt {evm : Evm fork Nat} {start size : U256} {words rest : List U256}
    (stack : evm.stack.val = start :: size :: (words ++ rest))
    (short : evm.gas <
      logCost words.length size + (extendMemory evm.memory.size [(start, size)]).cost) :
    logStep words.length evm = .error .outOfGas :=
  logStep_of_charge_eq_error stack (by simp [GasMeter.charge, short])

/-- With the meter of Glamsterdam, LOGn fails out of gas when its execution gas left is short.

The price is the same as with one counter of gas, and the state gas does not pay it.

That holds in any frame, static or not. -/
theorem logStep_of_gasLeft_lt {evm : Evm fork StateGasMeter} {start size : U256}
    {words rest : List U256} (stack : evm.stack.val = start :: size :: (words ++ rest))
    (short : evm.gas.gasLeft <
      logCost words.length size + (extendMemory evm.memory.size [(start, size)]).cost) :
    logStep words.length evm = .error .outOfGas :=
  logStep_of_charge_eq_error stack (StateGasMeter.charge_eq_error_iff.mpr ⟨short, rfl⟩)

/-- Once LOGn with its operands on the stack is paid, it fails as a write in a static frame. -/
theorem logStep_of_isStatic {evm : Evm fork Meter} {start size : U256}
    {words rest : List U256} {after : Meter}
    (stack : evm.stack.val = start :: size :: (words ++ rest))
    (paid : GasMeter.charge evm.gas (logCost words.length size +
      (extendMemory evm.memory.size [(start, size)]).cost) = .ok after)
    (static : evm.message.isStatic = true) :
    logStep words.length evm = .error .writeInStaticContext := by
  rw [logStep_cons stack]
  simp [paid, bind, Except.bind, static, throw, throwThe, MonadExceptOf.throw]

end EthLib.Execution.Evm
