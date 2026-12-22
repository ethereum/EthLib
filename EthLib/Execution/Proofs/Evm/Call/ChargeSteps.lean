module

public import EthLib.Execution.Proofs.Evm.Instructions.Static

/-!
# Proofs: a relation that each charge of execution gas keeps holds of most instructions

Most instructions change a frame only by pops, pushes, accesses, records of reads and charges.

A few also write transient storage, set a vouch or append a log.

A relation of two frames may hold of each of these parts, and be transitive.

Then it holds of each instruction of the stack, of the program counter and of memory.

So it does of each read of the environment or of another account, and of SLOAD.

So it does of TLOAD, TSTORE, VOUCH, each LOG, RETURN and the step before REVERT.

It also holds of each instruction of a frame transaction but APPROVE.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- The rules for a relation `R` of two frames to hold of each step that charges only execution gas.

It must be transitive.

It must hold of each part of such an instruction. -/
structure ChargeRules (R : Evm fork Meter → Evm fork Meter → Prop) : Prop where
  /-- The relation is transitive. -/
  trans : ∀ {a b c}, R a b → R b c → R a c
  /-- A step that only adds reads and accesses, and keeps the meter and the error, keeps it.

  It must also keep the size of memory when that size is a multiple of 32.

  Pops, pushes, moves of the program counter, writes inside memory and a halt are such steps. -/
  static : ∀ {a b}, StaticStep a b → b.gas = a.gas → b.error = a.error →
    (a.memory.size % 32 = 0 → b.memory.size = a.memory.size) → R a b
  /-- A charge of execution gas keeps the relation. -/
  charge : ∀ {a : Evm fork Meter} {gas : Meter} {amount : Nat},
    GasMeter.charge a.gas amount = .ok gas → R a { a with gas }
  /-- A charge of a price and of the growth of memory, then that growth, keeps the relation. -/
  chargeMemory : ∀ {a b : Evm fork Meter} {cost : Nat} {ranges : List (U256 × U256)},
    chargeGasAndMemory a cost ranges = .ok b → R a b
  /-- A write of transient storage keeps the relation. -/
  tstore : ∀ (evm : Evm fork Meter) (address : Address) (key : Bytes32) (value : U256),
    R evm { evm with state := evm.state.setTransientStorage address key value }
  /-- A write to vouch storage at any address keeps the relation. -/
  vouch : ∀ (evm : Evm fork Meter) (address : Address) (key : Bytes32) (value : U256),
    R evm { evm with state := evm.state.setVouchStorage address key value }
  /-- A log appended to both lists of logs keeps the relation. -/
  log : ∀ (evm : Evm fork Meter) (log : Blocks.Log),
    R evm { evm with
      substate := { evm.substate with
        logs := evm.substate.logs.push log
        simulatedLogs := evm.substate.simulatedLogs.push log } }

namespace ChargeRules

variable {R : Evm fork Meter → Evm fork Meter → Prop}

/-! ## The parts of an instruction -/

/-- Every frame is related to itself. -/
theorem refl (rules : ChargeRules R) (evm : Evm fork Meter) : R evm evm :=
  rules.static (.refl evm) rfl rfl fun _ => rfl

/-- A related step followed by a step that keeps the context, the meter and the error is related.

That second step keeps the message, the state, the substate, the code, the meter and the error.

It keeps the size of memory when that size is a multiple of 32. -/
theorem post (rules : ChargeRules R) {a b c : Evm fork Meter} (hab : R a b)
    (same : SameContext b c := by exact ⟨rfl, rfl, rfl, rfl⟩) (gas : c.gas = b.gas := by rfl)
    (error : c.error = b.error := by rfl)
    (size : b.memory.size % 32 = 0 → c.memory.size = b.memory.size := by exact fun _ => rfl) :
    R a c :=
  rules.trans hab (rules.static (.of_sameContext same) gas error size)

/-- The rules for a charge of execution gas give the rules for a step that keeps the context. -/
theorem toContext (rules : ChargeRules R) : ContextRules R where
  trans := rules.trans
  keep same gas error memory :=
    rules.static (.of_sameContext same) gas error fun _ => by rw [memory]
  charge h := by
    obtain ⟨_, hc, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact rules.charge hc

/-- The rules for a charge of execution gas give those for a step that grows or writes memory. -/
theorem toMemory (rules : ChargeRules R) : MemoryRules R where
  toContextRules := rules.toContext
  grow := rules.chargeMemory
  write same gas error size := rules.static (.of_sameContext same) gas error size

/-- A pop keeps the relation. -/
theorem popWord_keeps (rules : ChargeRules R) {evm after : Evm fork Meter} {x : U256}
    (h : popWord evm = .ok (x, after)) : R evm after :=
  rules.toContext.popWord_keeps h

/-- A push keeps the relation. -/
theorem pushWord_keeps (rules : ChargeRules R) {evm after : Evm fork Meter} {x : U256}
    (h : pushWord evm x = .ok after) : R evm after :=
  rules.toContext.pushWord_keeps h

/-- A charge of execution gas keeps the relation. -/
theorem chargeGas_keeps (rules : ChargeRules R) {evm after : Evm fork Meter} {amount : Nat}
    (h : chargeGas evm amount = .ok after) : R evm after :=
  rules.toContext.charge h

/-- A charge of a price and of the growth of memory keeps the relation. -/
theorem chargeGasAndMemory_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    {cost : Nat} {ranges : List (U256 × U256)}
    (h : chargeGasAndMemory evm cost ranges = .ok after) : R evm after :=
  rules.chargeMemory h

/-- An access to an address keeps the relation. -/
theorem accessAddress_keeps (rules : ChargeRules R) (evm : Evm fork Meter) (address : Address) :
    R evm (accessAddress evm address).2 := by
  obtain ⟨_, h⟩ := accessAddress_snd evm address
  exact rules.static (staticStep_accessAddress evm address) (by rw [h]) (by rw [h])
    fun _ => by rw [h]

/-- An access to a slot keeps the relation. -/
theorem accessStorageKey_keeps (rules : ChargeRules R) (evm : Evm fork Meter) (address : Address)
    (key : Bytes32) : R evm (accessStorageKey evm address key).2 := by
  obtain ⟨_, h⟩ := accessStorageKey_snd evm address key
  exact rules.static (staticStep_accessStorageKey evm address key) (by rw [h]) (by rw [h])
    fun _ => by rw [h]

/-- A record of the read of an account keeps the relation. -/
theorem recordAccountRead_keeps (rules : ChargeRules R) (evm : Evm fork Meter)
    (address : Address) : R evm (recordAccountRead evm address) :=
  rules.static (staticStep_recordAccountRead evm address) rfl rfl fun _ => rfl

/-- The rules for a charge of execution gas give those for a step that reads another account. -/
theorem toAccount (rules : ChargeRules R) : AccountRules R where
  toMemoryRules := rules.toMemory
  access := rules.accessAddress_keeps
  record := rules.recordAccountRead_keeps

/-- A record of the read of a slot keeps the relation. -/
theorem recordStorageRead_keeps (rules : ChargeRules R) (evm : Evm fork Meter)
    (address : Address) (key : Bytes32) : R evm (recordStorageRead evm address key) :=
  rules.static (staticStep_recordStorageRead evm address key) rfl rfl fun _ => rfl

/-- The pops of the topics of a log keep the relation. -/
theorem popTopics_keeps (rules : ChargeRules R) {evm after : Evm fork Meter} {n : Nat}
    {topics : List Bytes32} (h : popTopics evm n = .ok (topics, after)) : R evm after := by
  induction n generalizing evm topics with
  | zero =>
    cases h
    exact rules.refl _
  | succ k ih =>
    obtain ⟨⟨_, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact rules.trans (rules.popWord_keeps h1) (ih h2)

/-! ## The instructions that read and write only the stack, and KECCAK256 -/

/-- An instruction with one operand keeps the relation. -/
theorem unaryOp_keeps (rules : ChargeRules R) {cost : Nat} {f : U256 → U256}
    {evm after : Evm fork Meter} (h : unaryOp cost f evm = .ok after) :
    R evm after :=
  rules.toContext.unaryOp_keeps h

/-- An instruction with two operands keeps the relation. -/
theorem binaryOp_keeps (rules : ChargeRules R) {cost : Nat} {f : U256 → U256 → U256}
    {evm after : Evm fork Meter} (h : binaryOp cost f evm = .ok after) :
    R evm after :=
  rules.toContext.binaryOp_keeps h

/-- An instruction with three operands keeps the relation. -/
theorem ternaryOp_keeps (rules : ChargeRules R) {cost : Nat} {f : U256 → U256 → U256 → U256}
    {evm after : Evm fork Meter} (h : ternaryOp cost f evm = .ok after) :
    R evm after :=
  rules.toContext.ternaryOp_keeps h

/-- POP keeps the relation. -/
theorem popStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : popStep evm = .ok after) : R evm after :=
  rules.toContext.popStep_keeps h

/-- PUSHn keeps the relation. -/
theorem pushN_keeps (rules : ChargeRules R) {n : Fin 33} {evm after : Evm fork Meter}
    (h : pushN n evm = .ok after) : R evm after :=
  rules.toContext.pushN_keeps h

/-- DUPn keeps the relation. -/
theorem dupN_keeps (rules : ChargeRules R) {n : Fin 16} {evm after : Evm fork Meter}
    (h : dupN n evm = .ok after) : R evm after :=
  rules.toContext.dupN_keeps h

/-- SWAPn keeps the relation. -/
theorem swapN_keeps (rules : ChargeRules R) {n : Fin 16} {evm after : Evm fork Meter}
    (h : swapN n evm = .ok after) : R evm after :=
  rules.toContext.swapN_keeps h

/-- DUPN keeps the relation. -/
theorem dupnStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : dupnStep evm = .ok after) : R evm after :=
  rules.toContext.dupnStep_keeps h

/-- SWAPN keeps the relation. -/
theorem swapnStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : swapnStep evm = .ok after) : R evm after :=
  rules.toContext.swapnStep_keeps h

/-- EXCHANGE keeps the relation. -/
theorem exchangeStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : exchangeStep evm = .ok after) : R evm after :=
  rules.toContext.exchangeStep_keeps h

/-- EXP keeps the relation. -/
theorem expStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : expStep fork evm = .ok after) : R evm after :=
  rules.toContext.expStep_keeps h

/-- KECCAK256 keeps the relation. -/
theorem keccak256Step_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : keccak256Step evm = .ok after) : R evm after :=
  rules.toMemory.keccak256Step_keeps h

/-- Each instruction that reads and writes only the stack, and KECCAK256, keeps the relation. -/
theorem stackOnlyStep_keeps (rules : ChargeRules R) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter}
    (hf : stackOnlyStep fork op = some f) (h : f evm = .ok after) : R evm after :=
  rules.toMemory.stackOnlyStep_keeps hf h

/-! ## The instructions that move or read the program counter, and STOP -/

/-- An instruction that reads the frame keeps the relation. -/
theorem readFrame_keeps (rules : ChargeRules R) {cost : Nat} {value : Evm fork Meter → U256}
    {evm after : Evm fork Meter} (h : readFrame cost value evm = .ok after) :
    R evm after :=
  rules.toContext.readFrame_keeps h

/-- An instruction that reads a number of the environment keeps the relation. -/
theorem readNumber_keeps (rules : ChargeRules R) {cost : Nat} {value : Evm fork Meter → Nat}
    {evm after : Evm fork Meter} (h : readNumber cost value evm = .ok after) :
    R evm after :=
  rules.readFrame_keeps (readFrame_of_readNumber h)

/-- JUMP keeps the relation. -/
theorem jumpStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : jumpStep evm = .ok after) : R evm after :=
  rules.toContext.jumpStep_keeps h

/-- JUMPI keeps the relation. -/
theorem jumpiStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : jumpiStep evm = .ok after) : R evm after :=
  rules.toContext.jumpiStep_keeps h

/-- JUMPDEST keeps the relation. -/
theorem jumpdestStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : jumpdestStep evm = .ok after) : R evm after :=
  rules.toContext.jumpdestStep_keeps h

/-- Each instruction of control flow keeps the relation. -/
theorem controlFlowStep_keeps (rules : ChargeRules R) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter}
    (hf : controlFlowStep op = some f) (h : f evm = .ok after) : R evm after :=
  rules.toContext.controlFlowStep_keeps hf h

/-! ## The instructions that move bytes to or from memory -/

/-- MLOAD keeps the relation. -/
theorem mloadStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : mloadStep evm = .ok after) : R evm after :=
  rules.toMemory.mloadStep_keeps h

/-- MSTORE keeps the relation. -/
theorem mstoreStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : mstoreStep evm = .ok after) : R evm after :=
  rules.toMemory.mstoreStep_keeps h

/-- MSTORE8 keeps the relation. -/
theorem mstore8Step_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : mstore8Step evm = .ok after) : R evm after :=
  rules.toMemory.mstore8Step_keeps h

/-- MCOPY keeps the relation. -/
theorem mcopyStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : mcopyStep evm = .ok after) : R evm after :=
  rules.toMemory.mcopyStep_keeps h

/-- CALLDATALOAD keeps the relation. -/
theorem calldataloadStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : calldataloadStep evm = .ok after) : R evm after :=
  rules.toContext.calldataloadStep_keeps h

/-- A copy to memory keeps the relation. -/
theorem copyToMemory_keeps (rules : ChargeRules R) {base : Nat} {source : ByteArray}
    {evm after : Evm fork Meter} (h : copyToMemory base source evm = .ok after) :
    R evm after :=
  rules.toMemory.copyToMemory_keeps h

/-- RETURNDATACOPY keeps the relation. -/
theorem returndatacopyStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : returndatacopyStep evm = .ok after) : R evm after :=
  rules.toMemory.returndatacopyStep_keeps h

/-- Each instruction that moves bytes to or from memory keeps the relation. -/
theorem memoryDataStep_keeps (rules : ChargeRules R) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter}
    (hf : memoryDataStep op = some f) (h : f evm = .ok after) : R evm after :=
  rules.toMemory.memoryDataStep_keeps hf h

/-! ## RETURN and REVERT -/

/-- A halt with output keeps the relation. -/
theorem haltWithOutput_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : haltWithOutput evm = .ok after) : R evm after := by
  obtain ⟨_, _, _, _, _, h1, h2, h3, rfl⟩ := haltWithOutput_eq_ok h
  exact rules.post (rules.trans (rules.popWord_keeps h1)
    (rules.trans (rules.popWord_keeps h2) (rules.chargeGasAndMemory_keeps h3)))

/-- RETURN keeps the relation.

REVERT stops its frame with its own error, after a step that keeps the relation. -/
theorem returnOpStep_keeps (rules : ChargeRules R) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter} (hf : returnOpStep fork op = some f)
    (h : f evm = .ok after) :
    R evm after ∨ ∃ mid, R evm mid ∧ mid.running = false ∧
      after = { mid with error := some .revert } := by
  cases op <;> simp only [returnOpStep, Option.some.injEq, reduceCtorEq] at hf
  · subst hf
    exact .inl (rules.haltWithOutput_keeps h)
  · split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      obtain ⟨mid, h1, rfl⟩ := revertStep_eq_ok h
      -- REVERT stops the frame with the revert error.
      refine .inr ⟨mid, rules.haltWithOutput_keeps h1, ?_, rfl⟩
      obtain ⟨_, _, _, _, _, -, -, -, rfl⟩ := haltWithOutput_eq_ok h1
      rfl
    · cases hf

/-! ## The instructions that read the environment -/

/-- BLOCKHASH keeps the relation. -/
theorem blockhashStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : blockhashStep evm = .ok after) : R evm after :=
  rules.toContext.blockhashStep_keeps h

/-- BLOBHASH keeps the relation. -/
theorem blobhashStep_keeps (rules : ChargeRules R) {hf : .dencun ≤ fork}
    {evm after : Evm fork Meter} (h : blobhashStep hf evm = .ok after) :
    R evm after :=
  rules.toContext.blobhashStep_keeps h

/-- Each instruction that reads the environment keeps the relation. -/
theorem environmentStep_keeps (rules : ChargeRules R) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter}
    (hf : environmentStep fork op = some f) (h : f evm = .ok after) : R evm after :=
  rules.toContext.environmentStep_keeps hf h

/-! ## The instructions that read another account -/

/-- BALANCE keeps the relation. -/
theorem balanceStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : balanceStep evm = .ok after) : R evm after :=
  rules.toAccount.balanceStep_keeps h

/-- EXTCODESIZE keeps the relation. -/
theorem extcodesizeStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : extcodesizeStep evm = .ok after) : R evm after :=
  rules.toAccount.extcodesizeStep_keeps h

/-- EXTCODECOPY keeps the relation. -/
theorem extcodecopyStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : extcodecopyStep evm = .ok after) : R evm after :=
  rules.toAccount.extcodecopyStep_keeps h

/-- EXTCODEHASH keeps the relation. -/
theorem extcodehashStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : extcodehashStep evm = .ok after) : R evm after :=
  rules.toAccount.extcodehashStep_keeps h

/-- Each instruction that reads another account keeps the relation. -/
theorem accountStep_keeps (rules : ChargeRules R) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter}
    (hf : accountStep fork op = some f) (h : f evm = .ok after) : R evm after :=
  rules.toAccount.accountStep_keeps hf h

/-! ## The instructions that use storage -/

/-- SLOAD keeps the relation. -/
theorem sloadStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : sloadStep evm = .ok after) : R evm after := by
  obtain ⟨⟨word, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.post (rules.trans (rules.popWord_keeps h1)
    (rules.trans (rules.accessStorageKey_keeps _ _ _)
      (rules.trans (rules.chargeGas_keeps h2)
        (rules.trans (rules.recordStorageRead_keeps _ _ _) (rules.pushWord_keeps h3)))))

/-! ## Transient and vouch storage -/

/-- TLOAD keeps the relation. -/
theorem tloadStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : tloadStep evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.post (rules.trans (rules.popWord_keeps h1)
    (rules.trans (rules.chargeGas_keeps h2) (rules.pushWord_keeps h3)))

/-- TSTORE keeps the relation. -/
theorem tstoreStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : tstoreStep evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    exact rules.post (rules.trans (rules.popWord_keeps h1) (rules.trans (rules.popWord_keeps h2)
      (rules.trans (rules.chargeGas_keeps h3) (rules.tstore _ _ _ _))))

/-- VOUCH keeps the relation. -/
theorem vouchStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : vouchStep evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    exact rules.post (rules.trans (rules.popWord_keeps h1) (rules.trans (rules.popWord_keeps h2)
      (rules.trans (rules.chargeGas_keeps h3) (rules.vouch _ _ _ _))))

/-- TLOAD, TSTORE and VOUCH keep the relation. -/
theorem transientStorageStep_keeps (rules : ChargeRules R) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter}
    (hf : transientStorageStep fork op = some f) (h : f evm = .ok after) :
    R evm after := by
  cases op <;> simp only [transientStorageStep, reduceCtorEq] at hf
  case tload =>
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact rules.tloadStep_keeps h
    · cases hf
  case tstore =>
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact rules.tstoreStep_keeps h
    · cases hf
  case vouch =>
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact rules.vouchStep_keeps h
    · cases hf

/-! ## The LOG instructions -/

/-- LOGn keeps the relation. -/
theorem logStep_keeps (rules : ChargeRules R) {n : Nat} {evm after : Evm fork Meter}
    (h : logStep n evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  split at h
  · cases h
  · cases h
    exact rules.post (rules.trans (rules.popWord_keeps h1) (rules.trans (rules.popWord_keeps h2)
      (rules.trans (rules.popTopics_keeps h3)
        (rules.trans (rules.chargeGasAndMemory_keeps h4) (rules.log _ _)))))

/-- Each LOG instruction keeps the relation. -/
theorem logOpStep_keeps (rules : ChargeRules R) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {evm after : Evm fork Meter}
    (hf : logOpStep op = some f) (h : f evm = .ok after) : R evm after := by
  cases op <;> simp only [logOpStep, Option.some.injEq, reduceCtorEq] at hf
  case log =>
    subst hf
    exact rules.logStep_keeps h

/-! ## The instructions of a frame transaction other than APPROVE -/

/-- TXPARAM keeps the relation. -/
theorem txparamStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : txparamStep evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.post (rules.trans (rules.popWord_keeps h1)
    (rules.trans (rules.chargeGas_keeps h2) (rules.pushWord_keeps h3)))

/-- Each read of two words keeps the relation. -/
theorem twoWordRead_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : framedataloadStep evm = .ok after ∨ frameparamStep evm = .ok after) :
    R evm after := by
  rcases h with h | h <;>
  · obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact rules.post (rules.trans (rules.popWord_keeps h1) (rules.trans (rules.popWord_keeps h2)
      (rules.trans (rules.chargeGas_keeps h3) (rules.pushWord_keeps h4))))

/-- HASCLAIM keeps the relation. -/
theorem hasclaimStep_keeps (rules : ChargeRules R) {evm after : Evm fork Meter}
    (h : hasclaimStep evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.post (rules.trans (rules.popWord_keeps h1) (rules.trans (rules.popWord_keeps h2)
    (rules.trans (rules.popWord_keeps h3)
      (rules.trans (rules.chargeGasAndMemory_keeps h4) (rules.pushWord_keeps h5)))))

/-- A copy to memory of four words of operands keeps the relation. -/
theorem fourWordCopy_keeps (rules : ChargeRules R) {base source} {evm after : Evm fork Meter}
    (h : frameCopy base source evm = .ok after) :
    R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  refine rules.post (rules.trans (rules.popWord_keeps h1) (rules.trans (rules.popWord_keeps h2)
    (rules.trans (rules.popWord_keeps h3) (rules.trans (rules.popWord_keeps h4)
      (rules.chargeGasAndMemory_keeps h5)))))
    (size := fun hmod => size_memoryWrite_chargeGasAndMemory hmod h5 ?_)
  -- A frame copy pads its window to the size.
  simp [size_bufferBytes]

/-- Each instruction of a frame transaction but APPROVE keeps the relation. -/
theorem frameStep_keeps_of_ne_approve (rules : ChargeRules R) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hf : frameStep fork op = some f) (hop : op ≠ .approve) (h : f evm = .ok after) :
    R evm after := by
  unfold frameStep at hf
  split at hf
  · cases op <;>
      simp only [Option.some.injEq, reduceCtorEq] at hf <;>
      subst hf
    case approve => exact absurd rfl hop
    case txparam => exact rules.txparamStep_keeps h
    case framedataload => exact rules.twoWordRead_keeps (.inl h)
    case frameparam => exact rules.twoWordRead_keeps (.inr h)
    case hasclaim => exact rules.hasclaimStep_keeps h
    all_goals exact rules.fourWordCopy_keeps h
  · cases hf

end ChargeRules

end EthLib.Execution.Evm
