module

public import EthLib.Base.Proofs.Fork
public import EthLib.Execution.Evm.Instructions.AccountData
public import EthLib.Execution.Proofs.Evm.Machine.Memory
public import EthLib.Execution.Proofs.Evm.Step

/-!
# Proofs: `Evm.Instructions.AccountData`

This file covers the instructions that read another account.

It also covers the access to an address that they make.

From Berlin, an access is cold exactly when the transaction has not yet accessed the address.

The access warms the address, so a second access is warm.

Before Berlin, an access changes nothing.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256 byteAtOrZero toAddressMasked)
open EthLib.Execution.State (EMPTY_ACCOUNT)
open EthLib.Execution.State (TransactionState)

variable {fork : Fork} {Meter : Type}

/-- Before Berlin, an access is warm and leaves the frame as it is. -/
theorem accessAddress_of_lt_berlin (h : fork < .berlin) (evm : Evm fork Meter) (a : Address) :
    accessAddress evm a = (false, evm) := by
  have : ¬fork ≥ .berlin := Nat.not_le_of_lt h
  simp [accessAddress, this]

/-- From Berlin, an access is cold exactly when the transaction has not accessed the address. -/
theorem accessAddress_fst (h : fork ≥ .berlin) (evm : Evm fork Meter) (a : Address) :
    (accessAddress evm a).1 = decide (a ∉ evm.substate.accessedAddresses) := by
  simp [accessAddress, h]

/-- From Berlin, an access adds the address to the accessed addresses. -/
theorem mem_accessAddress (h : fork ≥ .berlin) (evm : Evm fork Meter) (a : Address) :
    a ∈ (accessAddress evm a).2.substate.accessedAddresses := by
  simp [accessAddress, h]

/-- A second access to the same address is warm. -/
theorem accessAddress_accessAddress_fst (evm : Evm fork Meter) (a : Address) :
    (accessAddress (accessAddress evm a).2 a).1 = false := by
  by_cases h : fork ≥ .berlin
  · simp [accessAddress, h]
  · simp [accessAddress, h]

/-- An access keeps the message, the state and every part of the substate but its addresses. -/
theorem accessAddress_snd (evm : Evm fork Meter) (a : Address) :
    ∃ accessed, (accessAddress evm a).2 =
      { evm with substate := { evm.substate with accessedAddresses := accessed } } := by
  unfold accessAddress
  split
  · exact ⟨_, rfl⟩
  · exact ⟨evm.substate.accessedAddresses, rfl⟩

/-- An access to an address changes only the substate, so the state stays exactly as it was. -/
theorem state_accessAddress (evm : Evm fork Meter) (address : Address) :
    (accessAddress evm address).2.state = evm.state := by
  unfold accessAddress
  split <;> rfl

/-- BALANCE on an address word with room on the stack: access, pay, read, push the balance. -/
theorem balanceStep_cons [GasMeter Meter] {evm : Evm fork Meter} {word : U256} {rest : List U256}
    -- The stack holds the address word on top of `rest`.
    (h : evm.stack.val = word :: rest) :
    -- The step of BALANCE is the result below.
    balanceStep evm =
      -- The step pops the word and accesses its address.
      let accessed := accessAddress { evm with stack := ⟨rest, by
        have := evm.stack.property; rw [h] at this; simp at this; omega⟩ } (toAddressMasked word)
      -- The step pays the price of the fork, cold or warm from Berlin.
      (GasMeter.charge accessed.2.gas (balanceCost fork accessed.1)).map fun gas =>
        -- The frame after the access changes in the fields below.
        { accessed.2 with
          -- The gas is that left after the charge.
          gas
          -- The step records the read of the account.
          state := accessed.2.state.recordAccountRead (toAddressMasked word)
          -- The balance of the account takes the place of the address.
          stack := ⟨(evm.state.getAccount (toAddressMasked word)).balance :: rest,
            by have := evm.stack.property; rw [h] at this; simpa using this⟩
          -- The counter moves to the next instruction.
          pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨word :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := evm.stack.property
    rw [h] at this
    simp only [List.length_cons] at this
    omega
  obtain ⟨accessed, hacc⟩ := accessAddress_snd
    { evm with stack := ⟨rest, by have := evm.stack.property; rw [h] at this; simp at this; omega⟩ }
    (toAddressMasked word)
  simp only [balanceStep, popWord, chargeGas, recordAccountRead, pushWord, advance, hstack,
    Stack.pop]
  simp only [bind, Except.bind, pure, Except.pure, hacc]
  rcases hc : GasMeter.charge _ _ with _ | _ <;> simp [Except.map, Stack.push, room] <;> rfl

/-- EXTCODEHASH on an address word: access, pay, read, push the code hash of its account. -/
theorem extcodehashStep_cons [GasMeter Meter] {evm : Evm fork Meter} {word : U256}
    -- The stack holds the address word on top of `rest`.
    {rest : List U256} (h : evm.stack.val = word :: rest) :
    -- The step of EXTCODEHASH is the result below.
    extcodehashStep evm =
      -- The step pops the word and accesses its address.
      let accessed := accessAddress { evm with stack := ⟨rest, by
        have := evm.stack.property; rw [h] at this; simp at this; omega⟩ } (toAddressMasked word)
      -- The step pays the price of the fork, cold or warm from Berlin.
      (GasMeter.charge accessed.2.gas (extcodehashCost fork accessed.1)).map fun gas =>
        -- The frame after the access changes in the fields below.
        { accessed.2 with
          -- The gas is that left after the charge.
          gas
          -- The step records the read of the account.
          state := accessed.2.state.recordAccountRead (toAddressMasked word)
          -- The code hash takes the place of the address, or 0 for no account or the empty one.
          stack := ⟨codeHashWord (evm.state.getAccount (toAddressMasked word)) :: rest,
            by have := evm.stack.property; rw [h] at this; simpa using this⟩
          -- The counter moves to the next instruction.
          pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨word :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := evm.stack.property
    rw [h] at this
    simp only [List.length_cons] at this
    omega
  obtain ⟨accessed, hacc⟩ := accessAddress_snd
    { evm with stack := ⟨rest, by have := evm.stack.property; rw [h] at this; simp at this; omega⟩ }
    (toAddressMasked word)
  simp only [extcodehashStep, popWord, chargeGas, recordAccountRead, pushWord, advance, hstack,
    Stack.pop]
  simp only [bind, Except.bind, pure, Except.pure, hacc]
  rcases hc : GasMeter.charge _ _ with _ | _ <;> simp [Except.map, Stack.push, room] <;> rfl

/-- A failed read of an account's code aborts the whole execution. -/
theorem aborts_of_getAccountCode {evm : Evm fork Meter} {address : Address} {e : EvmError}
    (h : (evm.state.getAccountCode address).mapError EvmError.state = .error e) :
    e.aborts = true := by
  unfold TransactionState.getAccountCode at h
  cases hc : evm.state.getCode (evm.state.getAccount address).codeHash with
  | error e' =>
    rw [hc] at h
    cases h
    rfl
  | ok code =>
    rw [hc] at h
    cases h

/-- EXTCODESIZE on an address word whose code is found: access, pay, push the size of the code. -/
theorem extcodesizeStep_of_getAccountCode [GasMeter Meter] {evm : Evm fork Meter} {word : U256}
    -- Let `rest` be the rest of the stack and `code` the code of the account.
    {rest : List U256} {code : ByteArray}
    -- The stack holds the address word on top of `rest`.
    (h : evm.stack.val = word :: rest)
    -- The lookup of the code can fail with a state error, which this theorem excludes.
    (found : (evm.state.getAccountCode (toAddressMasked word)).mapError EvmError.state = .ok code) :
    -- The step of EXTCODESIZE is the result below.
    extcodesizeStep evm =
      -- The step pops the word and accesses its address.
      let accessed := accessAddress { evm with stack := ⟨rest, by
        have := evm.stack.property; rw [h] at this; simp at this; omega⟩ } (toAddressMasked word)
      -- The step pays the price of the fork, cold or warm from Berlin.
      (GasMeter.charge accessed.2.gas (externalBaseCost fork accessed.1)).map fun gas =>
        -- The frame after the access changes in the fields below.
        { accessed.2 with
          -- The gas is that left after the charge.
          gas
          -- The step records the read of the account.
          state := accessed.2.state.recordAccountRead (toAddressMasked word)
          -- The size of the code takes the place of the address.
          stack := ⟨BitVec.ofNat 256 code.size :: rest,
            by have := evm.stack.property; rw [h] at this; simpa using this⟩
          -- The counter moves to the next instruction.
          pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨word :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := evm.stack.property
    rw [h] at this
    simp only [List.length_cons] at this
    omega
  obtain ⟨accessed, hacc⟩ := accessAddress_snd
    { evm with stack := ⟨rest, by have := evm.stack.property; rw [h] at this; simp at this; omega⟩ }
    (toAddressMasked word)
  simp only [extcodesizeStep, popWord, chargeGas, recordAccountRead, pushWord, advance, hstack,
    Stack.pop]
  simp only [bind, Except.bind, pure, Except.pure, hacc]
  -- Recording the read leaves the account and its code as they are.
  have recorded : Except.mapError EvmError.state
      ((evm.state.recordAccountRead (toAddressMasked word)).getCode
        ((evm.state.recordAccountRead (toAddressMasked word)).getAccount
          (toAddressMasked word)).codeHash) = Except.ok code := found
  rcases hc : GasMeter.charge _ _ with _ | _ <;>
    simp [Except.map, Stack.push, room, TransactionState.getAccountCode, recorded]

/-- EXTCODECOPY on an address word, a start, an offset and a size, whose code is found. -/
theorem extcodecopyStep_of_getAccountCode [GasMeter Meter] {evm : Evm fork Meter}
    -- Let the four operands be on top of the words `rest`, and `code` be the code of the account.
    {word start offset size : U256} {rest : List U256} {code : ByteArray}
    -- The stack holds the address, the memory start, the code offset and the size.
    (h : evm.stack.val = word :: start :: offset :: size :: rest)
    -- The lookup of the code can fail with a state error, which this theorem excludes.
    (found : (evm.state.getAccountCode (toAddressMasked word)).mapError EvmError.state = .ok code) :
    -- The step of EXTCODECOPY is the result below.
    extcodecopyStep evm =
      -- The step pops the four operands and accesses the address.
      let accessed := accessAddress { evm with stack := ⟨rest, by
        have := evm.stack.property; rw [h] at this; simp at this; omega⟩ } (toAddressMasked word)
      -- Memory grows to cover the range from the start with the size.
      let growth := extendMemory evm.memory.size [(start, size)]
      -- The step pays the base price of the fork, 3 gas a word and the growth of memory.
      (GasMeter.charge accessed.2.gas (externalBaseCost fork accessed.1 +
          GasCosts.OPCODE_COPY_PER_WORD * wordCount size.toNat + growth.cost)).map fun gas =>
        -- The frame after the access changes in the fields below.
        { accessed.2 with
          -- The gas is that left after the charge.
          gas
          -- The step records the read of the account.
          state := accessed.2.state.recordAccountRead (toAddressMasked word)
          -- Grown memory takes, at the start, the code from the offset, with zeros past its end.
          memory := memoryWrite (memoryExtend evm.memory growth.expandBy) start.toNat
            ⟨(bufferRead code offset.toNat size.toNat).toArray⟩
          -- The counter moves to the next instruction.
          pc := evm.pc + 1 } := by
  have hstack : evm.stack =
      ⟨word :: start :: offset :: size :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  obtain ⟨accessed, hacc⟩ := accessAddress_snd
    { evm with stack := ⟨rest, by have := evm.stack.property; rw [h] at this; simp at this; omega⟩ }
    (toAddressMasked word)
  simp only [extcodecopyStep, popWord, chargeGasAndMemory, chargeGas, recordAccountRead, advance,
    hstack, Stack.pop, bufferBytes_eq]
  simp only [bind, Except.bind, pure, Except.pure, hacc]
  -- Recording the read leaves the account and its code as they are.
  have recorded : Except.mapError EvmError.state
      ((evm.state.recordAccountRead (toAddressMasked word)).getCode
        ((evm.state.recordAccountRead (toAddressMasked word)).getAccount
          (toAddressMasked word)).codeHash) = Except.ok code := found
  rcases hc : GasMeter.charge _ _ with _ | _ <;>
    simp [Except.map, TransactionState.getAccountCode, recorded]

/-- EXTCODEHASH reads 0 for an address with no account. -/
theorem codeHashWord_of_none {state : State.TransactionState} {a : Address}
    (h : state.getAccountOptional a = none) : codeHashWord (state.getAccount a) = 0 := by
  simp [codeHashWord, State.TransactionState.getAccount, h]

/-- EXTCODEHASH reads the code hash of an account that is not empty. -/
theorem codeHashWord_of_ne {account : State.Account} (h : account ≠ EMPTY_ACCOUNT) :
    codeHashWord account = U256.fromBeBytes account.codeHash := by
  simp [codeHashWord, h]

/-- An opcode that reads another account has an instruction exactly from the fork that adds it.

No other opcode has one. -/
theorem isSome_accountStep [GasMeter Meter] {op : Op} :
    (accountStep (Meter := Meter) fork op).isSome ↔
      op ∈ [.balance, .selfbalance, .extcodesize, .extcodecopy, .extcodehash] ∧
      op.since ≤ fork := by
  cases op <;> simp [accountStep, Op.since, Fork.frontier_le] <;> split <;> simp_all

/-- An access keeps memory. -/
theorem memory_accessAddress (evm : Evm fork Meter) (a : Address) :
    (accessAddress evm a).2.memory = evm.memory := by
  obtain ⟨_, h⟩ := accessAddress_snd evm a
  rw [h]

/-- EXTCODECOPY sets each byte of its range to the byte of the account code from the offset. -/
theorem byteAtOrZero_extcodecopyStep [GasMeter Meter] {evm after : Evm fork Meter}
    -- Let the four operands be on top of the words `rest`.
    {word start offset size : U256} {rest : List U256}
    -- The stack holds the address, the memory start, the code offset and the size.
    (hstack : evm.stack.val = word :: start :: offset :: size :: rest)
    -- Memory must start at a size that is a multiple of 32.
    (hmod : evm.memory.size % 32 = 0)
    -- The step completes with the frame `after`.
    (h : extcodecopyStep evm = .ok after) :
    -- The code is the one that the step reads for the account, in the frame before the step.
    ∃ code, (evm.state.getAccountCode (toAddressMasked word)).mapError EvmError.state =
        .ok code ∧ ∀ i,
      -- The byte at `i` of memory after the step is given below.
      byteAtOrZero after.memory i =
        -- The byte `i` is in the range from the start with the size.
        if start.toNat ≤ i ∧ i < start.toNat + size.toNat then
          -- It is the byte of the code as far from the offset, or zero past the end of the code.
          byteAtOrZero code (offset.toNat + (i - start.toNat))
        -- Every other byte stays.
        else byteAtOrZero evm.memory i := by
  unfold extcodecopyStep at h
  obtain ⟨⟨x, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨y, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨z, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨w, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨s1, m1, -⟩ := popWord_eq_ok h1
  obtain ⟨s2, m2, -⟩ := popWord_eq_ok h2
  obtain ⟨s3, m3, -⟩ := popWord_eq_ok h3
  obtain ⟨s4, m4, -⟩ := popWord_eq_ok h4
  rw [hstack] at s1
  obtain ⟨rfl, r1⟩ := List.cons.inj s1
  rw [← r1] at s2
  obtain ⟨rfl, r2⟩ := List.cons.inj s2
  rw [← r2] at s3
  obtain ⟨rfl, r3⟩ := List.cons.inj s3
  rw [← r3] at s4
  obtain ⟨rfl, -⟩ := List.cons.inj s4
  have c4 := (((popWord_sameContext h1).trans (popWord_sameContext h2)).trans
    (popWord_sameContext h3)).trans (popWord_sameContext h4)
  obtain ⟨accessed, ha⟩ := accessAddress_snd e4 (toAddressMasked word)
  dsimp only at h
  rw [show accessAddress e4 (toAddressMasked word) = ((accessAddress e4 (toAddressMasked word)).1,
      { e4 with substate := { e4.substate with accessedAddresses := accessed } }) from
      Prod.ext rfl ha] at h
  dsimp only at h
  obtain ⟨e5, h5, h⟩ := Base.bind_ok_iff.mp h
  have c5 := chargeGasAndMemory_sameContext h5
  obtain ⟨code, h6, h⟩ := Base.bind_ok_iff.mp h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hcode : (evm.state.getAccountCode (toAddressMasked word)).mapError EvmError.state =
      .ok code := by
    rw [← h6]
    simp only [TransactionState.getAccountCode, recordAccountRead, c5.state, c4.state]
    rfl
  refine ⟨code, hcode, fun i => ?_⟩
  have hm4 : e4.memory = evm.memory := by rw [m4, m3, m2, m1]
  have hmem : ∀ j, byteAtOrZero e5.memory j = byteAtOrZero evm.memory j := fun j => by
    rw [byteAtOrZero_chargeGasAndMemory h5]
    exact congrArg (byteAtOrZero · j) hm4
  have hlen : ({ data := (bufferRead code offset.toNat size.toNat).toArray } : ByteArray).size =
      size.toNat := by simp [ByteArray.size, bufferRead_length]
  simp only [advance, recordAccountRead, bufferBytes_eq]
  by_cases hz : size = 0
  · subst hz
    have hw : memoryWrite e5.memory start.toNat
        ⟨(bufferRead code offset.toNat (0 : U256).toNat).toArray⟩ = e5.memory := by
      unfold memoryWrite
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hlen]; rfl))]
    rw [hw, hmem, ite_eq_right_iff.mpr (fun hc => absurd hc.2 (by have := hc.1; simp; omega))]
  · have hmod4 : e4.memory.size % 32 = 0 := by rw [hm4]; exact hmod
    have fit := le_size_chargeGasAndMemory (evm := { e4 with
      substate := { e4.substate with accessedAddresses := accessed } }) hmod4 h5 (start, size)
      (by simp) hz
    simp only at fit
    rw [byteAtOrZero_memoryWrite (by rw [hlen]; exact fit), hlen]
    split
    · rename_i hin
      rw [byteAtOrZero_bufferRead, ite_eq_left_iff.mpr (fun hc => absurd (by omega) hc)]
    · exact hmem i

/-- The rules for a relation `R` of two frames to hold of each step that reads another account.

The relation must obey the rules of a step that grows or writes memory.

It must hold of an access to an address and of a record of the read of an account. -/
structure AccountRules [GasMeter Meter] (R : Evm fork Meter → Evm fork Meter → Prop) : Prop
    extends MemoryRules R where
  /-- An access to an address keeps the relation. -/
  access : ∀ (evm : Evm fork Meter) (address : Address), R evm (accessAddress evm address).2
  /-- A record of the read of an account keeps the relation. -/
  record : ∀ (evm : Evm fork Meter) (address : Address), R evm (recordAccountRead evm address)

/-- A step that starts from a size of memory that is a multiple of 32 ends at one. -/
theorem AccountRules.aligned [GasMeter Meter] :
    AccountRules (fun a b : Evm fork Meter => a.memory.size % 32 = 0 → b.memory.size % 32 = 0)
    where
  toMemoryRules := MemoryRules.aligned
  access evm address ha := by rw [memory_accessAddress evm address]; exact ha
  record _ _ ha := ha

namespace AccountRules

variable [GasMeter Meter] {R : Evm fork Meter → Evm fork Meter → Prop}

/-- BALANCE keeps the relation. -/
theorem balanceStep_keeps (rules : AccountRules R) {evm after : Evm fork Meter}
    (h : balanceStep evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.post (rules.trans (rules.popWord_keeps h1)
    (rules.trans (rules.access _ _)
      (rules.trans (rules.charge h2) (rules.trans (rules.record _ _) (rules.pushWord_keeps h3)))))

/-- EXTCODESIZE keeps the relation. -/
theorem extcodesizeStep_keeps (rules : AccountRules R) {evm after : Evm fork Meter}
    (h : extcodesizeStep evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.post (rules.trans (rules.popWord_keeps h1)
    (rules.trans (rules.access _ _)
      (rules.trans (rules.charge h2) (rules.trans (rules.record _ _) (rules.pushWord_keeps h3)))))

/-- EXTCODECOPY keeps the relation. -/
theorem extcodecopyStep_keeps (rules : AccountRules R) {evm after : Evm fork Meter}
    (h : extcodecopyStep evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨_, _⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h5, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.postWrite (rules.trans (rules.popWord_keeps h1) (rules.trans (rules.popWord_keeps h2)
    (rules.trans (rules.popWord_keeps h3) (rules.trans (rules.popWord_keeps h4)
      (rules.trans (rules.access _ _) (rules.trans (rules.grow h5) (rules.record _ _)))))))
    (size := fun hmod => by
      simp only [advance, recordAccountRead]
      exact size_memoryWrite_chargeGasAndMemory hmod h5 (by simp [size_bufferBytes]))

/-- EXTCODEHASH keeps the relation. -/
theorem extcodehashStep_keeps (rules : AccountRules R) {evm after : Evm fork Meter}
    (h : extcodehashStep evm = .ok after) : R evm after := by
  obtain ⟨⟨_, _⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨_, h3, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact rules.post (rules.trans (rules.popWord_keeps h1)
    (rules.trans (rules.access _ _)
      (rules.trans (rules.charge h2) (rules.trans (rules.record _ _) (rules.pushWord_keeps h3)))))

/-- Each instruction that reads another account keeps the relation. -/
theorem accountStep_keeps (rules : AccountRules R) {op : Op}
    {f : Evm fork Meter → Except EvmError (Evm fork Meter)} {evm after : Evm fork Meter}
    (hf : accountStep fork op = some f) (h : f evm = .ok after) : R evm after := by
  cases op <;> simp only [accountStep, Option.some.injEq, reduceCtorEq] at hf
  case balance =>
    subst hf
    exact rules.balanceStep_keeps h
  case extcodesize =>
    subst hf
    exact rules.extcodesizeStep_keeps h
  case extcodecopy =>
    subst hf
    exact rules.extcodecopyStep_keeps h
  case extcodehash =>
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact rules.extcodehashStep_keeps h
    · cases hf
  case selfbalance =>
    split at hf
    · simp only [Option.some.injEq] at hf
      subst hf
      exact rules.trans (rules.record _ _) (rules.readFrame_keeps h)
    · cases hf

end AccountRules

/-- EXTCODEHASH keeps the size of memory a multiple of 32. -/
theorem size_extcodehashStep_mod [GasMeter Meter] {evm after : Evm fork Meter}
    (hmod : evm.memory.size % 32 = 0) (h : extcodehashStep evm = .ok after) :
    after.memory.size % 32 = 0 :=
  AccountRules.aligned.extcodehashStep_keeps h hmod

/-- Each instruction that reads another account keeps the size of memory a multiple of 32. -/
theorem size_accountStep_mod [GasMeter Meter] {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : accountStep fork op = some step) {evm after : Evm fork Meter}
    (hmod : evm.memory.size % 32 = 0) (h : step evm = .ok after) :
    after.memory.size % 32 = 0 :=
  AccountRules.aligned.accountStep_keeps hstep h hmod

end EthLib.Execution.Evm
