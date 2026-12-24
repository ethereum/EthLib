module

public import EthLib.Execution.Evm.Instructions.Storage
public import EthLib.Execution.Proofs.Evm.Step

/-!
# Proofs: `Evm.Instructions.Storage`

This file proves the gas, the refunds and the state gas of SLOAD and SSTORE, fork by fork.

It also covers the access to a slot that they make.

SSTORE in a frame that must not change the state is covered too.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork U256)
open GasCosts

variable {fork : Fork} {Meter : Type}

/-- Before Istanbul, the price of a reset is 5000, as before Berlin. -/
private theorem sstoreResetCost_of_lt_istanbul (h : ¬fork ≥ .istanbul) :
    sstoreResetCost fork = COLD_STORAGE_WRITE := by
  have : ¬fork ≥ .berlin := fun hb => h (Nat.le_trans (by decide) hb)
  simp [sstoreResetCost, this]

/-- From Glamsterdam, the fork is also at least Istanbul. -/
private theorem istanbul_le_of_glamsterdam (h : fork ≥ .glamsterdam) : fork ≥ .istanbul :=
  Nat.le_trans (by decide) h

/-- The price of SSTORE, fork by fork, from the three values of the slot. -/
theorem sstoreCost_eq
    -- Let the slot hold `original` first and `current` now, take `new`, with a cold or warm access.
    (original current new : U256) (access : AccessKind) :
    -- The price of SSTORE is as below.
    sstoreCost fork original current new access =
      -- From Glamsterdam, the price starts with a cold or a warm access.
      if fork ≥ .glamsterdam then
        (if access = .cold then COLD_STORAGE_ACCESS else WARM_ACCESS) +
          -- Add the price of a write when a slot that holds its original value changes.
          if original = current ∧ current ≠ new then STORAGE_WRITE else 0
      -- From Istanbul, the price starts with the cold surcharge if the slot is cold.
      else if fork ≥ .istanbul then
        (if access = .cold then COLD_STORAGE_ACCESS else 0) +
          -- A change of a slot that holds its original value pays a set or a reset.
          if original = current ∧ current ≠ new then
            -- It pays a set from an original zero, and a reset otherwise.
            if original = 0 then STORAGE_SET else sstoreResetCost fork
          -- Any other write pays the price of a read.
          else sstoreReadCost fork
      -- Before Istanbul, a write of a nonzero value into a zero slot pays a set.
      else if new ≠ 0 ∧ current = 0 then STORAGE_SET
      -- Before Istanbul, any other write pays 5000.
      else COLD_STORAGE_WRITE := by
  have hr := @sstoreResetCost_of_lt_istanbul fork
  have hg := @istanbul_le_of_glamsterdam fork
  unfold sstoreCost sstoreCase
  by_cases h1 : fork ≥ .glamsterdam <;> by_cases h2 : fork ≥ .istanbul <;>
    (try exact absurd (hg ‹_›) ‹_›) <;>
    by_cases a : current = new <;> by_cases b : original = current <;>
    by_cases z : original = 0 <;> by_cases z2 : new = 0 <;> by_cases z3 : current = 0 <;>
    cases access <;> simp_all

/-- The change of the refund counter by SSTORE, fork by fork, from the three values. -/
theorem sstoreRefund_eq
    -- Let the slot hold `original` at the start and `current` now, and take `new`.
    (original current new : U256) :
    -- The refund of SSTORE is as below.
    sstoreRefund fork original current new =
      -- From Istanbul, a write of the current value changes no refund.
      if fork ≥ .istanbul then
        if current = new then 0 else
          -- Clearing a slot with nonzero original and current values gains the refund of a clear.
          (if original ≠ 0 ∧ current ≠ 0 ∧ new = 0 then
            (storageClearRefund fork : Int) else 0) -
          -- A write into a slot now zero, with a nonzero original value, takes that refund back.
          (if original ≠ 0 ∧ current = 0 then
            (storageClearRefund fork : Int) else 0) +
          -- A write that restores the original value gets back part of the earlier price.
          (if original = new then
            -- From Glamsterdam, it gets back the price of a write.
            if fork ≥ .glamsterdam then (STORAGE_WRITE : Int)
            -- Otherwise, from an original zero, it gets back a set less a read.
            else if original = 0 then (STORAGE_SET : Int) - sstoreReadCost fork
            -- Otherwise, it gets back a reset less a read.
            else (sstoreResetCost fork : Int) - sstoreReadCost fork
          else 0)
      -- Before Istanbul, a write of zero into a nonzero slot gains the refund of a clear.
      else if new = 0 ∧ current ≠ 0 then (storageClearRefund fork : Int)
      -- Before Istanbul, any other write changes no refund.
      else 0 := by
  have hg := @istanbul_le_of_glamsterdam fork
  unfold sstoreRefund sstoreCase
  by_cases h1 : fork ≥ .glamsterdam <;> by_cases h2 : fork ≥ .istanbul <;>
    (try exact absurd (hg ‹_›) ‹_›) <;>
    by_cases a : current = new <;> by_cases b : original = current <;>
    by_cases z : original = 0 <;> by_cases z2 : new = 0 <;> by_cases z3 : current = 0 <;>
    by_cases r : original = new <;> simp_all

/-- The state gas of SSTORE: from Glamsterdam, that of a new slot. -/
theorem sstoreStateGas_eq (original current new : U256) :
    sstoreStateGas fork original current new =
      if fork ≥ .glamsterdam ∧ original = 0 ∧ current = 0 ∧ new ≠ 0 then STORAGE_SET_STATE_GAS
      else 0 := by
  have hg := @istanbul_le_of_glamsterdam fork
  unfold sstoreStateGas sstoreCase
  by_cases h1 : fork ≥ .glamsterdam <;> by_cases h2 : fork ≥ .istanbul <;>
    (try exact absurd (hg ‹_›) ‹_›) <;> simp_all

/-- The state gas that SSTORE refills: from Glamsterdam, that of a new slot cleared again. -/
theorem sstoreStateRefill_eq (original current new : U256) :
    sstoreStateRefill fork original current new =
      if fork ≥ .glamsterdam ∧ original = 0 ∧ current ≠ 0 ∧ new = 0 then STORAGE_SET_STATE_GAS
      else 0 := by
  have hg := @istanbul_le_of_glamsterdam fork
  unfold sstoreStateRefill sstoreCase
  by_cases h1 : fork ≥ .glamsterdam <;> by_cases h2 : fork ≥ .istanbul <;>
    (try exact absurd (hg ‹_›) ‹_›) <;> simp_all

/-- From Istanbul, a write of the current value changes no refund. -/
theorem sstoreRefund_noop (h : fork ≥ .istanbul) (original current : U256) :
    sstoreRefund fork original current current = 0 := by
  simp [sstoreRefund_eq, h]

/-- From Istanbul to BPO5, a write of the current value costs a read, and the cold surcharge. -/
theorem sstoreCost_noop (h : fork ≥ .istanbul) (hlt : fork < .glamsterdam)
    (original current : U256) (access : AccessKind) :
    sstoreCost fork original current current access =
      (if access = .cold then COLD_STORAGE_ACCESS else 0) + sstoreReadCost fork := by
  have hg : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hlt
  simp [sstoreCost_eq, h, hg]

/-- From Glamsterdam, a write of the current value costs one access, and no state gas. -/
theorem sstore_noop_of_glamsterdam (h : fork ≥ .glamsterdam) (original current : U256)
    (access : AccessKind) :
    sstoreCost fork original current current access =
        (if access = .cold then COLD_STORAGE_ACCESS else WARM_ACCESS) ∧
      sstoreStateGas fork original current current = 0 ∧
      sstoreStateRefill fork original current current = 0 := by
  refine ⟨by simp [sstoreCost_eq, h], ?_, ?_⟩ <;>
    simp only [sstoreStateGas_eq, sstoreStateRefill_eq] <;> split <;> simp_all

/-- From Istanbul to BPO5, a write and the write that restores the original value cost two reads.

That is net of refunds, and a cold first access adds its price. -/
theorem sstore_restore (h : fork ≥ .istanbul) (hlt : fork < .glamsterdam) (original new : U256)
    (access : AccessKind) :
    ((sstoreCost fork original original new access + sstoreCost fork original new original .warm :
      Nat) : Int) -
      (sstoreRefund fork original original new + sstoreRefund fork original new original) =
      (if access = .cold then COLD_STORAGE_ACCESS else 0) +
        2 * sstoreReadCost fork := by
  by_cases hne : original = new
  · subst hne
    rw [sstoreCost_noop h hlt, sstoreCost_noop h hlt, sstoreRefund_noop h]
    cases access <;> simp <;> omega
  have hne : original ≠ new := hne
  have hne' : new ≠ original := Ne.symm hne
  have hg : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hlt
  simp only [sstoreCost_eq, sstoreRefund_eq]
  unfold sstoreResetCost sstoreReadCost
  simp only [hg, ite_false]
  by_cases hb : fork ≥ .berlin <;> by_cases h0 : original = 0 <;> by_cases h1 : new = 0 <;>
    cases access <;> simp [h, hb, h0, h1, hne, hne'] <;> simp_all <;> omega

/-- From Berlin to BPO5, a write costs at most a cold access and the price to fill a slot. -/
theorem sstoreCost_le (h : fork ≥ .berlin) (hlt : fork < .glamsterdam)
    (original current new : U256) (access : AccessKind) :
    sstoreCost fork original current new access ≤ COLD_STORAGE_ACCESS + STORAGE_SET := by
  have hg : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hlt
  have hi : fork ≥ .istanbul := Nat.le_trans (by decide) h
  rw [sstoreCost_eq]
  unfold sstoreResetCost sstoreReadCost
  simp only [hg, hi, h, ite_false, ite_true]
  cases access <;> simp only [reduceCtorEq, ↓reduceIte, COLD_STORAGE_ACCESS,
    STORAGE_SET, COLD_STORAGE_WRITE, WARM_ACCESS] <;> split <;> (try split) <;> omega

/-- The charge of a storage write when one counter pays both execution gas and state gas. -/
def sstoreTotalCost (fork : Fork) (original current new : U256) (access : AccessKind) : Nat :=
  sstoreCost fork original current new access + sstoreStateGas fork original current new

/-- Before Glamsterdam, a write charges no state gas, so its total charge is its price. -/
theorem sstoreTotalCost_of_lt (hlt : fork < .glamsterdam) (original current new : U256)
    (access : AccessKind) :
    sstoreTotalCost fork original current new access =
      sstoreCost fork original current new access := by
  have hg : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt hlt
  simp [sstoreTotalCost, sstoreStateGas_eq, hg]

/-- A factor for one-counter gas budgets: 1 before Glamsterdam, and 5 from Glamsterdam.

It is a loose bound chosen for proofs, not a value of the protocol.

From Glamsterdam, 5 times 22,100 covers the 12,100 execution gas and 97,920 state gas of a write. -/
def storageGasScale (fork : Fork) : Nat := if fork ≥ .glamsterdam then 5 else 1

/-- The factor is at least 1, so scaling never lowers a gas budget. -/
theorem one_le_storageGasScale (fork : Fork) : 1 ≤ storageGasScale fork := by
  unfold storageGasScale
  split <;> decide

/-- The factor is at most 5. -/
theorem storageGasScale_le (fork : Fork) : storageGasScale fork ≤ 5 := by
  unfold storageGasScale
  split <;> decide

/-- Before Glamsterdam, the factor is 1. -/
theorem storageGasScale_of_lt (h : fork < .glamsterdam) : storageGasScale fork = 1 := by
  have hn : ¬fork ≥ .glamsterdam := Nat.not_le_of_lt h
  simp only [storageGasScale, hn, ↓reduceIte]

/-- From Berlin, the total charge of a write is at most 22,100 gas times the factor. -/
theorem sstoreTotalCost_le (hfork : fork ≥ .berlin) (original current new : U256)
    (access : AccessKind) :
    sstoreTotalCost fork original current new access ≤ 22100 * storageGasScale fork := by
  by_cases hglam : fork ≥ .glamsterdam
  · have he : sstoreCost fork original current new access ≤ 12100 := by
      rw [sstoreCost_eq, ite_eq_left hglam]
      have hw : (if original = current ∧ current ≠ new then STORAGE_WRITE else 0) ≤ 10000 := by
        split <;> decide
      cases access <;>
        simp only [reduceCtorEq, ↓reduceIte, COLD_STORAGE_ACCESS, WARM_ACCESS] <;> omega
    have hs : sstoreStateGas fork original current new ≤ 97920 := by
      rw [sstoreStateGas_eq]
      split <;> decide
    simp only [sstoreTotalCost, storageGasScale, hglam, ↓reduceIte, Nat.reduceMul]
    omega
  · have hlt := Nat.lt_of_not_ge hglam
    rw [sstoreTotalCost_of_lt hlt, storageGasScale_of_lt hlt]
    have hcost := sstoreCost_le hfork hlt original current new access
    simp only [COLD_STORAGE_ACCESS, STORAGE_SET] at hcost
    omega

/-- From Glamsterdam, a write and the write that restores the original value cost two accesses. -/
theorem sstore_restore_of_glamsterdam
    -- The fork is Glamsterdam or later.
    (h : fork ≥ .glamsterdam)
    -- Let the slot hold `original`, take `new` as its first write, with a cold or warm access.
    (original new : U256) (access : AccessKind) :
    -- Take the prices of the first write, maybe on a cold slot, and the second, on a warm one.
    ((sstoreCost fork original original new access + sstoreCost fork original new original .warm :
      Nat) : Int) -
      -- Subtract the refunds of both writes.
      (sstoreRefund fork original original new + sstoreRefund fork original new original) =
      -- The result is a cold or a warm access, then a warm access.
      (if access = .cold then COLD_STORAGE_ACCESS else WARM_ACCESS) + WARM_ACCESS ∧
    -- The state gas that the two writes charge equals the state gas that they refill.
    sstoreStateGas fork original original new + sstoreStateGas fork original new original =
      sstoreStateRefill fork original original new + sstoreStateRefill fork original new original
  := by
  have hi : fork ≥ .istanbul := Nat.le_trans (by decide) h
  by_cases hne : original = new
  · subst hne
    obtain ⟨c₁, g₁, r₁⟩ := sstore_noop_of_glamsterdam h original original access
    obtain ⟨c₂, -, -⟩ := sstore_noop_of_glamsterdam h original original .warm
    rw [c₁, c₂, g₁, r₁, sstoreRefund_noop hi]
    cases access <;> simp
  have hne' : new ≠ original := Ne.symm hne
  simp only [sstoreCost_eq, sstoreRefund_eq, sstoreStateGas_eq, sstoreStateRefill_eq]
  by_cases h0 : original = 0 <;> by_cases h1 : new = 0 <;>
    cases access <;> simp [h, hi, h0, h1, hne, hne'] <;> simp_all <;> omega

/-- SSTORE charges state gas only to set a slot that is zero now and was at the start. -/
theorem sstoreStateGas_ne_zero {original current new : U256}
    (hs : sstoreStateGas fork original current new ≠ 0) :
    fork ≥ .glamsterdam ∧ original = 0 ∧ current = 0 ∧ new ≠ 0 := by
  rw [sstoreStateGas_eq] at hs
  split at hs
  · assumption
  · exact absurd rfl hs

/-- SSTORE refills state gas only to clear a slot that was zero at the start. -/
theorem sstoreStateRefill_ne_zero {original current new : U256}
    (hs : sstoreStateRefill fork original current new ≠ 0) :
    fork ≥ .glamsterdam ∧ original = 0 ∧ current ≠ 0 ∧ new = 0 := by
  rw [sstoreStateRefill_eq] at hs
  split at hs
  · assumption
  · exact absurd rfl hs

/-- The state gas of a new slot: 64 bytes at 1530 gas a byte.

It is `GAS_STORAGE_SET` of EIP-8037 §Parameter changes, `STATE_BYTES_PER_STORAGE_SET x CPSB`. -/
theorem storageSetStateGas_eq : STORAGE_SET_STATE_GAS = 97920 := rfl

/-- Before Istanbul, a write costs 20000 to fill a zero slot, and 5000 otherwise. -/
theorem sstoreCost_of_lt_istanbul (h : fork < .istanbul) (original current new : U256)
    (access : AccessKind) :
    sstoreCost fork original current new access =
      if new ≠ 0 ∧ current = 0 then STORAGE_SET else COLD_STORAGE_WRITE := by
  have : ¬fork ≥ .istanbul := Nat.not_le_of_lt h
  have hg : ¬fork ≥ .glamsterdam := fun hg => this (Nat.le_trans (by decide) hg)
  simp only [sstoreCost_eq, this, hg, ite_false]

/-- Before Berlin, an access to a slot is warm and leaves the frame as it is. -/
theorem accessStorageKey_of_lt_berlin (h : fork < .berlin) (evm : Evm fork Meter) (a : Address)
    (key : Bytes32) : accessStorageKey evm a key = (.warm, evm) := by
  have : ¬fork ≥ .berlin := Nat.not_le_of_lt h
  simp [accessStorageKey, this]

/-- From Berlin, an access is cold exactly when the transaction has not accessed the slot. -/
theorem accessStorageKey_fst (h : fork ≥ .berlin) (evm : Evm fork Meter) (a : Address)
    (key : Bytes32) :
    (accessStorageKey evm a key).1 =
      AccessKind.of key (evm.substate.accessedStorageKeys.getD a ∅) := by
  simp [accessStorageKey, h]

/-- A second access to the same slot is warm. -/
theorem accessStorageKey_accessStorageKey_fst (evm : Evm fork Meter) (a : Address)
    (key : Bytes32) : (accessStorageKey (accessStorageKey evm a key).2 a key).1 = .warm := by
  by_cases h : fork ≥ .berlin
  · simp [accessStorageKey, AccessKind.of, h]
  · simp [accessStorageKey, h]

/-- An access to a slot keeps the message, the state and the accessed addresses. -/
theorem accessStorageKey_snd (evm : Evm fork Meter) (a : Address) (key : Bytes32) :
    ∃ keys, (accessStorageKey evm a key).2 =
      { evm with substate := { evm.substate with accessedStorageKeys := keys } } := by
  unfold accessStorageKey
  split
  · exact ⟨_, rfl⟩
  · exact ⟨evm.substate.accessedStorageKeys, rfl⟩

/-- An access to a storage key changes only the substate, so the state stays exactly as it was. -/
theorem state_accessStorageKey (evm : Evm fork Meter) (address : Address) (key : Bytes32) :
    (accessStorageKey evm address key).2.state = evm.state := by
  unfold accessStorageKey
  split <;> rfl

variable [GasMeter Meter]

/-- SLOAD on a key: access the slot, pay, read the slot, put its word in place of the key. -/
theorem sloadStep_cons {evm : Evm fork Meter} {word : U256} {rest : List U256}
    -- The stack holds the key on top of `rest`.
    (h : evm.stack.val = word :: rest) :
    -- SLOAD runs as below.
    sloadStep evm =
      -- The step pops the key and accesses the slot of the current account.
      let accessed := accessStorageKey { evm with stack := ⟨rest, by
        have := evm.stack.property; rw [h] at this; simp at this; omega⟩ }
        evm.message.currentTarget (U256.toBeBytes word)
      -- It pays the price of the fork, which from Berlin depends on whether the slot is cold.
      (GasMeter.charge accessed.2.gas (sloadCost fork accessed.1)).map fun gas =>
        { accessed.2 with
          -- The gas is what remains after the charge.
          gas
          -- The state records the read of the slot.
          state := accessed.2.state.recordStorageRead evm.message.currentTarget
            (U256.toBeBytes word)
          -- The key is replaced by the word of the slot in the state.
          stack := ⟨evm.state.getStorage evm.message.currentTarget (U256.toBeBytes word) :: rest,
            by have := evm.stack.property; rw [h] at this; simpa using this⟩
          -- The program counter moves past the opcode.
          pc := evm.pc + 1 } := by
  have hstack : evm.stack = ⟨word :: rest, h ▸ evm.stack.property⟩ := Subtype.ext h
  have room : ¬(rest.length = STACK_LIMIT) := by
    have := evm.stack.property
    rw [h] at this
    simp only [List.length_cons] at this
    omega
  obtain ⟨accessed, hacc⟩ := accessStorageKey_snd
    { evm with stack := ⟨rest, by have := evm.stack.property; rw [h] at this; simp at this; omega⟩ }
    evm.message.currentTarget (U256.toBeBytes word)
  simp only [sloadStep, popWord, chargeGas, recordStorageRead, pushWord, advance, hstack,
    Stack.pop]
  simp only [bind, Except.bind, pure, Except.pure, hacc]
  rcases hc : GasMeter.charge _ _ with _ | _ <;> simp [Except.map, Stack.push, room]
  rfl

/-- From Berlin, a cold SLOAD fails with the error of the charge when the meter cannot pay 2100. -/
theorem sloadStep_of_cold_of_charge_eq_error
    -- The fork is Berlin or later, where a cold read costs 2100 (EIP-2929 §Parameters).
    (hfork : .berlin ≤ fork)
    -- Take a frame, the key on top of its stack, the rest of the stack and an error.
    {evm : Evm fork Meter} {word : U256} {rest : List U256} {e : EvmError}
    -- The stack holds the key on top of `rest`.
    (h : evm.stack.val = word :: rest)
    -- The slot is cold: the transaction has not accessed it yet (EIP-2929, Storage read changes).
    (hcold : U256.toBeBytes word ∉
      evm.substate.accessedStorageKeys.getD evm.message.currentTarget ∅)
    -- The meter cannot pay the price of a cold read.
    (hc : GasMeter.charge evm.gas COLD_STORAGE_ACCESS = .error e) :
    -- SLOAD fails with the error of the charge.
    sloadStep evm = .error e := by
  rw [sloadStep_cons h]
  simp [accessStorageKey, AccessKind.of, hfork, hcold, sloadCost, hc, Except.map]

/-- SSTORE never completes in a static frame, or when the current address has no account.

It fails, or it halts with an error and an empty output. -/
theorem sstoreStep_halts_empty {evm after : Evm fork Meter}
    (bad : evm.message.isStatic = true ∨
      evm.state.getAccountOptional evm.message.currentTarget = none)
    (h : sstoreStep evm = .ok after) :
    after.running = false ∧ after.error.isSome ∧ after.output = .empty := by
  obtain ⟨-, k, _, n, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
  have c2 := (popWord_sameContext h1).trans (popWord_sameContext h2)
  rcases h with ⟨e4, e5, st, h4, h5, dynamic, hst, -⟩ | ⟨e, -, rfl⟩
  · obtain ⟨keys, hacc⟩ := accessStorageKey_snd e2 e2.message.currentTarget (U256.toBeBytes k)
    -- From Hegotá, the charge of state gas also records the slot that paid it.
    obtain ⟨e5', _, h5', he5⟩ := chargeSlotStateGas_eq_ok h5
    have c5 := (chargeGas_sameContext h4).trans (chargeStateGas_sameContext h5')
    have m5 : e5.message = evm.message := by
      rw [he5]
      show e5'.message = evm.message
      rw [c5.message, message_refillSlotStateGas, hacc]
      exact c2.message
    have s5 : e5.state = evm.state.recordStorageRead evm.message.currentTarget
        (U256.toBeBytes k) := by
      rw [he5]
      show e5'.state = _
      rw [c5.state, state_refillSlotStateGas, hacc]
      simp only [recordStorageRead]
      rw [c2.state, c2.message]
    rw [m5] at dynamic
    rcases bad with static | none
    · simp only [static, Bool.true_eq_false] at dynamic
    · rw [s5, c2.message] at hst
      have absent : ((evm.state.recordStorageRead evm.message.currentTarget
          (U256.toBeBytes k)).getAccountOptional evm.message.currentTarget).isNone := by
        simpa [State.TransactionState.recordStorageRead,
          State.TransactionState.getAccountOptional] using none
      simp [State.TransactionState.setStorage, absent, Except.mapError] at hst
  · exact ⟨rfl, rfl, rfl⟩

/-- SSTORE never completes in a static frame, or when the current address has no account.

It fails, or it halts with an error. -/
theorem sstoreStep_halts {evm after : Evm fork Meter}
    (bad : evm.message.isStatic = true ∨
      evm.state.getAccountOptional evm.message.currentTarget = none)
    (h : sstoreStep evm = .ok after) : after.running = false ∧ after.error.isSome :=
  let ⟨stopped, failed, _⟩ := sstoreStep_halts_empty bad h
  ⟨stopped, failed⟩

/-- SSTORE never completes in a static frame: it fails, or it halts with an error. -/
theorem sstoreStep_halts_of_isStatic {evm after : Evm fork Meter}
    (static : evm.message.isStatic = true) (h : sstoreStep evm = .ok after) :
    after.running = false ∧ after.error.isSome :=
  sstoreStep_halts (.inl static) h

/-- From Glamsterdam, SSTORE in a static frame fails before it reads the stack. -/
theorem sstoreStep_of_isStatic (h : fork ≥ .glamsterdam) {evm : Evm fork Meter}
    (static : evm.message.isStatic = true) : sstoreStep evm = .error .writeInStaticContext := by
  simp [sstoreStep, h, static, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- From Istanbul, SSTORE fails out of gas with 2300 gas left or less.

From Glamsterdam, this holds in a frame that may change the state. -/
theorem sstoreStep_of_gasLeft_le (h : fork ≥ .istanbul) {evm : Evm fork Meter}
    {key new : U256} {rest : List U256} (hs : evm.stack.val = key :: new :: rest)
    (low : GasMeter.gasLeft evm.gas ≤ CALL_STIPEND)
    (dynamic : fork < .glamsterdam ∨ evm.message.isStatic = false) :
    sstoreStep evm = .error .outOfGas := by
  have hstack : evm.stack = ⟨key :: new :: rest, hs ▸ evm.stack.property⟩ := Subtype.ext hs
  have first : ¬(fork ≥ .glamsterdam ∧ evm.message.isStatic = true) := by
    rintro ⟨hg, hst⟩
    rcases dynamic with hl | hd
    · exact absurd hg (Nat.not_le_of_lt hl)
    · simp [hd] at hst
  simp [sstoreStep, first, popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure, h,
    low, throw, throwThe, MonadExceptOf.throw]

/-- From Istanbul, SSTORE with 2300 gas left or less fails without an abort.

From Glamsterdam, a static frame fails first, on a write in a static context. -/
theorem sstoreStep_fails_of_gasLeft_le (h : fork ≥ .istanbul) {evm : Evm fork Meter}
    (low : GasMeter.gasLeft evm.gas ≤ CALL_STIPEND) :
    ∃ e, e.aborts = false ∧ sstoreStep evm = .error e := by
  by_cases first : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · exact ⟨_, rfl, sstoreStep_of_isStatic first.1 first.2⟩
  match hs : evm.stack.val with
  | key :: new :: rest =>
    -- Otherwise the stipend check of EIP-2200 fails out of gas.
    refine ⟨_, rfl, sstoreStep_of_gasLeft_le h hs low ?_⟩
    by_cases hg : fork ≥ .glamsterdam
    · exact .inr (Bool.eq_false_iff.mpr fun static => first ⟨hg, static⟩)
    · exact .inl (Nat.lt_of_not_le hg)
  -- With fewer than two words, a pop fails on a short stack.
  | [] | [_] =>
    have hstack : evm.stack = ⟨_, hs ▸ evm.stack.property⟩ := Subtype.ext hs
    refine ⟨.stackUnderflow, rfl, ?_⟩
    simp [sstoreStep, first, popWord, hstack, Stack.pop, bind, Except.bind, pure, Except.pure]

omit [GasMeter Meter] in
/-- An access to a slot keeps memory. -/
theorem memory_accessStorageKey (evm : Evm fork Meter) (a : Address) (key : Bytes32) :
    (accessStorageKey evm a key).2.memory = evm.memory := by
  obtain ⟨_, h⟩ := accessStorageKey_snd evm a key
  rw [h]

/-- Each instruction that uses storage keeps memory. -/
theorem memory_storageStep {op : Op}
    {step : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (hstep : storageStep op = some step) {evm after : Evm fork Meter}
    (h : step evm = .ok after) : after.memory = evm.memory := by
  cases op <;> simp only [storageStep, Option.some.injEq, reduceCtorEq] at hstep <;>
    subst hstep
  case sload =>
    obtain ⟨⟨k, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
    have m2 := (memory_accessStorageKey e1 e1.message.currentTarget (U256.toBeBytes k)).trans
      (popWord_eq_ok h1).2.1
    obtain ⟨e3, h3, h⟩ := Base.bind_ok_iff.mp h
    obtain ⟨e4, h4, h⟩ := Base.bind_ok_iff.mp h
    cases h
    simp only [advance, memory_pushWord h4, recordStorageRead, memory_chargeGas h3]
    exact m2
  case sstore =>
    obtain ⟨-, k, _, n, e2, h1, h2, -, h⟩ := sstoreStep_eq_ok h
    have m2 : e2.memory = evm.memory := (popWord_eq_ok h2).2.1.trans (popWord_eq_ok h1).2.1
    have m3 := (memory_accessStorageKey e2 e2.message.currentTarget (U256.toBeBytes k)).trans m2
    rcases h with ⟨e4, e5, _, h4, h5, -, -, rfl⟩ | ⟨e, -, rfl⟩
    · obtain ⟨_, _, h5', rfl⟩ := chargeSlotStateGas_eq_ok h5
      simp only [advance]
      rw [memory_chargeStateGas h5', memory_chargeGas h4, memory_refillSlotStateGas]
      exact m3
    · exact m3

end EthLib.Execution.Evm
