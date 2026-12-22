module

public import EthLib.Execution.Proofs.Evm.Gas.Prices
public import EthLib.Execution.Proofs.Evm.Gas.StateGas
public import EthLib.Execution.Proofs.Evm.OpTables.Covers
public import EthLib.Execution.Proofs.Evm.Reads

/-!
# Proofs: EXTCODESIZE and EXTCODECOPY read an account only once paid

From Glamsterdam, the block access list holds the accounts that a transaction reads.

EXTCODESIZE and EXTCODECOPY read their account only once they pay its access and a warm access more.

EXTCODECOPY also pays its copy and the growth of memory first.

A frame with less gas left halts out of gas before the read, so the list does not gain the account.

Source: [EIP-8038][eip8038], the extra warm access, and [EIP-7928][eip7928], the block access list.

[eip8038]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8038.md#specification
[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256 toAddressMasked)
open GasCosts

variable {fork : Fork}

/-- With the meter of Glamsterdam, a charge above the gas left halts the frame out of gas. -/
private theorem chargeGas_of_gasLeft_lt {evm : Evm fork StateGasMeter} {amount : Nat}
    (low : evm.gas.gasLeft < amount) : chargeGas evm amount = .error .outOfGas := by
  have hc : GasMeter.charge evm.gas amount = .error .outOfGas :=
    StateGasMeter.charge_eq_error_iff.mpr ⟨low, rfl⟩
  simp [chargeGas, hc, bind, Except.bind]

/-- From Glamsterdam, EXTCODESIZE halts out of gas before its read when it cannot pay its price.

The price is the access to the address and a warm access more.

The step gives no frame, so the run halts the frame as it was before the step, with its reads. -/
theorem extcodesizeStep_of_gasLeft_lt (h : fork ≥ .glamsterdam) {evm : Evm fork StateGasMeter}
    {word : U256} {rest : List U256} (hs : evm.stack.val = word :: rest)
    (low : evm.gas.gasLeft < accountAccessCost fork
      (AccessKind.of (toAddressMasked word) evm.substate.accessedAddresses) + WARM_ACCESS) :
    extcodesizeStep evm = .error .outOfGas := by
  have hb : fork ≥ .berlin := Nat.le_trans (by decide) h
  obtain ⟨stack, hp⟩ : ∃ stack, evm.stack.pop = .ok (word, stack) := by
    rcases hst : evm.stack with ⟨val, prop⟩
    rw [hst] at hs
    subst hs
    exact ⟨_, rfl⟩
  have hc := chargeGas_of_gasLeft_lt (evm := (accessAddress { evm with stack }
    (toAddressMasked word)).2) (amount := externalBaseCost fork
      (accessAddress { evm with stack } (toAddressMasked word)).1) (by
    rw [externalBaseCost_of_glamsterdam_le h, accessAddress_fst hb]
    simpa [accessAddress, hb] using low)
  simp only [extcodesizeStep, popWord, hp, bind, Except.bind, pure, Except.pure, hc]

/-- From Glamsterdam, EXTCODESIZE that completes has paid the access and a warm access more.

It takes that price from the gas left, and adds the address to the account reads. -/
theorem extcodesizeStep_paid (h : fork ≥ .glamsterdam) {evm after : Evm fork StateGasMeter}
    {word : U256} {rest : List U256} (hs : evm.stack.val = word :: rest)
    (ok : extcodesizeStep evm = .ok after) :
    let price := accountAccessCost fork
      (AccessKind.of (toAddressMasked word) evm.substate.accessedAddresses) + WARM_ACCESS
    price ≤ evm.gas.gasLeft ∧ after.gas.gasLeft = evm.gas.gasLeft - price ∧
      toAddressMasked word ∈ after.state.accountReads := by
  have hb : fork ≥ .berlin := Nat.le_trans (by decide) h
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  · rw [(reads_extcodesizeStep hs ok).1]
    simp
  all_goals
    obtain ⟨stack, hp⟩ : ∃ stack, evm.stack.pop = .ok (word, stack) := by
      rcases hst : evm.stack with ⟨val, prop⟩
      rw [hst] at hs
      subst hs
      exact ⟨_, rfl⟩
    simp only [extcodesizeStep, popWord, hp, bind, Except.bind, pure, Except.pure,
      externalBaseCost_of_glamsterdam_le h, accessAddress_fst hb] at ok
    split at ok
    · cases ok
    rename_i e2 hc
    obtain ⟨gas, hg, rfl⟩ := chargeGas_eq_ok_iff_charge.mp hc
    obtain ⟨hle, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hg
    split at ok
    · cases ok
    split at ok
    · cases ok
    rename_i e4 hpush
    cases ok
    obtain ⟨_, -, hpush⟩ := Base.bind_ok_iff.mp hpush
    cases hpush
    simp only [gas_accessAddress] at hle ⊢
    first
    | exact hle
    | rfl

/-- From Glamsterdam, EXTCODECOPY halts out of gas before its read when it cannot pay its price.

The step gives no frame, so the run halts the frame as it was before the step, with its reads. -/
theorem extcodecopyStep_of_gasLeft_lt
    -- The fork is Glamsterdam or later.
    (h : fork ≥ .glamsterdam)
    -- The frame, the four operands and the rest of the stack.
    {evm : Evm fork StateGasMeter}
    {word start offset size : U256} {rest : List U256}
    -- The stack holds the address, the memory start, the code offset and the size.
    (hs : evm.stack.val = word :: start :: offset :: size :: rest)
    -- The gas left is below the sum of the access, a warm access, the copy and the memory growth.
    (low : evm.gas.gasLeft < accountAccessCost fork
      (AccessKind.of (toAddressMasked word) evm.substate.accessedAddresses) + WARM_ACCESS +
        OPCODE_COPY_PER_WORD * wordCount size.toNat +
        (extendMemory evm.memory.size [(start, size)]).cost) :
    -- The step fails out of gas.
    extcodecopyStep evm = .error .outOfGas := by
  have hb : fork ≥ .berlin := Nat.le_trans (by decide) h
  obtain ⟨s1, s2, s3, stack, p1, p2, p3, p4⟩ : ∃ s1 s2 s3 stack,
      evm.stack.pop = .ok (word, s1) ∧ s1.pop = .ok (start, s2) ∧ s2.pop = .ok (offset, s3) ∧
        s3.pop = .ok (size, stack) := by
    rcases hst : evm.stack with ⟨val, prop⟩
    rw [hst] at hs
    subst hs
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  have hc := chargeGas_of_gasLeft_lt (evm := (accessAddress { evm with stack }
    (toAddressMasked word)).2) (amount := externalBaseCost fork
      (accessAddress { evm with stack } (toAddressMasked word)).1 +
        OPCODE_COPY_PER_WORD * wordCount size.toNat +
        (extendMemory (accessAddress { evm with stack } (toAddressMasked word)).2.memory.size
          [(start, size)]).cost) (by
    rw [externalBaseCost_of_glamsterdam_le h, accessAddress_fst hb]
    simpa [accessAddress, hb] using low)
  simp only [extcodecopyStep, popWord, p1, p2, p3, p4, bind, Except.bind, pure, Except.pure,
    chargeGasAndMemory, hc]

/-- From Glamsterdam, EXTCODECOPY that completes has paid its price. -/
theorem extcodecopyStep_paid
    -- The fork is Glamsterdam or later.
    (h : fork ≥ .glamsterdam)
    -- The frame before and after the step, the four operands and the rest of the stack.
    {evm after : Evm fork StateGasMeter}
    {word start offset size : U256} {rest : List U256}
    -- The stack holds the address, the memory start, the code offset and the size.
    (hs : evm.stack.val = word :: start :: offset :: size :: rest)
    -- The step completes with the frame `after`.
    (ok : extcodecopyStep evm = .ok after) :
    -- The price is the access to the address, a warm access more, the copy and the memory growth.
    let price := accountAccessCost fork
      (AccessKind.of (toAddressMasked word) evm.substate.accessedAddresses) + WARM_ACCESS +
        OPCODE_COPY_PER_WORD * wordCount size.toNat +
        (extendMemory evm.memory.size [(start, size)]).cost
    -- The price is at most the gas left.
    price ≤ evm.gas.gasLeft ∧
      -- The step takes the price from the gas left.
      after.gas.gasLeft = evm.gas.gasLeft - price ∧
      -- The account reads hold the address after the step.
      toAddressMasked word ∈ after.state.accountReads := by
  have hb : fork ≥ .berlin := Nat.le_trans (by decide) h
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  · rw [(reads_extcodecopyStep hs ok).1]
    simp
  all_goals
    obtain ⟨s1, s2, s3, stack, p1, p2, p3, p4⟩ : ∃ s1 s2 s3 stack,
        evm.stack.pop = .ok (word, s1) ∧ s1.pop = .ok (start, s2) ∧ s2.pop = .ok (offset, s3) ∧
          s3.pop = .ok (size, stack) := by
      rcases hst : evm.stack with ⟨val, prop⟩
      rw [hst] at hs
      subst hs
      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
    simp only [extcodecopyStep, popWord, p1, p2, p3, p4, bind, Except.bind, pure, Except.pure,
      chargeGasAndMemory, externalBaseCost_of_glamsterdam_le h, accessAddress_fst hb] at ok
    split at ok
    · cases ok
    rename_i e2 hm
    split at hm
    · cases hm
    rename_i e1 hc
    cases hm
    obtain ⟨gas, hg, rfl⟩ := chargeGas_eq_ok_iff_charge.mp hc
    obtain ⟨hle, rfl⟩ := StateGasMeter.charge_eq_ok_iff.mp hg
    split at ok
    · cases ok
    cases ok
    simp only [gas_accessAddress, memory_accessAddress] at hle ⊢
    first
    | exact hle
    | rfl

end EthLib.Execution.Evm
