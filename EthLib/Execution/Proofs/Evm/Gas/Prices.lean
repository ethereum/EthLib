module

public import EthLib.Execution.Evm.Gas.Prices
public import EthLib.Execution.Proofs.Evm.Words

/-!
# Proofs: `Evm.Gas.Prices`

A call passes on at most the gas it has, and at least 63 64ths of it.

From Berlin, an access to an account or a slot pays the cold or the warm price.

The token prices of EIP-7623 and the refund of EIP-3529 agree with the prices they derive from.

The prices that EIP-8038 derives from other prices have the values of its table.

From Shapella on, the limit of init code is twice the limit of code, as EIP-3860 defines it.
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256)
open GasCosts

/-- A call passes on at most the gas it has. -/
theorem maxMessageCallGas_le (gas : Nat) : maxMessageCallGas gas ≤ gas := by
  unfold maxMessageCallGas
  omega

/-- A call passes on at least 63 64ths of the gas it has. -/
theorem maxMessageCallGas_ge (gas : Nat) : 63 * gas ≤ 64 * maxMessageCallGas gas := by
  unfold maxMessageCallGas
  omega

/-- The price of init code as 2 times the length rounded up to whole words, over 32. -/
theorem initCodeCost_eq (initCodeLength : Nat) :
    initCodeCost initCodeLength = CODE_INIT_PER_WORD * ceil32 initCodeLength / 32 := by
  unfold initCodeCost ceil32 wordCount Nat.ceilDiv WORD_BYTES CODE_INIT_PER_WORD
  omega

/-- Two accesses have the same kind when their items are accessed in the same cases. -/
theorem AccessKind.of_congr {α β γ δ : Type} [Membership α γ] [Membership β δ] {a : α}
    {s : γ} {b : β} {t : δ} [Decidable (a ∈ s)] [Decidable (b ∈ t)] (h : a ∈ s ↔ b ∈ t) :
    AccessKind.of a s = AccessKind.of b t := by
  simp only [AccessKind.of, h]

/-- From Berlin, SLOAD pays the price of a cold or a warm access to the slot. -/
theorem sloadCost_of_berlin_le {fork : Fork} (h : fork ≥ .berlin) (access : AccessKind) :
    sloadCost fork access = if access = .cold then COLD_STORAGE_ACCESS else WARM_ACCESS := by
  cases access <;> simp [sloadCost, h]

/-- From Berlin, BALANCE pays the price of a cold or a warm access to the account. -/
theorem balanceCost_of_berlin_le {fork : Fork} (h : fork ≥ .berlin) (access : AccessKind) :
    balanceCost fork access = accountAccessCost fork access := by
  simp [balanceCost, h]

/-- From Berlin to Glamsterdam, EXTCODESIZE and EXTCODECOPY pay the price of an access. -/
theorem externalBaseCost_of_berlin_le {fork : Fork} (h : fork ≥ .berlin)
    (h' : fork < .glamsterdam) (access : AccessKind) :
    externalBaseCost fork access = accountAccessCost fork access := by
  have hn : ¬ fork ≥ Fork.glamsterdam := Nat.not_le.mpr h'
  simp [externalBaseCost, h, hn]

/-- From Glamsterdam, EXTCODESIZE and EXTCODECOPY also pay a warm access to read the code. -/
theorem externalBaseCost_of_glamsterdam_le {fork : Fork} (h : fork ≥ .glamsterdam)
    (access : AccessKind) :
    externalBaseCost fork access = accountAccessCost fork access + WARM_ACCESS := by
  simp [externalBaseCost, h]

/-- From Berlin, EXTCODEHASH pays the price of a cold or a warm access to the account. -/
theorem extcodehashCost_of_berlin_le {fork : Fork} (h : fork ≥ .berlin) (access : AccessKind) :
    extcodehashCost fork access = accountAccessCost fork access := by
  simp [extcodehashCost, h]

/-- From Berlin, the calls pay the price of a cold or a warm access to the account. -/
theorem callBaseCost_of_berlin_le {fork : Fork} (h : fork ≥ .berlin) (access : AccessKind) :
    callBaseCost fork access = accountAccessCost fork access := by
  simp [callBaseCost, h]

/-- A call to a warm account pays at most what it pays to a cold one. -/
theorem callBaseCost_le_cold (fork : Fork) (access : AccessKind) :
    callBaseCost fork access ≤ callBaseCost fork .cold := by
  cases access
  · exact Nat.le_refl _
  · simp only [callBaseCost, accountAccessCost, WARM_ACCESS]
    split
    · split <;> omega
    · exact Nat.le_refl _

/-- A call to a cold account pays at least what it pays to a warm one. -/
theorem callBaseCost_le (fork : Fork) (access : AccessKind) :
    callBaseCost fork .warm ≤ callBaseCost fork access := by
  cases access
  · exact callBaseCost_le_cold fork .warm
  · exact Nat.le_refl _

/-- A cold access to an account costs at least a warm one. -/
theorem accountAccessCost_le (fork : Fork) (access : AccessKind) :
    accountAccessCost fork .warm ≤ accountAccessCost fork access := by
  cases access
  · simp only [accountAccessCost]
    split <;> decide
  · exact Nat.le_refl _

/-- BALANCE of a cold account costs at least that of a warm one. -/
theorem balanceCost_le (fork : Fork) (access : AccessKind) :
    balanceCost fork .warm ≤ balanceCost fork access := by
  unfold balanceCost
  split
  · exact accountAccessCost_le fork access
  · exact Nat.le_refl _

/-- EXTCODESIZE and EXTCODECOPY of a cold account cost at least those of a warm one. -/
theorem externalBaseCost_le (fork : Fork) (access : AccessKind) :
    externalBaseCost fork .warm ≤ externalBaseCost fork access := by
  have := accountAccessCost_le fork access
  unfold externalBaseCost
  split
  · omega
  · split
    · exact this
    · exact Nat.le_refl _

/-- EXTCODEHASH of a cold account costs at least that of a warm one. -/
theorem extcodehashCost_le (fork : Fork) (access : AccessKind) :
    extcodehashCost fork .warm ≤ extcodehashCost fork access := by
  unfold extcodehashCost
  split
  · exact accountAccessCost_le fork access
  · exact Nat.le_refl _

/-- SLOAD of a cold slot costs at least that of a warm one. -/
theorem sloadCost_le (fork : Fork) (access : AccessKind) :
    sloadCost fork .warm ≤ sloadCost fork access := by
  cases access
  · unfold sloadCost
    split
    · decide
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- From Istanbul, a byte of call data costs the standard price of its tokens.

A zero byte is one token, and a nonzero byte is four, so EIP-7623 keeps the price of EIP-2028. -/
theorem txData_of_istanbul_le {fork : Fork} (h : fork ≥ .istanbul) :
    TX_DATA_PER_ZERO = TX_DATA_TOKEN_STANDARD ∧
      txDataNonZeroCost fork = 4 * TX_DATA_TOKEN_STANDARD := by
  simp [txDataNonZeroCost, h, TX_DATA_PER_ZERO, TX_DATA_TOKEN_STANDARD]

/-- Before Glamsterdam, from London, the refund to clear a slot adds the reset and a listed key.

The reset price is the price to change a slot, and the key is the price of a key of an access list.

EIP-3529 defines it so, with the reset price of EIP-2929, which excludes the cold access. -/
theorem refundStorageClear_of_london_le {fork : Fork} (h : fork ≥ .london)
    (h' : fork < .glamsterdam) :
    storageClearRefund fork =
      COLD_STORAGE_WRITE - COLD_STORAGE_ACCESS + accessListStorageKeyCost fork := by
  have h'' : ¬ fork ≥ Fork.glamsterdam := Nat.not_le.mpr h'
  simp [storageClearRefund, accessListStorageKeyCost, h, h'', COLD_STORAGE_WRITE,
    COLD_STORAGE_ACCESS]

/-- From Glamsterdam, four prices have the values that EIP-8038 lists.

An address of an access list costs 2900, and a storage key costs 2000.

A cold access to an account costs 3000, and the refund to clear a slot is 11616. -/
theorem eip8038Prices_of_glamsterdam_le {fork : Fork} (h : fork ≥ .glamsterdam) :
    accessListAddressCost fork = 2900 ∧
      accessListStorageKeyCost fork = 2000 ∧
      accountAccessCost fork .cold = 3000 ∧
      storageClearRefund fork = 11616 := by
  dsimp only [accessListAddressCost, accessListStorageKeyCost, accountAccessCost,
    storageClearRefund]
  simp [h, WARM_ACCESS, COLD_STORAGE_ACCESS, STORAGE_WRITE]

/-- From Pectra, before Glamsterdam, a floor token costs 10 gas, as EIP-7623 sets it.

Before Pectra the value is the same, but no rule reads it. -/
theorem txDataTokenFloor_of_lt_glamsterdam {fork : Fork} (h : fork < .glamsterdam) :
    txDataTokenFloor fork = 10 := by
  have before : ¬ fork ≥ .glamsterdam := Nat.not_le.mpr h
  simp [txDataTokenFloor, before]

/-- From Glamsterdam, a floor token costs 16 gas, as EIP-7976 sets it. -/
theorem txDataTokenFloor_of_glamsterdam_le {fork : Fork} (h : fork ≥ .glamsterdam) :
    txDataTokenFloor fork = 16 := by
  simp [txDataTokenFloor, h]

/-- The price to access and write the account of a creation is 12000.

It is `CREATE_ACCESS` of EIP-8038 §Parameters. -/
theorem createAccess_eq : CREATE_ACCESS = 12000 := by
  decide

/-- EIP-170 limits code to 24576 bytes from Spurious Dragon.

EIP-7954 raises the limit to 65536 bytes at Glamsterdam.

Before Spurious Dragon, code has no limit. -/
theorem maxCodeSize_eq (fork : Fork) :
    maxCodeSize fork =
      if fork ≥ .glamsterdam then some 65536
      else if fork ≥ .spuriousDragon then some 24576
      else none := rfl

/-- From Shapella, the bound of init code is twice the bound of code (EIP-3860, EIP-7954).

Before Shapella, init code has no bound. -/
theorem maxInitCodeSize_eq {fork : Fork} :
    maxInitCodeSize fork = if fork ≥ .shapella then (maxCodeSize fork).map (2 * ·) else none := by
  -- One case per fork.
  cases fork <;> decide

end EthLib.Execution.Evm
