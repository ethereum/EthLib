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
  have := ceil32_mod initCodeLength
  unfold initCodeCost wordCount WORD_BYTES CODE_INIT_PER_WORD
  omega

/-- From Berlin, SLOAD pays the price of a cold or a warm access to the slot. -/
theorem sloadCost_of_berlin_le {fork : Fork} (h : fork ≥ .berlin) (cold : Bool) :
    sloadCost fork cold = if cold then COLD_STORAGE_ACCESS else WARM_ACCESS := by
  simp [sloadCost, h]

/-- From Berlin, BALANCE pays the price of a cold or a warm access to the account. -/
theorem balanceCost_of_berlin_le {fork : Fork} (h : fork ≥ .berlin) (cold : Bool) :
    balanceCost fork cold = accountAccessCost fork cold := by
  simp [balanceCost, h]

/-- From Berlin to Glamsterdam, EXTCODESIZE and EXTCODECOPY pay the price of an access. -/
theorem externalBaseCost_of_berlin_le {fork : Fork} (h : fork ≥ .berlin)
    (h' : fork < .glamsterdam) (cold : Bool) :
    externalBaseCost fork cold = accountAccessCost fork cold := by
  have hn : ¬ fork ≥ Fork.glamsterdam := Nat.not_le.mpr h'
  simp [externalBaseCost, h, hn]

/-- From Glamsterdam, EXTCODESIZE and EXTCODECOPY also pay a warm access to read the code. -/
theorem externalBaseCost_of_glamsterdam_le {fork : Fork} (h : fork ≥ .glamsterdam)
    (cold : Bool) : externalBaseCost fork cold = accountAccessCost fork cold + WARM_ACCESS := by
  simp [externalBaseCost, h]

/-- From Berlin, EXTCODEHASH pays the price of a cold or a warm access to the account. -/
theorem extcodehashCost_of_berlin_le {fork : Fork} (h : fork ≥ .berlin) (cold : Bool) :
    extcodehashCost fork cold = accountAccessCost fork cold := by
  simp [extcodehashCost, h]

/-- From Berlin, the calls pay the price of a cold or a warm access to the account. -/
theorem callBaseCost_of_berlin_le {fork : Fork} (h : fork ≥ .berlin) (cold : Bool) :
    callBaseCost fork cold = accountAccessCost fork cold := by
  simp [callBaseCost, h]

/-- A call to a warm account pays at most what it pays to a cold one. -/
theorem callBaseCost_le_cold (fork : Fork) (cold : Bool) :
    callBaseCost fork cold ≤ callBaseCost fork true := by
  cases cold
  · simp only [callBaseCost, accountAccessCost, gasSchedule, WARM_ACCESS, Bool.false_eq_true,
      ite_false, ite_true]
    split
    · split <;> omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- A call to a cold account pays at least what it pays to a warm one. -/
theorem callBaseCost_le (fork : Fork) (cold : Bool) :
    callBaseCost fork false ≤ callBaseCost fork cold := by
  cases cold
  · exact Nat.le_refl _
  · exact callBaseCost_le_cold fork false

/-- A cold access to an account costs at least a warm one. -/
theorem accountAccessCost_le (fork : Fork) (cold : Bool) :
    accountAccessCost fork false ≤ accountAccessCost fork cold := by
  cases cold
  · exact Nat.le_refl _
  · unfold accountAccessCost
    simp only [Bool.false_eq_true, ↓reduceIte, gasSchedule]
    split <;> decide

/-- BALANCE of a cold account costs at least that of a warm one. -/
theorem balanceCost_le (fork : Fork) (cold : Bool) :
    balanceCost fork false ≤ balanceCost fork cold := by
  unfold balanceCost
  split
  · exact accountAccessCost_le fork cold
  · exact Nat.le_refl _

/-- EXTCODESIZE and EXTCODECOPY of a cold account cost at least those of a warm one. -/
theorem externalBaseCost_le (fork : Fork) (cold : Bool) :
    externalBaseCost fork false ≤ externalBaseCost fork cold := by
  have := accountAccessCost_le fork cold
  unfold externalBaseCost
  split
  · omega
  · split
    · exact this
    · exact Nat.le_refl _

/-- EXTCODEHASH of a cold account costs at least that of a warm one. -/
theorem extcodehashCost_le (fork : Fork) (cold : Bool) :
    extcodehashCost fork false ≤ extcodehashCost fork cold := by
  unfold extcodehashCost
  split
  · exact accountAccessCost_le fork cold
  · exact Nat.le_refl _

/-- SLOAD of a cold slot costs at least that of a warm one. -/
theorem sloadCost_le (fork : Fork) (cold : Bool) : sloadCost fork false ≤ sloadCost fork cold := by
  cases cold
  · exact Nat.le_refl _
  · unfold sloadCost
    split
    · decide
    · exact Nat.le_refl _

/-- From Istanbul, a byte of call data costs the standard price of its tokens.

A zero byte is one token, and a nonzero byte is four, so EIP-7623 keeps the price of EIP-2028. -/
theorem txData_of_istanbul_le {fork : Fork} (h : fork ≥ .istanbul) :
    TX_DATA_PER_ZERO = TX_DATA_TOKEN_STANDARD ∧
      (gasSchedule fork).TX_DATA_PER_NON_ZERO = 4 * TX_DATA_TOKEN_STANDARD := by
  simp [gasSchedule, h, TX_DATA_PER_ZERO, TX_DATA_TOKEN_STANDARD]

/-- Before Glamsterdam, from London, the refund to clear a slot adds the reset and a listed key.

The reset price is the price to change a slot, and the key is the price of a key of an access list.

EIP-3529 defines it so, with the reset price of EIP-2929, which excludes the cold access. -/
theorem refundStorageClear_of_london_le {fork : Fork} (h : fork ≥ .london)
    (h' : fork < .glamsterdam) :
    (gasSchedule fork).REFUND_STORAGE_CLEAR =
      COLD_STORAGE_WRITE - COLD_STORAGE_ACCESS + (gasSchedule fork).TX_ACCESS_LIST_STORAGE_KEY := by
  have h'' : ¬ fork ≥ Fork.glamsterdam := Nat.not_le.mpr h'
  simp [gasSchedule, h, h'', COLD_STORAGE_WRITE, COLD_STORAGE_ACCESS]

/-- From Glamsterdam, four prices of the gas schedule have the values that EIP-8038 lists.

An address of an access list costs 2900, and a storage key costs 2000.

A cold access to an account costs 3000, and the refund to clear a slot is 11616. -/
theorem gasSchedule_of_glamsterdam_le {fork : Fork} (h : fork ≥ .glamsterdam) :
    (gasSchedule fork).TX_ACCESS_LIST_ADDRESS = 2900 ∧
      (gasSchedule fork).TX_ACCESS_LIST_STORAGE_KEY = 2000 ∧
      (gasSchedule fork).COLD_ACCOUNT_ACCESS = 3000 ∧
      (gasSchedule fork).REFUND_STORAGE_CLEAR = 11616 := by
  dsimp only [gasSchedule]
  simp [h, WARM_ACCESS, COLD_STORAGE_ACCESS, STORAGE_WRITE]

/-- From Pectra, before Glamsterdam, a floor token costs 10 gas, as EIP-7623 sets it.

Before Pectra the value is the same, but no rule reads it. -/
theorem TX_DATA_TOKEN_FLOOR_of_lt_glamsterdam {fork : Fork} (h : fork < .glamsterdam) :
    (gasSchedule fork).TX_DATA_TOKEN_FLOOR = 10 := by
  have before : ¬ fork ≥ .glamsterdam := Nat.not_le.mpr h
  simp [gasSchedule, before]

/-- From Glamsterdam, a floor token costs 16 gas, as EIP-7976 sets it. -/
theorem TX_DATA_TOKEN_FLOOR_of_glamsterdam_le {fork : Fork} (h : fork ≥ .glamsterdam) :
    (gasSchedule fork).TX_DATA_TOKEN_FLOOR = 16 := by
  simp [gasSchedule, h]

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

/-- At every fork with a limit of code, the limit of init code is twice that limit.

EIP-3860 sets that ratio from Shapella on.

Before Shapella the value has the same ratio, but no rule reads it. -/
theorem maxInitCodeSize_eq_two_mul {fork : Fork} {n : Nat} (h : maxCodeSize fork = some n) :
    maxInitCodeSize fork = 2 * n := by
  unfold maxCodeSize at h
  unfold maxInitCodeSize
  dsimp only [gasSchedule] at h ⊢
  split at h
  · cases h
    simp [*]
  · split at h
    · cases h
      have : ¬ fork ≥ Fork.glamsterdam := by assumption
      simp [this]
    · cases h

end EthLib.Execution.Evm
