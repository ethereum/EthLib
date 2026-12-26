module

public import EthLib.Base.Ether
public import EthLib.Base.Fork
public import EthLib.Base.U256
public import EthLib.Execution.Evm.Gas.StateGas
public import EthLib.Execution.Evm.Words

/-!
# `Evm.Gas.Prices`

The gas prices of the EVM, and the other values of the execution layer that change at forks.

Appendix G, Fee Schedule, of the Yellow Paper, Shanghai version, lists most prices.

Source: [`Paper.tex` at `efc5f9a`][yp] of the Yellow Paper.

Appendix G of its Berlin version, at [`beacfbd`][yp-berlin], gives the refunds before London.

Each price that Appendix G lists names its symbol, such as `G_verylow`.

The price of an instruction in a set of Appendix G names that set `W_*` instead.

A price that an EIP adds or changes names that EIP:

- [EIP-2](https://eips.ethereum.org/EIPS/eip-2#specification), contract creation by a transaction
- [EIP-145](https://eips.ethereum.org/EIPS/eip-145#specification), SHL, SHR and SAR
- [EIP-150](https://eips.ethereum.org/EIPS/eip-150#specification), IO, calls and all but one 64th
- [EIP-160](https://eips.ethereum.org/EIPS/eip-160#specification), EXP
- [EIP-211](https://eips.ethereum.org/EIPS/eip-211#specification), RETURNDATASIZE, RETURNDATACOPY
- [EIP-1014](https://eips.ethereum.org/EIPS/eip-1014#specification), CREATE2
- [EIP-1052](https://eips.ethereum.org/EIPS/eip-1052#specification), EXTCODEHASH
- [EIP-1153](https://eips.ethereum.org/EIPS/eip-1153), TLOAD and TSTORE
- [EIP-1344](https://eips.ethereum.org/EIPS/eip-1344#specification), CHAINID
- [EIP-1884](https://eips.ethereum.org/EIPS/eip-1884#specification), SLOAD, BALANCE, EXTCODEHASH
- [EIP-2028](https://eips.ethereum.org/EIPS/eip-2028#specification), call data
- [EIP-2200](https://eips.ethereum.org/EIPS/eip-2200#specification), the price to reset a slot
- [EIP-2929](https://eips.ethereum.org/EIPS/eip-2929#parameters), cold and warm accesses
- [EIP-2930](https://eips.ethereum.org/EIPS/eip-2930#parameters), access lists
- [EIP-3198](https://eips.ethereum.org/EIPS/eip-3198#specification), BASEFEE
- [EIP-3529](https://eips.ethereum.org/EIPS/eip-3529#specification), refunds
- [EIP-3855](https://eips.ethereum.org/EIPS/eip-3855), PUSH0
- [EIP-3860](https://eips.ethereum.org/EIPS/eip-3860#parameters), init code
- [EIP-4399](https://eips.ethereum.org/EIPS/eip-4399#specification), PREVRANDAO
- [EIP-4844](https://eips.ethereum.org/EIPS/eip-4844), BLOBHASH
- [EIP-5656](https://eips.ethereum.org/EIPS/eip-5656), MCOPY
- [EIP-7516](https://eips.ethereum.org/EIPS/eip-7516), BLOBBASEFEE
- [EIP-7623](https://eips.ethereum.org/EIPS/eip-7623#specification), the call data floor
- [EIP-7702](https://eips.ethereum.org/EIPS/eip-7702#parameters), authorizations
- [EIP-7825](https://eips.ethereum.org/EIPS/eip-7825#specification), the gas cap of a transaction
- [EIP-7939](https://eips.ethereum.org/EIPS/eip-7939#specification), CLZ
- [EIP-2780][eip-2780], the parts of a transaction
- [EIP-7843][eip-7843], SLOTNUM
- [EIP-7976][eip-7976], the call data floor
- [EIP-8024][eip-8024], DUPN, SWAPN and EXCHANGE
- [EIP-8037][eip-8037], authorizations, gas limit
- [EIP-8038][eip-8038], accounts, calls and access lists
- [EIP-8141][eip-8141], the instructions of frame transactions

The six from EIP-2780 to EIP-8038 are in Last Call, so their prices may still change.

EIP-8141 is a draft, so its prices may change too.

The blob prices are with the blob fees.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[yp-berlin]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex
[eip-2780]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-2780.md#parameters
[eip-7843]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7843.md#gas-cost
[eip-7976]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7976.md#specification
[eip-8024]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8024.md#specification
[eip-8037]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8037.md#specification
[eip-8038]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8038.md#parameters
[eip-8141]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#introspection
-/

@[expose] public section

namespace EthLib.Execution.Evm

/-! The gas prices that no fork changed.

A price that a fork adds holds from that fork on. -/

namespace GasCosts

/-- The price of the base tier of instructions, `G_base` of Yellow Paper Appendix G. -/
def BASE : Nat := 2
/-- The price of the very low tier, `G_verylow` of Yellow Paper Appendix G. -/
def VERY_LOW : Nat := 3
/-- The price of the low tier, `G_low` of Yellow Paper Appendix G. -/
def LOW : Nat := 5
/-- The price of the mid tier, `G_mid` of Yellow Paper Appendix G. -/
def MID : Nat := 8
/-- The price of the high tier, `G_high` of Yellow Paper Appendix G. -/
def HIGH : Nat := 10

/-- The price to access an account or a storage slot that the transaction already accessed.

It is `G_warmaccess` of Yellow Paper Appendix G.

It is `WARM_STORAGE_READ_COST` of [EIP-2929][eip-2929].

[eip-2929]: https://eips.ethereum.org/EIPS/eip-2929#parameters -/
def WARM_ACCESS : Nat := 100
/-- The price of the first access to a storage slot in a transaction.

It is `G_coldsload` of Yellow Paper Appendix G, and `COLD_SLOAD_COST` of [EIP-2929][eip-2929].

[eip-2929]: https://eips.ethereum.org/EIPS/eip-2929#parameters -/
def COLD_STORAGE_ACCESS : Nat := 2100

/-- The price to set a storage slot from zero to a value that is not zero.

It is `G_sset` of Yellow Paper Appendix G. -/
def STORAGE_SET : Nat := 20000
/-- The price to change a storage slot whose value is not zero.

From Berlin, it includes the price of a cold access to the slot, by EIP-2929.

It is `SSTORE_RESET_GAS` of [EIP-2200][eip-2200].

[EIP-8038][eip-8038] calls it `GAS_STORAGE_UPDATE`.

The `COLD_STORAGE_WRITE` of the rationale of EIP-8038 is a gas estimate from measured run times.

It is not this price.

In Appendix G of the Shanghai paper it is `G_sreset` plus `G_coldsload`, 2900 + 2100.

[eip-2200]: https://eips.ethereum.org/EIPS/eip-2200#specification
[eip-8038]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8038.md#parameters -/
def COLD_STORAGE_WRITE : Nat := 5000

/-- The price of a write that moves a slot away from its original value.

It is `STORAGE_WRITE` of [EIP-8038][eip-8038].

[eip-8038]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8038.md#parameters -/
def STORAGE_WRITE : Nat := 10000

/-- The gas that a call with value gives the callee on top of the gas it passes.

It is `G_callstipend` of Yellow Paper Appendix G. -/
def CALL_STIPEND : Nat := 2300
/-- The price to send value with a call, `G_callvalue` of Yellow Paper Appendix G, up to BPO5. -/
def CALL_VALUE : Nat := 9000
/-- `ACCOUNT_WRITE` of [EIP-8038][eip-8038]: the price to write the leaf values of an account.

From Glamsterdam, the price to send value with a call is this plus the stipend.

[eip-8038]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8038.md#parameters -/
def ACCOUNT_WRITE : Nat := 9000
/-- The price of each attempt of SETSELFDELEGATE, by EIP-7851: a warm access of EIP-8038. -/
def SETSELFDELEGATE_ACCESS_GAS : Nat := WARM_ACCESS
/-- The price of a new indicator of EIP-7851: an account write of EIP-8038. -/
def SETSELFDELEGATE_WRITE_GAS : Nat := ACCOUNT_WRITE
/-- The extra price of a call that creates an account, `G_newaccount` of Yellow Paper Appendix G. -/
def NEW_ACCOUNT : Nat := 25000

/-- The price per byte of the code that a contract creation stores.

It is `G_codedeposit` of Yellow Paper Appendix G. -/
def CODE_DEPOSIT_PER_BYTE : Nat := 200
/-- The price per 32-byte word of init code, `G_initcodeword` of Yellow Paper Appendix G.

It is `INITCODE_WORD_COST` of [EIP-3860][eip-3860].

[eip-3860]: https://eips.ethereum.org/EIPS/eip-3860#parameters -/
def CODE_INIT_PER_WORD : Nat := 2

/-- The price of each authorization of a transaction.

It is `PER_EMPTY_ACCOUNT_COST` of [EIP-7702][eip-7702].

[eip-7702]: https://eips.ethereum.org/EIPS/eip-7702#parameters -/
def AUTH_PER_EMPTY_ACCOUNT : Nat := 25000

/-- A price of zero, `G_zero` of Yellow Paper Appendix G. -/
def ZERO : Nat := 0
/-- The linear price per 32-byte word of memory, `G_memory` of Yellow Paper Appendix G. -/
def MEMORY_PER_WORD : Nat := 3
/-- `GasFastStep` of [EIP-1884][eip-1884]: the price of the fast-step tier, which SELFBALANCE pays.

[eip-1884]: https://eips.ethereum.org/EIPS/eip-1884#specification -/
def FAST_STEP : Nat := 5

/-- An authorization for an account that exists gets back its price minus this.

It is `PER_AUTH_BASE_COST` of [EIP-7702][eip-7702].

Step 7 of the behavior of the EIP refunds `PER_EMPTY_ACCOUNT_COST - PER_AUTH_BASE_COST`.

[eip-7702]: https://eips.ethereum.org/EIPS/eip-7702#parameters -/
def REFUND_AUTH_PER_EXISTING_ACCOUNT : Nat := 12500

/-- The base price of a transaction, `G_transaction` of Yellow Paper Appendix G. -/
def TX_BASE : Nat := 21000
/-- The price per zero byte of call data, `G_txdatazero` of Yellow Paper Appendix G. -/
def TX_DATA_PER_ZERO : Nat := 4
/-- `STANDARD_TOKEN_COST` of [EIP-7623][eip-7623]: the standard price per token of call data.

[eip-7623]: https://eips.ethereum.org/EIPS/eip-7623#specification -/
def TX_DATA_TOKEN_STANDARD : Nat := 4
/-- The largest gas of a transaction, `2^24`, by the gas cap of [EIP-7825][eip-7825].

From Glamsterdam it caps the execution gas only, by [EIP-8037][eip-8037].

The intrinsic gas, or the calldata floor if higher, must then be at most this cap.

[eip-7825]: https://eips.ethereum.org/EIPS/eip-7825#gas-cap
[eip-8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#transaction-validation
-/
def TX_MAX_GAS_LIMIT : Nat := 16777216

/-- The price of the sender of a transaction, at Glamsterdam.

It is `TX_BASE_COST` of [EIP-2780][eip-2780].

[eip-2780]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-2780.md#parameters -/
def TX_BASE_COST : Nat := 12000
/-- The price of a transaction that sends value to another account.

It is `TX_VALUE_COST` of [EIP-2780][eip-2780].

[eip-2780]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-2780.md#parameters -/
def TX_VALUE_COST : Nat := 6000
/-- The price of each authorization of a transaction, at Glamsterdam.

It is `EXECUTION_PER_AUTH_BASE_COST` of the parameter changes of [EIP-8037][eip-8037].

That section defines it as a sum of four parts:

- 1616 for the 101 bytes of an authorization of EIP-7702, at 16 gas per byte
- 3000 for ECRECOVER, which recovers the authority
- 3000 for a cold access to the authority, the price of EIP-8038
- 200 for two warm accesses to store values in the authority

The price of ECRECOVER is in the precompiles, and this file does not import them.

So the definition keeps the number, and a proof checks the sum.

[eip-8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#parameter-changes -/
def EXECUTION_PER_AUTH_BASE_COST : Nat := 7816
/-- The largest gas limit of a transaction, `2^32 - 1`.

It is `TX_MAX_TOTAL_GAS_LIMIT` of [EIP-8037][eip-8037].

[eip-8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#new-parameters -/
def TX_MAX_TOTAL_GAS_LIMIT : Nat := 4294967295

/-- The price of ADD, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_ADD : Nat := VERY_LOW
/-- The price of SUB, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_SUB : Nat := VERY_LOW
/-- The price of MUL, in the set `W_low` of Yellow Paper Appendix H.1. -/
def OPCODE_MUL : Nat := LOW
/-- The price of DIV, in the set `W_low` of Yellow Paper Appendix H.1. -/
def OPCODE_DIV : Nat := LOW
/-- The price of SDIV, in the set `W_low` of Yellow Paper Appendix H.1. -/
def OPCODE_SDIV : Nat := LOW
/-- The price of MOD, in the set `W_low` of Yellow Paper Appendix H.1. -/
def OPCODE_MOD : Nat := LOW
/-- The price of SMOD, in the set `W_low` of Yellow Paper Appendix H.1. -/
def OPCODE_SMOD : Nat := LOW
/-- The price of ADDMOD, in the set `W_mid` of Yellow Paper Appendix H.1. -/
def OPCODE_ADDMOD : Nat := MID
/-- The price of MULMOD, in the set `W_mid` of Yellow Paper Appendix H.1. -/
def OPCODE_MULMOD : Nat := MID
/-- The price of SIGNEXTEND, in the set `W_low` of Yellow Paper Appendix H.1. -/
def OPCODE_SIGNEXTEND : Nat := LOW
/-- The price of LT, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_LT : Nat := VERY_LOW
/-- The price of GT, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_GT : Nat := VERY_LOW
/-- The price of SLT, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_SLT : Nat := VERY_LOW
/-- The price of SGT, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_SGT : Nat := VERY_LOW
/-- The price of EQ, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_EQ : Nat := VERY_LOW
/-- The price of ISZERO, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_ISZERO : Nat := VERY_LOW
/-- The price of AND, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_AND : Nat := VERY_LOW
/-- The price of OR, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_OR : Nat := VERY_LOW
/-- The price of XOR, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_XOR : Nat := VERY_LOW
/-- The price of NOT, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_NOT : Nat := VERY_LOW
/-- The price of BYTE, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_BYTE : Nat := VERY_LOW
/-- The price of SHL, in the set `W_verylow` of Yellow Paper Appendix H.1, from EIP-145. -/
def OPCODE_SHL : Nat := VERY_LOW
/-- The price of SHR, in the set `W_verylow` of Yellow Paper Appendix H.1, from EIP-145. -/
def OPCODE_SHR : Nat := VERY_LOW
/-- The price of SAR, in the set `W_verylow` of Yellow Paper Appendix H.1, from EIP-145. -/
def OPCODE_SAR : Nat := VERY_LOW
/-- The price of CLZ, 5 by the specification of [EIP-7939][eip-7939].

[eip-7939]: https://eips.ethereum.org/EIPS/eip-7939#specification -/
def OPCODE_CLZ : Nat := LOW
/-- The price of JUMP, in the set `W_mid` of Yellow Paper Appendix H.1. -/
def OPCODE_JUMP : Nat := MID
/-- The price of JUMPI, in the set `W_high` of Yellow Paper Appendix H.1. -/
def OPCODE_JUMPI : Nat := HIGH
/-- The price of JUMPDEST, `G_jumpdest` of Yellow Paper Appendix G. -/
def OPCODE_JUMPDEST : Nat := 1
/-- The price of CALLDATALOAD, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_CALLDATALOAD : Nat := VERY_LOW
/-- The price of BLOCKHASH, `G_blockhash` of Yellow Paper Appendix G. -/
def OPCODE_BLOCKHASH : Nat := 20
/-- The price of COINBASE, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_COINBASE : Nat := BASE
/-- The price of POP, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_POP : Nat := BASE
/-- The price of MSIZE, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_MSIZE : Nat := BASE
/-- The price of PC, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_PC : Nat := BASE
/-- The price of GAS, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_GAS : Nat := BASE
/-- The price of ADDRESS, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_ADDRESS : Nat := BASE
/-- The price of ORIGIN, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_ORIGIN : Nat := BASE
/-- The price of CALLER, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_CALLER : Nat := BASE
/-- The price of CALLVALUE, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_CALLVALUE : Nat := BASE
/-- The price of CALLDATASIZE, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_CALLDATASIZE : Nat := BASE
/-- The price of CODESIZE, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_CODESIZE : Nat := BASE
/-- The price of GASPRICE, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_GASPRICE : Nat := BASE
/-- The price of TIMESTAMP, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_TIMESTAMP : Nat := BASE
/-- The price of NUMBER, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_NUMBER : Nat := BASE
/-- The price of GASLIMIT, in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_GASLIMIT : Nat := BASE
/-- The price of PREVRANDAO, DIFFICULTY before EIP-4399.

It is in the set `W_base` of Yellow Paper Appendix H.1. -/
def OPCODE_PREVRANDAO : Nat := BASE
/-- The price of RETURNDATASIZE, in the set `W_base` of Yellow Paper Appendix H.1, from EIP-211. -/
def OPCODE_RETURNDATASIZE : Nat := BASE
/-- The price of CHAINID, in the set `W_base` of Yellow Paper Appendix H.1, from EIP-1344. -/
def OPCODE_CHAINID : Nat := BASE
/-- The price of SELFBALANCE, in the set `W_low` of Yellow Paper Appendix H.1, from EIP-1884. -/
def OPCODE_SELFBALANCE : Nat := FAST_STEP
/-- The price of BASEFEE, in the set `W_base` of Yellow Paper Appendix H.1, from EIP-3198. -/
def OPCODE_BASEFEE : Nat := BASE
/-- The price of BLOBBASEFEE, 2 by the specification of [EIP-7516][eip-7516].

[eip-7516]: https://eips.ethereum.org/EIPS/eip-7516#specification -/
def OPCODE_BLOBBASEFEE : Nat := BASE
/-- The price of SLOTNUM, the fixed fee of 2 of [EIP-7843][eip-7843].

[eip-7843]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7843.md#gas-cost -/
def OPCODE_SLOTNUM : Nat := BASE
/-- `HASH_OPCODE_GAS` of [EIP-4844][eip-4844]: the price of BLOBHASH.

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#parameters -/
def OPCODE_BLOBHASH : Nat := 3
/-- The price of PUSH1 to PUSH32, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_PUSH : Nat := VERY_LOW
/-- The price of PUSH0, in the set `W_base` of Yellow Paper Appendix H.1, from EIP-3855. -/
def OPCODE_PUSH0 : Nat := BASE
/-- The price of DUP1 to DUP16, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_DUP : Nat := VERY_LOW
/-- The price of SWAP1 to SWAP16, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_SWAP : Nat := VERY_LOW
/-- The price of DUPN, 3 by step 1 of its specification in [EIP-8024][eip-8024].

[eip-8024]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8024.md#specification -/
def OPCODE_DUPN : Nat := VERY_LOW
/-- The price of SWAPN, 3 by step 1 of its specification in [EIP-8024][eip-8024].

[eip-8024]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8024.md#specification -/
def OPCODE_SWAPN : Nat := VERY_LOW
/-- The price of EXCHANGE, 3 by step 1 of its specification in [EIP-8024][eip-8024].

[eip-8024]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8024.md#specification -/
def OPCODE_EXCHANGE : Nat := VERY_LOW
/-- The price of TLOAD, 100: that of a warm SLOAD, by [EIP-1153][eip-1153].

[eip-1153]: https://eips.ethereum.org/EIPS/eip-1153#specification -/
def OPCODE_TLOAD : Nat := WARM_ACCESS
/-- The price of TSTORE, 100: that of a warm SSTORE of a dirty slot, by [EIP-1153][eip-1153].

[eip-1153]: https://eips.ethereum.org/EIPS/eip-1153#specification -/
def OPCODE_TSTORE : Nat := WARM_ACCESS

/-- The price of VOUCH, from [EIP-8565][eip8565].

[eip8565]: https://github.com/ethereum/EIPs/blob/70b153fe0fa9a472de8debaaa8e1b0cf83fc1c12/EIPS/eip-8565.md#parameters
-/
def OPCODE_VOUCH : Nat := 100

/-- The price of TXPARAM, from EIP-8141. -/
def OPCODE_TXPARAM : Nat := BASE
/-- The price of FRAMEDATALOAD, from EIP-8141, that of CALLDATALOAD. -/
def OPCODE_FRAMEDATALOAD : Nat := VERY_LOW
/-- The price of FRAMEPARAM, from EIP-8141. -/
def OPCODE_FRAMEPARAM : Nat := BASE
/-- The price of HASCLAIM, from EIP-8141. -/
def OPCODE_HASCLAIM : Nat := VERY_LOW
/-- The price of HASCLAIM for each word of the claim that it reads, from EIP-8141. -/
def OPCODE_HASCLAIM_PER_WORD : Nat := 3

/-- The base price of RETURNDATACOPY, from EIP-211.

It is `G_verylow` of the set `W_copy` of Yellow Paper Appendix H.1. -/
def OPCODE_RETURNDATACOPY_BASE : Nat := VERY_LOW
/-- The price per copied word of RETURNDATACOPY, from EIP-211.

It is `G_copy` of Yellow Paper Appendix G. -/
def OPCODE_RETURNDATACOPY_PER_WORD : Nat := 3
/-- The base price of CALLDATACOPY, `G_verylow` of the set `W_copy` of Yellow Paper Appendix H.1. -/
def OPCODE_CALLDATACOPY_BASE : Nat := VERY_LOW
/-- The base price of CODECOPY, `G_verylow` of the set `W_copy` of Yellow Paper Appendix H.1. -/
def OPCODE_CODECOPY_BASE : Nat := VERY_LOW
/-- The base price of FRAMEDATACOPY, from EIP-8141, that of CALLDATACOPY. -/
def OPCODE_FRAMEDATACOPY_BASE : Nat := VERY_LOW
/-- The base price of MCOPY, `G_verylow` of the set `W_copy`, by [EIP-5656][eip-5656].

[eip-5656]: https://eips.ethereum.org/EIPS/eip-5656#gas-costs -/
def OPCODE_MCOPY_BASE : Nat := VERY_LOW
/-- The base price of MLOAD, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_MLOAD_BASE : Nat := VERY_LOW
/-- The base price of MSTORE, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_MSTORE_BASE : Nat := VERY_LOW
/-- The base price of MSTORE8, in the set `W_verylow` of Yellow Paper Appendix H.1. -/
def OPCODE_MSTORE8_BASE : Nat := VERY_LOW
/-- The price per copied word of CALLDATACOPY, CODECOPY and EXTCODECOPY.

It is `G_copy` of Yellow Paper Appendix G.

MCOPY pays it too, by the gas costs of [EIP-5656][eip-5656].

[eip-5656]: https://eips.ethereum.org/EIPS/eip-5656#gas-costs -/
def OPCODE_COPY_PER_WORD : Nat := 3
/-- The base price of CREATE, and of CREATE2 from EIP-1014.

It is `G_create` of Yellow Paper Appendix G. -/
def OPCODE_CREATE_BASE : Nat := 32000
/-- The base price of EXP, `G_exp` of Yellow Paper Appendix G. -/
def OPCODE_EXP_BASE : Nat := 10
/-- The base price of KECCAK256, `G_keccak256` of Yellow Paper Appendix G. -/
def OPCODE_KECCAK256_BASE : Nat := 30
/-- The price per hashed word of KECCAK256, `G_keccak256word` of Yellow Paper Appendix G. -/
def OPCODE_KECCAK256_PER_WORD : Nat := 6
/-- The base price of LOG0 to LOG4, `G_log` of Yellow Paper Appendix G. -/
def OPCODE_LOG_BASE : Nat := 375
/-- The price per logged byte, `G_logdata` of Yellow Paper Appendix G. -/
def OPCODE_LOG_DATA_PER_BYTE : Nat := 8
/-- The price per log topic, `G_logtopic` of Yellow Paper Appendix G. -/
def OPCODE_LOG_TOPIC : Nat := 375
end GasCosts

open EthLib.Base (Fork U256)
open GasCosts

-- A price that a fork changed is a function of the fork, with one branch per change.
--
-- A price that also depends on an access or an input takes that as a second argument.
--
-- The prices that no fork changed are the constants above.
--
-- A symbol `G_*` or `R_*` is in Appendix G of the Yellow Paper, Berlin or Shanghai version.

/-- The kind of an access to an address or a storage slot, by [EIP-2929][eip-2929].

An access is cold when its address or slot is not yet among those that the transaction accessed.

Those start with the sender, the target, the precompiles, the access list and the coinbase.

Before Berlin, every access counts as warm: no price depends on earlier accesses.

[eip-2929]: https://eips.ethereum.org/EIPS/eip-2929#specification -/
inductive AccessKind where
  /-- An access to an address or a slot that the transaction has not accessed yet, from Berlin. -/
  | cold
  /-- An access to an address or a slot that the transaction has accessed, or one before Berlin. -/
  | warm
  deriving DecidableEq, Repr

/-- The kind of an access to `item`: warm when `item` is among the `accessed` ones, else cold. -/
def AccessKind.of {α γ : Type} [Membership α γ] (item : α) (accessed : γ)
    [Decidable (item ∈ accessed)] : AccessKind :=
  if item ∈ accessed then .warm else .cold

/-- The price of SLOAD.

From Berlin, it is the price of a cold or a warm access to the slot.

Before Berlin, it does not depend on the access. -/
def sloadCost (fork : Fork) (access : AccessKind) : Nat :=
  if fork ≥ .berlin then
    -- `G_coldsload` or `G_warmaccess` of Appendix G, which replace 800, by EIP-2929 §Parameters.
    match access with
    | .cold => COLD_STORAGE_ACCESS
    | .warm => WARM_ACCESS
  else if fork ≥ .istanbul then
    -- EIP-1884 §Specification raises the price from 200 to 800.
    800
  else if fork ≥ .tangerineWhistle then
    -- EIP-150 §Specification raises the price from 50 to 200.
    200
  else 50

/-- The price of a cold or a warm access to an account at `fork`. -/
def accountAccessCost (fork : Fork) (access : AccessKind) : Nat :=
  match access with
  -- `G_coldaccountaccess`: 2600 from Berlin (EIP-2929, Parameters).
  --
  -- 3000 from Glamsterdam (EIP-8038, Parameters).
  | .cold => if fork ≥ .glamsterdam then 3000 else 2600
  -- `G_warmaccess`, 100 (EIP-2929, Parameters).
  | .warm => WARM_ACCESS

/-- `G_expbyte`, the price per byte of the exponent of EXP. -/
def expPerByteCost (fork : Fork) : Nat :=
  -- 50 from Spurious Dragon (EIP-160, Specification), 10 before.
  if fork ≥ .spuriousDragon then 50 else 10

/-- `G_selfdestruct`, the base price of SELFDESTRUCT. -/
def selfdestructBaseCost (fork : Fork) : Nat :=
  -- 5000 from Tangerine Whistle (EIP-150, Specification), 0 before.
  if fork ≥ .tangerineWhistle then 5000 else 0

/-- The extra execution gas of a SELFDESTRUCT that creates an account. -/
def selfdestructNewAccountCost (fork : Fork) : Nat :=
  -- From Glamsterdam, `ACCOUNT_WRITE`, 9000 (EIP-8038, SELFDESTRUCT).
  if fork ≥ .glamsterdam then ACCOUNT_WRITE
  -- `G_newaccount`, 25000, from Tangerine Whistle (EIP-150, Specification).
  else if fork ≥ .tangerineWhistle then 25000
  -- None before.
  else 0

/-- `G_txcreate`, the extra price of a transaction that creates a contract. -/
def txCreateCost (fork : Fork) : Nat :=
  -- 32000 from Homestead, which raises a creation from 21000 to 53000 (EIP-2, item 1), 0 before.
  if fork ≥ .homestead then 32000 else 0

/-- `G_txdatanonzero`, the price per nonzero byte of call data. -/
def txDataNonZeroCost (fork : Fork) : Nat :=
  -- 16 from Istanbul (EIP-2028, Specification), 68 before.
  if fork ≥ .istanbul then 16 else 68

/-- `TOTAL_COST_FLOOR_PER_TOKEN`, the floor price per token of call data, read from Pectra. -/
def txDataTokenFloor (fork : Fork) : Nat :=
  -- 16 from Glamsterdam (EIP-7976, Specification).
  if fork ≥ .glamsterdam then 16
  -- 10 from Pectra (EIP-7623, Specification).
  else 10

/-- `G_accesslistaddress`, the price per address of an access list, read from Berlin. -/
def accessListAddressCost (fork : Fork) : Nat :=
  -- From Glamsterdam, the cold minus the warm price, 2900 (EIP-8038, Conversion to gas costs).
  if fork ≥ .glamsterdam then accountAccessCost fork .cold - WARM_ACCESS
  -- `ACCESS_LIST_ADDRESS_COST`, 2400, from Berlin (EIP-2930, Parameters).
  else 2400

/-- `G_accessliststorage`, the price per storage key of an access list, read from Berlin. -/
def accessListStorageKeyCost (fork : Fork) : Nat :=
  -- From Glamsterdam, the cold minus the warm price, 2000 (EIP-8038, Conversion to gas costs).
  if fork ≥ .glamsterdam then COLD_STORAGE_ACCESS - WARM_ACCESS
  -- `ACCESS_LIST_STORAGE_KEY_COST`, 1900, from Berlin (EIP-2930, Parameters).
  else 1900

/-- `R_sclear`, the refund to clear a storage slot whose value is not zero. -/
def storageClearRefund (fork : Fork) : Nat :=
  -- From Glamsterdam, `(STORAGE_WRITE + COLD_STORAGE_ACCESS) * 4800 / 5000 = 11616`.
  --
  -- EIP-8038 gives the formula in Conversion to gas costs, and 11616 in Parameters.
  --
  -- The product comes first, so the division in `Nat` is exact: `12100 * 4800 = 11616 * 5000`.
  if fork ≥ .glamsterdam then (STORAGE_WRITE + COLD_STORAGE_ACCESS) * 4800 / 5000
  -- 4800 from London (EIP-3529, Parameters, item 2).
  else if fork ≥ .london then 4800
  -- 15000 before, in the Berlin Yellow Paper.
  else 15000

/-- `R_selfdestruct`, the refund for each account that SELFDESTRUCT destroys. -/
def selfdestructRefund (fork : Fork) : Nat :=
  -- 0 from London (EIP-3529, Parameters, item 1), 24000 before, in the Berlin Yellow Paper.
  if fork ≥ .london then 0 else 24000

namespace GasCosts

/-- `CREATE_ACCESS`, the write and the cold access of a deployed account: 9000 + 3000 = 12000.

[EIP-8038][eip-8038] gives it in Parameters and CREATE/CREATE2.

It reads the cold price of Glamsterdam: a fork that changes that price restates it.

[eip-8038]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8038.md#createcreate2
-/
def CREATE_ACCESS : Nat := ACCOUNT_WRITE + accountAccessCost .glamsterdam .cold

end GasCosts

/-- The price of BALANCE.

From Berlin, it is the price of a cold or a warm access to the account.

Before Berlin, it does not depend on the access. -/
def balanceCost (fork : Fork) (access : AccessKind) : Nat :=
  if fork ≥ .berlin then
    -- EIP-2929 §Specification replaces the price of 700 with the price of the access.
    accountAccessCost fork access
  else if fork ≥ .istanbul then
    -- EIP-1884 §Specification raises the price from 400 to 700.
    700
  else if fork ≥ .tangerineWhistle then
    -- EIP-150 §Specification raises the price from 20 to 400.
    400
  else 20

/-- The price of EXTCODESIZE, and the base price of EXTCODECOPY.

From Berlin, it is the price of a cold or a warm access to the account.

From Glamsterdam, it adds the price of a warm access for the read of the code.

Before Berlin, it does not depend on the access. -/
def externalBaseCost (fork : Fork) (access : AccessKind) : Nat :=
  if fork ≥ .glamsterdam then
    -- EIP-8038 §EXT* family update adds a warm access for the second read.
    accountAccessCost fork access + WARM_ACCESS
  else if fork ≥ .berlin then
    -- EIP-2929 §Specification replaces the price of 700 with the price of the access.
    accountAccessCost fork access
  else if fork ≥ .tangerineWhistle then
    -- EIP-150 §Specification raises the price from 20 to 700.
    700
  else 20

/-- The price of EXTCODEHASH, which EIP-1052 adds at Constantinople at 400, by its specification.

From Berlin, it is the price of a cold or a warm access to the account.

Before Berlin, it does not depend on the access. -/
def extcodehashCost (fork : Fork) (access : AccessKind) : Nat :=
  if fork ≥ .berlin then
    -- EIP-2929 §Specification replaces the price of 700 with the price of the access.
    accountAccessCost fork access
  else if fork ≥ .istanbul then
    -- EIP-1884 §Specification raises the price from 400 to 700.
    700
  else 400

/-- The base price of CALL, CALLCODE, DELEGATECALL and STATICCALL.

From Berlin, it is the price of a cold or a warm access to the account.

Before Berlin, it does not depend on the access. -/
def callBaseCost (fork : Fork) (access : AccessKind) : Nat :=
  if fork ≥ .berlin then
    -- EIP-2929 §Specification replaces the price of 700 with the price of the access.
    accountAccessCost fork access
  else if fork ≥ .tangerineWhistle then
    -- EIP-150 §Specification raises the price from 40 to 700.
    700
  else 40

/-- The most gas that a call can pass on: all but one 64th of the gas, rounded up.

The limit holds from Tangerine Whistle.

Source: EIP-150 §Specification, and the function `L` of Appendix H.1 of the Yellow Paper. -/
def maxMessageCallGas (gas : Nat) : Nat :=
  gas - gas / 64

/-- The price of init code: 2 gas per 32-byte word.

The price holds from Shanghai.

It is `initcode_cost` of [EIP-3860][eip-3860], with its `INITCODE_WORD_COST`.

[eip-3860]: https://eips.ethereum.org/EIPS/eip-3860#parameters -/
def initCodeCost (initCodeLength : Nat) : Nat :=
  CODE_INIT_PER_WORD * wordCount initCodeLength

/-- The most bytes of code that a creation may deploy at `fork`, or none for no bound.

`MAX_CODE_SIZE` of [EIP-170][eip-170] sets it at 24576 at Spurious Dragon.

[EIP-7954][eip-7954] raises it to 65536 at Glamsterdam.

[eip-170]: https://eips.ethereum.org/EIPS/eip-170#parameters
[eip-7954]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7954.md#specification
-/
def maxCodeSize (fork : Fork) : Option Nat :=
  -- 65536 from Glamsterdam (EIP-7954, Specification).
  if fork ≥ .glamsterdam then some 65536
  -- 24576 from Spurious Dragon, `MAX_CODE_SIZE` (EIP-170, Parameters).
  else if fork ≥ .spuriousDragon then some 24576
  -- No bound before Spurious Dragon.
  else none

/-- The most bytes of init code at `fork`, or none for no bound.

`MAX_INITCODE_SIZE` of [EIP-3860][eip-3860] sets it at 49152 at Shapella, twice the code limit.

[EIP-7954][eip-7954] raises it to 131072 at Glamsterdam, and keeps that ratio.

[eip-3860]: https://eips.ethereum.org/EIPS/eip-3860#parameters
[eip-7954]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7954.md#specification
-/
def maxInitCodeSize (fork : Fork) : Option Nat :=
  -- 131072 from Glamsterdam (EIP-7954, Specification).
  if fork ≥ .glamsterdam then some 131072
  -- 49152 from Shapella, `MAX_INITCODE_SIZE` (EIP-3860, Parameters).
  else if fork ≥ .shapella then some 49152
  -- No bound before Shapella.
  else none

end EthLib.Execution.Evm
