module

public import EthLib.Execution.Transactions.Process

/-!
# `Blocks.SystemCall.Message`

The message and the starting substate of a system call.

Sources: [EIP-4788][eip-4788] and, from Glamsterdam, [EIP-8037][eip-8037], in Last Call.

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#block-processing
[eip-8037]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8037.md#system-contracts-and-system-transactions
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Transactions (startAccessedAddressesOf)

/-- The gas that a system call starts with, beside its reservoir of state gas.

It is the gas limit, 30,000,000, of the block processing of [EIP-4788][eip-4788].

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#block-processing -/
def SYSTEM_TRANSACTION_GAS : Nat :=
  -- EIP-4788, EIP-2935, EIP-7002, EIP-7251, EIP-8282, EIP-8483: each gives its call 30_000_000 gas.
  30000000

/-- The state gas reservoir of a system call at `fork`. -/
def systemReservoir (fork : Fork) : Nat :=
  -- From Glamsterdam, the state gas of 16 new slots, `64 * 1530 * 16 = 1566720`.
  --
  -- EIP-8037 sets it in System contracts and system transactions.
  if fork ≥ .glamsterdam then GasCosts.STORAGE_SET_STATE_GAS * GasCosts.SYSTEM_MAX_SSTORES_PER_CALL
  -- Before Glamsterdam, no reservoir.
  else 0

/-- The message of a system call to `target` with `calldata`. -/
def systemMessage {fork : Fork} (blockEnv : BlockEnvironment fork) (target : Address)
    (calldata : ByteArray) : Message fork where
  blockEnv := blockEnv
  -- EIP-4788: the call comes from `SYSTEM_ADDRESS`; no EIP fixes its gas price, here the base fee.
  txEnv := { origin := SYSTEM_ADDRESS
             gasPrice := if h : .london ≤ fork then blockEnv.baseFeePerGas h else 0
             blobVersionedHashes := fun _ => [] }
  caller := SYSTEM_ADDRESS
  -- The call goes to the contract at `target`, and runs its code.
  target := some target
  currentTarget := target
  codeAddress := some target
  -- EIP-4788: 30_000_000 gas that nobody pays for, outside the gas limit of the block.
  gas := SYSTEM_TRANSACTION_GAS
  -- EIP-8037: from Glamsterdam, the state gas of 16 new storage slots goes to the reservoir.
  reservoir := systemReservoir fork
  -- EIP-4788: a value of 0, and no transfer.
  value := 0
  shouldTransferValue := false
  calldata := calldata
  -- The code is empty until the call loads the code of `target`.
  code := .empty
  -- A top-level call: depth 0, not static, with the precompiles enabled.
  depth := 0
  isStatic := false
  disablePrecompiles := false

/-- The substate in which a system call to `target` starts, at `fork`. -/
def systemSubstate {fork : Fork} (blockEnv : BlockEnvironment fork) (target : Address) :
    Substate :=
  -- No storage key starts accessed, and no EIP states which addresses start accessed.
  { Substate.empty with
    -- From Glamsterdam, those of the first frame of a transaction with no access list.
    accessedAddresses := if fork ≥ .glamsterdam then
        -- The beneficiary (EIP-3651), and the sender, `target` and the precompiles (EIP-2929).
        startAccessedAddressesOf fork blockEnv.coinbase SYSTEM_ADDRESS target []
      -- Up to BPO5, no address starts accessed.
      else ∅ }

end EthLib.Execution.Blocks
