module

public import EthLib.Execution.Transactions.Process

/-!
# `Blocks.SystemCall.Message`

The message and the substate that a system call starts with.

Sources: [EIP-4788][eip-4788], which later system calls follow.

From Glamsterdam, [EIP-8037][eip-8037], in Last Call, adds the reservoir of state gas.

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#block-processing
[eip-8037]: https://eips.ethereum.org/EIPS/eip-8037#system-contracts-and-system-transactions
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.Transactions (startAccessedAddressesOf)

/-- The gas that a system call starts with, `30_000_000`, beside its reservoir of state gas.

EIP-4788, EIP-2935, EIP-7002, EIP-7251 and EIP-8282 each give it as the gas limit of their call.

From Glamsterdam, EIP-8037 adds the reservoir to that limit. -/
def SYSTEM_TRANSACTION_GAS : Nat := 30000000

/-- The state gas reservoir of a system call at `fork`, which [EIP-8037][eip-8037] adds.

From Glamsterdam, it is `STATE_BYTES_PER_STORAGE_SET * CPSB * SYSTEM_MAX_SSTORES_PER_CALL`.

That is `64 * 1530 * 16 = 1566720`, and it is 0 before Glamsterdam.

[eip-8037]: https://eips.ethereum.org/EIPS/eip-8037#system-contracts-and-system-transactions -/
def systemReservoir (fork : Fork) : Nat :=
  (gasSchedule fork).SYSTEM_RESERVOIR

/-- The message of a system call to `target` with the data `data`, at `fork`.

It comes from the system address, with 30,000,000 gas and no value.

Its code is empty until the call reads the code of `target`. -/
def systemMessage {fork : Fork} (env : BlockEnvironment fork) (target : Address)
    (data : ByteArray) : Message fork where
  blockEnv := env
  -- EIP-4788: the call runs as `SYSTEM_ADDRESS`.
  --
  -- The price per gas is the base fee, which no EIP states.
  txEnv := { origin := SYSTEM_ADDRESS
             gasPrice := if h : .london ≤ fork then env.baseFeePerGas h else 0
             blobVersionedHashes := fun _ => [] }
  caller := SYSTEM_ADDRESS
  target := some target
  currentTarget := target
  -- EIP-4788: a gas limit of 30000000; EIP-2935, EIP-7002, EIP-7251 and EIP-8282 agree.
  --
  -- This gas does not count against the gas limit of the block, and nobody pays for it.
  --
  -- So the call adds to neither gas count of the block.
  gas := SYSTEM_TRANSACTION_GAS
  -- EIP-8037: from Glamsterdam, the extra state gas goes to the state gas reservoir.
  --
  -- That reservoir holds the state gas of 16 new storage slots.
  reservoir := systemReservoir fork
  -- EIP-4788: a value of 0.
  value := 0
  data := data
  codeAddress := some target
  code := .empty
  depth := 0
  shouldTransferValue := false
  isStatic := false
  disablePrecompiles := false

/-- The substate of a system call to `target` when its message starts, at `fork`.

Up to BPO5, no address starts accessed.

From Glamsterdam, the call starts as a transaction from the system address with no access list. -/
def systemSubstate {fork : Fork} (env : BlockEnvironment fork) (target : Address) : Substate :=
  -- No EIP states which addresses a system call starts with accessed.
  --
  -- From Glamsterdam, the call starts as the first frame of a transaction with no access list.
  --
  -- No storage key starts accessed.
  { Substate.empty with
    accessedAddresses := if fork ≥ .glamsterdam then
        -- The beneficiary, the precompiles, the system address and `target` start accessed.
        startAccessedAddressesOf fork env.coinbase SYSTEM_ADDRESS target []
      -- Up to BPO5, no address starts accessed.
      else ∅ }

end EthLib.Execution.Blocks
