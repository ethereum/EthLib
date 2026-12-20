module

public import EthLib.Base.Fork
public import EthLib.Base.U256
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Execution.Evm.Log

/-!
# `Evm.TransferLog`

From Glamsterdam, every move of ether to another account writes a log, by EIP-7708.

The value of a transaction, of CALL, of a creation and of SELFDESTRUCT each moves ether.

A frame that fails drops its logs, so its transfer log goes with them.

Sources, at commit `074c220` of execution-apis:

- [EIP-7708][eip7708], in Last Call: the transfer log and the moves that write it
- the [notes of `eth_simulateV1`][notes]: the logs of a simulation before Glamsterdam

[eip7708]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#specification
[notes]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/docs-api/docs/ethsimulatev1-notes.mdx#eth-transfer-logs
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork Hash32 U256)
open EthLib.Execution.Blocks (Log)
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- `SYSTEM_ADDRESS` of [EIP-4788][eip-4788], `0xff…fe`, in the table of its specification.

System calls come from it, and the transfer logs of EIP-7708 name it as their address.

[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#specification -/
def SYSTEM_ADDRESS : Address :=
  Address.ofNat 0xfffffffffffffffffffffffffffffffffffffffe

/-- The address `0xee…ee` of the transfer logs that a simulation reports before Glamsterdam.

The section ETH transfer logs of the [notes of `eth_simulateV1`][notes] names it.

[notes]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/docs-api/docs/ethsimulatev1-notes.mdx#eth-transfer-logs -/
def SIMULATED_TRANSFER_ADDRESS : Address :=
  Address.ofNat 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee

/-- The first topic of a transfer log: the Keccak-256 hash of `Transfer(address,address,uint256)`.

`topics[0]` of the ETH transfer logs of [EIP-7708][eip-7708] gives it as `0xddf2…b3ef`.

[eip-7708]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#eth-transfer-logs -/
def TRANSFER_TOPIC : Hash32 :=
  keccak256 "Transfer(address,address,uint256)".toUTF8

/-- The log from `emitter` of a move of `amount` wei from `sender` to `recipient`.

It has the form of the `Transfer` event of ERC-20.

Each address fills a word, with zeros in front.

By default it comes from the system address, as in EIP-7708. -/
def transferLog (sender recipient : Address) (amount : U256)
    (emitter : Address := SYSTEM_ADDRESS) : Log where
  -- The emitter: `SYSTEM_ADDRESS` by EIP-7708, unless the caller gives another.
  address := emitter
  -- Its topics are the hash of `Transfer(address,address,uint256)`, the sender and the recipient.
  topics := [TRANSFER_TOPIC, U256.toBeBytes sender.toU256, U256.toBeBytes recipient.toU256]
  -- Its data is the amount in wei, as a big-endian word.
  data := ⟨(U256.toBeBytes amount).toArray⟩

/-- The logs at fork `fork` after a move of `amount` wei from `sender` to `recipient`.

From the fork `activation`, a move of a positive amount to another account gives one transfer log.

That log comes from `emitter`.

A move of 0 wei, or from an account to itself, writes no log.

Otherwise, and at every earlier fork, the logs are as they were.

By default the log is that of EIP-7708, from Glamsterdam. -/
def pushTransferLog (fork : Fork) (logs : Array Log) (sender recipient : Address)
    (amount : U256) (emitter : Address := SYSTEM_ADDRESS) (activation : Fork := .glamsterdam) :
    Array Log :=
  -- EIP-7708: a move of a nonzero value to a different account issues the log.
  if fork ≥ activation ∧ amount ≠ 0 ∧ sender ≠ recipient then
    logs.push (transferLog sender recipient amount emitter)
  else logs

/-- The logs that a simulation reports at fork `fork`, after a move of ether.

From Glamsterdam, the move adds the log of EIP-7708, as the receipts have it.

Before Glamsterdam, a move of a positive amount adds a log of that form from `0xee…ee`.

Before Glamsterdam, CALLCODE adds none.

Those logs stay out of the receipts. -/
def pushSimulatedTransferLog (fork : Fork) (logs : Array Log) (sender recipient : Address)
    (amount : U256) (callCode : Bool) : Array Log :=
  -- From Glamsterdam, the log of EIP-7708.
  if fork ≥ .glamsterdam then pushTransferLog fork logs sender recipient amount
  -- Before, the notes log the moves from an account, through a contract and by SELFDESTRUCT.
  --
  -- They make no exception for a move to the same account, which only EIP-7708 skips.
  --
  -- So such a move adds the log too, as does a SELFDESTRUCT that names its own account.
  --
  -- EthLib's choice, as the notes are silent: a move of 0 wei logs none.
  --
  -- EthLib's choice too: CALLCODE logs none, as its value stays with the current account.
  else if amount ≠ 0 ∧ !callCode then
    logs.push (transferLog sender recipient amount SIMULATED_TRANSFER_ADDRESS)
  else logs

end EthLib.Execution.Evm
