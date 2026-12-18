module

public import EthLib.Execution.Evm.Op
public import EthLib.Execution.Evm.Step

/-!
# `Evm.Instructions.TransientStorage`

TLOAD and TSTORE: read and write a word of the transient storage of the account whose code runs.

A failed call rolls back transient storage, and a new frame of a frame transaction clears it.

Each instruction costs 100, the price of a warm access, with no cold access and no refund.

TSTORE and VOUCH fail in a static frame.

[EIP-1153][eip1153] adds TLOAD and TSTORE at Dencun.

[EIP-8565][eip8565] adds VOUCH at Hegotá.

It writes a separate store that ECRECOVER alone reads.

[eip8565]: https://github.com/ethereum/EIPs/blob/b178fd67360d5bb959d84e14b53813dd93d3db71/EIPS/eip-8565.md#vouch

[eip1153]: https://eips.ethereum.org/EIPS/eip-1153#specification
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- TLOAD: replace a key with the word at that key of the transient storage. -/
def tloadStep (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  -- EIP-1153: TLOAD pops one 32-byte word from the top of the stack.
  --
  -- It treats that word as the address, and pushes the value at that address.
  let (word, evm) ← popWord evm
  -- Its gas cost is that of a warm SLOAD, 100.
  let evm ← chargeGas evm OPCODE_TLOAD
  let value := evm.state.getTransientStorage evm.message.currentTarget (U256.toBeBytes word)
  let evm ← pushWord evm value
  return advance evm

/-- TSTORE: write a word at a key of the transient storage. -/
def tstoreStep (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  -- EIP-1153: the word on the top is the address, and the next is the value.
  let (word, evm) ← popWord evm
  let (value, evm) ← popWord evm
  -- Its gas cost is that of a warm SSTORE of a dirty slot, 100.
  let evm ← chargeGas evm OPCODE_TSTORE
  -- TSTORE within a static call fails, once paid.
  if evm.message.isStatic then
    throw .writeInStaticContext
  else
    let state :=
      evm.state.setTransientStorage evm.message.currentTarget (U256.toBeBytes word) value
    return advance { evm with state }

/-- VOUCH sets or clears the executing account's vouch for a signature. -/
def vouchStep (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  -- EIP-8565, step 1. Pop the key first, then the value.
  let (word, evm) ← popWord evm
  let (value, evm) ← popWord evm
  -- Step 2. Pay VOUCH_GAS even when clearing a vouch.
  let evm ← chargeGas evm OPCODE_VOUCH
  -- Step 3. A static call cannot vouch.
  if evm.message.isStatic then
    throw .writeInStaticContext
  else
    -- Step 4. Use the same storage owner as TSTORE, including in delegated and init code.
    let state :=
      evm.state.setVouchStorage evm.message.currentTarget (U256.toBeBytes word) value
    return advance { evm with state }

/-- The instruction for transient or vouch storage, when the fork admits it. -/
def transientStorageStep (fork : Fork) :
    Op → Option (Evm fork Meter → Except EvmError (Evm fork Meter))
  -- `0x5c` TLOAD and `0x5d` TSTORE, from Dencun by EIP-1153.
  | .tload => if .dencun ≤ fork then some tloadStep else none
  | .tstore => if .dencun ≤ fork then some tstoreStep else none
  | .vouch => if .hegota ≤ fork then some vouchStep else none
  | _ => none

end EthLib.Execution.Evm
