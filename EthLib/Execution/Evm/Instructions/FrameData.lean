module

public import EthLib.Execution.Evm.FrameApproval
public import EthLib.Execution.Evm.Instructions.MemoryData

/-!
# `Evm.Instructions.FrameData`

The instructions of a frame transaction: APPROVE, and the reads of the transaction and its frames.

[EIP-8141][eip-8141] defines them from Hegotá.

Each one halts exceptionally in any other transaction, and in the pure context of a proof frame.

Each one halts too on a value that the transaction lacks, such as the data of a proof frame.

[eip-8141]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#introspection
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Fork U256)
open EthLib.Execution.FrameTransactions
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A value that the transaction has, or the halt of an instruction that reads what it lacks. -/
def available {α : Type} : Option α → Except EvmError α
  | some a => .ok a
  | none => .error .unavailable

/-- TXPARAM: push a value of the frame transaction, chosen by a key. -/
def txparamStep (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  let (param, evm) ← popWord evm
  let evm ← chargeGas evm OPCODE_TXPARAM
  -- EIP-8141, `TXPARAM`: an exceptional halt outside a frame transaction, or on an undefined key.
  let view ← available evm.message.txEnv.frame
  -- The state gas left is the pool of the frame, which the meter holds.
  let value ← available (FrameTxEnv.txParam view (GasMeter.reservoir evm.gas) param)
  let evm ← pushWord evm value
  return advance evm

/-- FRAMEDATALOAD: push the word of the data of a frame at an offset, with zeros past its end. -/
def framedataloadStep (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  let (offset, evm) ← popWord evm
  let (index, evm) ← popWord evm
  let evm ← chargeGas evm OPCODE_FRAMEDATALOAD
  -- EIP-8141, `FRAMEDATALOAD`: an exceptional halt for a frame index out of bounds.
  --
  -- It halts too in a proof frame, and for the index of one.
  let view ← available evm.message.txEnv.frame
  let data ← available (FrameTxEnv.frameData view index)
  -- The read of CALLDATALOAD, from the data of the frame.
  let evm ← pushWord evm (loadWord data offset.toNat 32)
  return advance evm

/-- A copy to memory of the bytes that `source` gives for an index, from an offset.

The bytes read as zeros past their end, as for CALLDATACOPY. -/
def frameCopy (base : Nat) (source : FrameView → U256 → Option ByteArray)
    (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  let (start, evm) ← popWord evm
  let (offset, evm) ← popWord evm
  let (size, evm) ← popWord evm
  let (index, evm) ← popWord evm
  -- EIP-8141: the price of CALLDATACOPY, with its words and the growth of memory.
  let cost := base + OPCODE_COPY_PER_WORD * wordCount size.toNat
  let evm ← chargeGasAndMemory evm cost [(start, size)]
  -- An exceptional halt when the transaction lacks the bytes, once the price is paid.
  let view ← available evm.message.txEnv.frame
  let data ← available (source view index)
  let value := bufferBytes data offset.toNat size.toNat
  return advance { evm with memory := memoryWrite evm.memory start.toNat value }

/-- FRAMEPARAM: push a value of a frame, chosen by its index and a key. -/
def frameparamStep (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  let (index, evm) ← popWord evm
  let (param, evm) ← popWord evm
  let evm ← chargeGas evm OPCODE_FRAMEPARAM
  -- EIP-8141, `FRAMEPARAM`: the gas used by earlier frames is live, so it reads the records.
  let view ← available evm.message.txEnv.frame
  let value ← available (FrameTxEnv.frameParam view evm.substate.frame index param)
  let evm ← pushWord evm value
  return advance evm

/-- Whether HASCLAIM reads a slice of `length` bytes: from 66 to 130, the sizes of a claim. -/
def hasClaimReads (length : U256) : Bool :=
  decide (66 ≤ length.toNat ∧ length.toNat ≤ 130)

/-- The price of HASCLAIM on a slice of `length` bytes, besides the growth of memory. -/
def hasClaimCost (length : U256) : Nat :=
  -- EIP-8141, `HASCLAIM`: `3 + 3 * ceil(length / 32)` for a slice that it reads, else 3.
  if hasClaimReads length then wordPrice OPCODE_HASCLAIM OPCODE_HASCLAIM_PER_WORD length.toNat
  else OPCODE_HASCLAIM

/-- HASCLAIM: push 1 if a proof frame proves the claim in a slice of memory by a verifier. -/
def hasclaimStep (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  let (verifier, evm) ← popWord evm
  let (offset, evm) ← popWord evm
  let (length, evm) ← popWord evm
  let reads := hasClaimReads length
  -- Memory grows to hold a slice that it reads, even when no proof frame proves it.
  let ranges := if reads then [(offset, length)] else []
  let evm ← chargeGasAndMemory evm (hasClaimCost length) ranges
  -- EIP-8141, `HASCLAIM`: an exceptional halt outside a frame transaction.
  let view ← available evm.message.txEnv.frame
  -- Any other length pushes 0 without a read of memory.
  let found := reads && view.env.hasClaim verifier
    (memoryReadBytes evm.memory offset.toNat length.toNat)
  let evm ← pushWord evm (if found then 1 else 0)
  return advance evm

/-- APPROVE: approve execution, payment or both, then stop as RETURN does.

A refused approval reverts the call instead.

In a static call, only a VERIFY frame permits [approval][approve], which then writes the state.

The pure context of a proof frame forbids it.

[approve]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#approve-instruction-0xaa
-/
def approveStep (evm : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  let (start, evm) ← popWord evm
  let (size, evm) ← popWord evm
  let (scope, evm) ← popWord evm
  -- EIP-8141, `APPROVE`: only the growth of memory, as for RETURN.
  let evm ← chargeGasAndMemory evm 0 [(start, size)]
  -- An exceptional halt outside a frame transaction.
  let view ← available evm.message.txEnv.frame
  -- The loop runs only the frames of the transaction, so the frame always exists.
  let frame ← available view.frame?
  -- EIP-8141, `APPROVE`: a static call outside VERIFY halts before the target check.
  if evm.message.isStatic ∧ frame.mode ≠ .verify then throw .writeInStaticContext
  -- A revert keeps the gas left and gives no output.
  let reverted := { evm with running := false, error := some .revert }
  -- Only the resolved target of the frame approves.
  if evm.message.currentTarget ≠ view.env.tx.resolveTarget frame then return reverted
  -- A scope with a bit past the two of the approval scope is never allowed.
  else if 4 ≤ scope.toNat then return reverted
  else
    let pool := GasMeter.reservoir evm.gas
    match attemptApproval fork evm.state view pool evm.substate.frame scope.toNat with
    | .refused => return reverted
    -- The pool of the frame cannot pay, or the nonce would overflow: none of the effects remain.
    | .halted => throw .outOfGas
    | .aborted e => throw (.state e)
    | .approved state pool' st =>
      -- The approval drew its state gas from the pool of the frame.
      let evm ← chargeStateGas { evm with state } (pool - pool')
      -- The range of memory is the output, as for RETURN, and the frame halts.
      return { evm with
        substate := { evm.substate with frame := st }
        output := memoryReadBytes evm.memory start.toNat size.toNat
        running := false }

/-- The instruction of an opcode of a frame transaction, at fork `fork`.

Other opcodes give none, and so does each of these before Hegotá. -/
def frameStep (fork : Fork) (op : Op) :
    Option (Evm fork Meter → Except EvmError (Evm fork Meter)) :=
  -- EIP-8141 adds these instructions at Hegotá.
  if .hegota ≤ fork then
    match op with
    | .approve => some approveStep
    | .txparam => some txparamStep
    | .framedataload => some framedataloadStep
    | .framedatacopy => some (frameCopy OPCODE_FRAMEDATACOPY_BASE FrameTxEnv.frameData)
    | .frameparam => some frameparamStep
    | .hasclaim => some hasclaimStep
    | _ => none
  else none

end EthLib.Execution.Evm
