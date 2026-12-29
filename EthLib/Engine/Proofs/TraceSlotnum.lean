module

public import EthLib.Engine.Proofs.WithdrawalRun
public import EthLib.Execution.Proofs.Rpc.TraceSlotnum

/-!
# Proofs: SLOTNUM in the trace of a verified Gloas envelope

The check of an envelope compares the slot of its payload with the slot of the beacon state.

[EIP-7843] passes that slot through the engine API and the block header to the opcode.

[EIP-7843]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7843.md#specification
-/

public section

namespace EthLib.Engine

open Base Consensus Execution.Blocks Execution.Rpc
open Execution.Transactions (Transaction)

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {options : TraceConfig}

/-- In the trace of a verified payload, SLOTNUM pushes the beacon slot at every depth. -/
theorem VerifiedParent.traceBlock_slotnum
    -- The signed envelope passed verification with the concrete engine on this chain.
    (parent : VerifiedParent preset config checks)
    -- The logger records every step and its stack.
    (unlimited : options.limit = 0) (stacks : options.disableStack = false)
    -- The root, the request lists and the resulting block.
    {root : Since .dencun .glamsterdam Root}
    {lists : Since .pectra .glamsterdam (List ByteArray)} {block : Block .glamsterdam Transaction}
    -- The conversion uses the verified payload.
    (built : payloadBlock parent.chain.config parent.signed.message.payload root lists =
      some ⟨.glamsterdam, block⟩)
    -- Take any chain and the transaction traces.
    {chain : BlockChain} {traces : List TransactionTrace}
    -- The trace of that block succeeds on that chain.
    (traced : traceBlock options chain block = .ok traces)
    -- Take any transaction in that trace.
    (i : Nat) (hi : i < traces.length) :
    -- A completed SLOTNUM costs 2 and the next stack has the slot appended.
    SlotnumPushesSlot (BitVec.ofNat 256 parent.post.slot.toNat) traces[i].structLogs := by
  obtain ⟨-, -, -, -, -, -, -, -, slot, -⟩ :=
    verifyExecutionPayloadEnvelope_ok_iff.mp parent.verified
  have header := (header_of_payloadBlock_of_gloas (by decide) built).1
  rw [← slot, ← header]
  exact Execution.Rpc.traceBlock_slotnum unlimited stacks traced i hi

end EthLib.Engine
