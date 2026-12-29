module

public import EthLib.Engine.Proofs.WithdrawalRun
public import EthLib.Execution.Proofs.Rpc.TraceSlotnum

/-!
# Proofs: SLOTNUM in the trace of a verified Gloas envelope

Verification checks the slot of the payload against the beacon state.

[EIP-7843] carries it through the block header to the opcode.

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
    -- The trace of that block on the same chain succeeds.
    {traces : List TransactionTrace} (traced : traceBlock options parent.chain block = .ok traces)
    -- Take any transaction in that trace.
    (i : Nat) (hi : i < traces.length) :
    -- A completed SLOTNUM costs 2 and the next stack has the slot appended.
    SlotnumTrace (BitVec.ofNat 256 parent.post.slot.toNat) traces[i].structLogs := by
  obtain ⟨-, -, -, -, -, -, -, -, slot, -⟩ :=
    verifyExecutionPayloadEnvelope_ok_iff.mp parent.verified
  have header := (header_of_payloadBlock_of_gloas (by decide) built).1
  rw [← slot, ← header]
  exact Execution.Rpc.traceBlock_slotnum unlimited stacks traced i hi

/-- Verification supplies an executed block and its trace with the beacon slot at each SLOTNUM. -/
theorem VerifiedParent.exists_traceBlock_slotnum
    -- The envelope passed verification with the concrete engine.
    (parent : VerifiedParent preset config checks)
    -- The logger records every step and its stack.
    (unlimited : options.limit = 0) (stacks : options.disableStack = false) :
    -- The block is the one the engine executed for the request of the envelope.
    ∃ block traces, parent.Executed block ∧
      -- Its trace succeeds on the same chain.
      traceBlock options parent.chain block = .ok traces ∧
      -- The result holds for every transaction, including its nested frames.
      ∀ i (hi : i < traces.length),
        SlotnumTrace (BitVec.ofNat 256 parent.post.slot.toNat) traces[i].structLogs := by
  obtain ⟨block, executed⟩ := parent.executed
  obtain ⟨_, _, _, built⟩ := executed.1
  obtain ⟨_, -, _, passed, -⟩ := executed.2.2
  obtain ⟨traces, _, traced, -⟩ := stateTransition_traceBlock options passed
  exact ⟨block, traces, executed, traced, parent.traceBlock_slotnum unlimited stacks built traced⟩

end EthLib.Engine
