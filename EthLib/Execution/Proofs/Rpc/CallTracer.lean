module

public import EthLib.Execution.Proofs.Rpc.Trace
public import EthLib.Execution.Rpc.CallTracer

/-!
# Proofs: the call trace

The call tracer changes nothing in the run of a transaction, for every configuration.

The call traces of a block have one entry per transaction, each the trace of that transaction alone.

The frame of a creation whose address collides names that address in its error.
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)
open EthLib.Execution.Transactions

/-- A run with the call tracer gives what the run with no observer gives.

It holds for every configuration, and for every index of the first log. -/
theorem callTraceRun_output {fork : Fork} (config : CallTracerConfig) (firstLogIndex : Nat)
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction) :
    Prod.fst <$> callTraceRun config firstLogIndex env block included tx =
      processTransaction env block included tx :=
  processTransactionWith_modify (fun event => CallTracer.record config event) (fun _ t => t)
    env block included tx some {} (CallTracer.start firstLogIndex)

/-- A call trace of a block that succeeds has one entry per transaction.

Each entry is the call trace of that transaction alone, after the transactions before it. -/
theorem callTraceBlock_eq_ok (config : CallTracerConfig) {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {traces : List CallFrame}
    (h : callTraceBlock config chain block = .ok traces) :
    traces.length = block.transactions.length ∧
      ∀ i (hi : i < traces.length),
        callTraceTransactionAt config chain block i = .ok (some traces[i]) :=
  traceBlockWith_eq_ok h

/-- The frame of a creation whose address collides names that address in its error. -/
theorem skippedCreateFrame_of_collision {fork : Fork} {Meter : Type} [GasMeter Meter]
    {frameKind : FrameKind} {evm after : Evm fork Meter} {address : Address} {burned : Nat}
    -- The step reports a collision at `address` that burns the gas `burned` of the message.
    (h : (stepWithCharges fork evm).2 = some (.collision address burned)) :
    -- Some flag `create2`, some operands and some rest of the stack satisfy the parts below.
    ∃ (create2 : Bool) (value start size salt : U256) (rest : List U256),
      -- The stack holds the value, the code start and size, the salt if `create2`, then the rest.
      evm.stack.val = value :: start :: size :: ((if create2 then [salt] else []) ++ rest) ∧
      -- The current account, its nonce, any salt and the init code in grown memory give `address`.
      creationAddress evm.message.currentTarget
          (evm.state.getAccount evm.message.currentTarget).nonce
          (if create2 then some salt else none)
          (memoryReadBytes
            (memoryExtend evm.memory (extendMemory evm.memory.size [(start, size)]).expandBy)
            start.toNat size.toNat) = .ok address ∧
      -- The account at `address` has a nonzero nonce or code, so EIP-684 forbids a deployment.
      evm.state.accountDeployable address = false ∧
      -- The tracer records a frame for the creation, with the fields below.
      skippedCreateFrame frameKind evm after = some
        -- The frame has the given kind, comes from the current account and has no recipient.
        { kind := frameKind, sender := evm.message.currentTarget, to := none
          -- The frame carries the value, and its gas is the burned gas, all of it used.
          value := some value, gas := burned, gasUsed := burned
          -- The frame's input is the init code in memory after the step, and its output is empty.
          input := memoryReadBytes after.memory start.toNat size.toNat, output := .empty
          -- The error of the frame is a collision at `address`, and it has no logs and no calls.
          error := some (.halt (.addressCollision address)), logs := [], calls := [] } := by
  obtain ⟨-, -, create2, result, -, -, created, -⟩ := stepWithCharges_collision h
  obtain ⟨value, start, size, salt, rest, stack, named, deployable⟩ :=
    createStepWithCharges_collision created
  refine ⟨create2, value, start, size, salt, rest, stack, named, deployable, ?_⟩
  simp only [skippedCreateFrame, stack, h]
  rfl

end EthLib.Execution.Rpc
