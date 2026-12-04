module

public import EthLib.Execution.Proofs.Rpc.Trace
public import EthLib.Execution.Rpc.CallTracer

/-!
# Proofs: the call trace

The call tracer changes nothing in the run of a transaction, for every configuration.

The call traces of a block have one entry per transaction, each the trace of that transaction alone.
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
theorem callTraceRun_output {fork : Fork} (config : CallTracerConfig) (base : Nat)
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction) :
    Prod.fst <$> callTraceRun config base env block included tx =
      processTransaction env block included tx :=
  processTransactionWith_modify (fun event => CallTracer.record config event) (fun _ t => t)
    env block included tx some {} (CallTracer.start base)

/-- A call trace of a block that succeeds has one entry per transaction.

Each entry is the call trace of that transaction alone, after the transactions before it. -/
theorem callTraceBlock_eq_ok (config : CallTracerConfig) {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {traces : List CallFrame}
    (h : callTraceBlock config chain block = .ok traces) :
    traces.length = block.transactions.length ∧
      ∀ i (hi : i < traces.length),
        callTraceTransactionAt config chain block i = .ok (some traces[i]) :=
  traceBlockWith_eq_ok h

end EthLib.Execution.Rpc
