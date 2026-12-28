module

public import EthLib.Execution.Proofs.Rpc.Trace
public import EthLib.Execution.Rpc.CallTracer
public import EthLib.Execution.Rpc.Receipt
import EthLib.Execution.Proofs.Blocks.BodyGas
import EthLib.Execution.Proofs.Evm.Call.ContractAddress
import EthLib.Execution.Proofs.Rpc.Receipt

/-!
# Proofs: the call trace

The call tracer changes nothing in the run of a transaction, for every configuration.

A block whose body runs has one call trace per transaction, each the trace of that one alone.

The frame of a creation whose address collides names that address in its error.

The frame of a transaction has its gas limit, and the frames of a block have the gas used of their
receipt objects.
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

/-- Dropping the logs of a frame keeps its gas and its gas used. -/
private theorem dropLogs_gas (frame : CallFrame) :
    frame.dropLogs.gas = frame.gas ∧ frame.dropLogs.gasUsed = frame.gasUsed := by
  rw [CallFrame.dropLogs]
  exact ⟨rfl, rfl⟩

/-- The frame of a transaction has its gas limit, and the gas used of its run. -/
private theorem ofTransaction_gas (tracer : CallTracer) (sender target : Address)
    (tx : Transaction) (output : TransactionOutput) :
    (tracer.ofTransaction sender target tx output).gas = tx.gas.toNat ∧
      (tracer.ofTransaction sender target tx output).gasUsed = output.gasUsed := by
  unfold CallTracer.ofTransaction CallTracer.rootFrame
  dsimp only
  split
  · exact dropLogs_gas _
  · exact ⟨rfl, rfl⟩

/-- The frame of a transaction has its gas limit.

The [call tracer schema][src] says: "on the root frame, gas MUST be the transaction gas limit".

[src]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/call-tracer.yaml#L13 -/
theorem callTraceTransaction_gas {fork : Fork} (config : CallTracerConfig)
    (env : BlockEnvironment fork) {index : Nat} {before : BodyOutput fork}
    {tx : Transaction} {frame : CallFrame}
    -- The call trace of the transaction, after the body `before`, is `frame`.
    (hframe : callTraceTransaction config env index before tx = .ok frame) :
    -- The frame has the gas limit of the transaction.
    frame.gas = tx.gas.toNat := by
  unfold callTraceTransaction at hframe
  obtain ⟨included, -, hframe⟩ := bind_ok_iff.mp hframe
  obtain ⟨⟨output, tracer⟩, -, hframe⟩ := bind_ok_iff.mp hframe
  obtain ⟨target, -, hframe⟩ := bind_ok_iff.mp hframe
  cases hframe
  exact (ofTransaction_gas tracer included.sender target tx output).1

/-- The receipt the body adds for a transaction grows the cumulative gas by the frame's gas used. -/
private theorem callTraceTransaction_receipt {fork : Fork} (config : CallTracerConfig)
    (env : BlockEnvironment fork) {index : Nat} {before after : BodyOutput fork}
    {tx : Transaction} {frame : CallFrame}
    -- The body of the block runs the transaction after `before`, to `after`.
    (h : applyTransaction env index before tx = .ok after)
    -- The call trace of the transaction, after the same body, is `frame`.
    (hframe : callTraceTransaction config env index before tx = .ok frame) :
    -- The body adds one receipt for the transaction.
    ∃ receipt, after.receipts = before.receipts ++ [(tx.type, receipt)] ∧
      -- Its cumulative gas is that of the body before, plus the gas used of the frame.
      receipt.cumulativeGasUsed = before.cumulativeGasUsed + frame.gasUsed := by
  obtain ⟨txRun, rfl⟩ := applyTransaction_steps h
  have hrun := callTraceRun_output config before.logs.length env before.block txRun.included tx
  rw [txRun.outOk] at hrun
  obtain ⟨⟨out', tracer⟩, htr, hfst⟩ := map_ok_iff.mp hrun
  have hinc := txRun.includedOk
  dsimp only at hfst hinc
  simp only [callTraceTransaction, hinc, htr, bind, Except.bind, Except.mapError, pure,
    Except.pure] at hframe
  -- The target of the message either fails or gives the frame.
  cases htarget : messageTarget txRun.included.sender
      ((State.TransactionState.ofBlock before.block).getAccount txRun.included.sender).nonce.toNat
      tx with
  | error e => rw [htarget] at hframe; cases hframe
  | ok target =>
    rw [htarget] at hframe
    cases hframe
    refine ⟨_, rfl, ?_⟩
    rw [(ofTransaction_gas tracer txRun.included.sender target tx out').2, hfst]
    rfl

/-- A transaction that the body of a block runs has a call trace, for every configuration. -/
theorem callTraceTransaction_ok {fork : Fork} (config : CallTracerConfig)
    (env : BlockEnvironment fork) {index : Nat} {before after : BodyOutput fork}
    {tx : Transaction}
    -- The body of the block runs the transaction after `before`, to `after`.
    (h : applyTransaction env index before tx = .ok after) :
    -- The call trace of the transaction, after the same body, succeeds.
    ∃ frame, callTraceTransaction config env index before tx = .ok frame := by
  obtain ⟨txRun, -⟩ := applyTransaction_steps h
  have hrun := callTraceRun_output config before.logs.length env before.block txRun.included tx
  rw [txRun.outOk] at hrun
  obtain ⟨⟨out', tracer⟩, htr, -⟩ := map_ok_iff.mp hrun
  have hinc := txRun.includedOk
  dsimp only at hinc
  -- The target of the message exists: a call names it, and the nonce of a creation fits.
  have htarget : ∃ target, messageTarget txRun.included.sender
      ((State.TransactionState.ofBlock before.block).getAccount txRun.included.sender).nonce.toNat
      tx = .ok target := by
    unfold messageTarget
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨address, ha⟩ := createAddress_ok txRun.included.sender
        (Nat.lt_trans (UInt64.toNat_lt _) (by decide))
      exact ⟨address, by rw [ha]; rfl⟩
  obtain ⟨target, htarget⟩ := htarget
  refine ⟨tracer.ofTransaction txRun.included.sender target tx out', ?_⟩
  simp only [callTraceTransaction, hinc, htr, htarget, bind, Except.bind, Except.mapError,
    pure, Except.pure]

/-- Whenever the body of a block runs on a chain, the call trace of the block succeeds. -/
theorem callTraceBlock_ok (config : CallTracerConfig) {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {env : BlockEnvironment fork} {body : BodyState}
    {output : BodyOutput fork}
    -- The start of the body on `chain` gives the environment `env` and the body state `body`.
    (start : bodyStart chain block = .ok (env, body))
    -- The transactions of the block run from `body` to `output`.
    (h : applyTransactions env body block.transactions = .ok output) :
    -- The call trace of the block succeeds.
    ∃ traces, callTraceBlock config chain block = .ok traces :=
  traceBlockWith_ok (callTraceTransaction_ok config env) start h

/-- The frames of the call trace of a block have the gas used of its receipt objects, in order.

The [call tracer schema][src] says: "gasUsed MUST equal the receipt gasUsed (including intrinsic
gas and refunds)".

[src]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/call-tracer.yaml#L13-L15 -/
theorem callTraceBlock_gasUsed (config : CallTracerConfig) (chainConfig : ChainConfig)
    {chain : BlockChain} {checkSeal : Bool} {record : BlockRecord} {traces : List CallFrame}
    {infos : List ReceiptInfo}
    -- The record follows `chain`: among others, its receipts come from the run of its body.
    (hfollows : ChainView.Follows chain checkSeal record)
    -- The call trace of the block of the record on `chain` gives the frames `traces`.
    (htraces : callTraceBlock config chain record.block = .ok traces)
    -- The receipt objects of the record are `infos`.
    (hinfos : record.receiptInfos chainConfig = .ok infos) :
    -- The receipt objects and the frames have the same gas used, in order.
    infos.map (·.gasUsed) = traces.map (·.gasUsed) := by
  obtain ⟨-, result, hrun, hreceipts, -⟩ := hfollows
  obtain ⟨hashes, hHashes, hBody, -⟩ := runBody_eq_ok.mp hrun
  obtain ⟨_, body, txs, hdao, hsys, htxs, hrec⟩ := applyBody_receipts hBody
  have hstart : bodyStart chain record.block =
      .ok (blockEnvironment chain.config hashes record.block.header, body) := by
    simp only [bodyStart, hHashes, hdao, hsys, bind, Except.bind, Except.mapError, pure,
      Except.pure]
  obtain ⟨hlen, hat⟩ := traceBlockWith_eq_ok htraces
  have hrlen : txs.receipts.length = record.block.transactions.length :=
    applyTransactions_receipts_length htxs
  -- The gas used of each receipt object is the growth of the cumulative gas of the receipts.
  rw [BlockRecord.map_gasUsed_receiptInfos hinfos, BlockRecord.gasUsedList, ← hreceipts, hrec]
  apply List.ext_getElem (by simp [hrlen, hlen])
  intro i hi hi'
  have hti : i < traces.length := by simpa using hi'
  have hlt : i < record.block.transactions.length := hlen ▸ hti
  -- Each transaction extends the receipts of the body before it.
  obtain ⟨-, steps⟩ := applyTransactions_steps
    (fun a b : BodyOutput record.fork => a.receipts <+: b.receipts) (fun _ => List.prefix_refl _)
    (fun hab hbc => hab.trans hbc)
    (fun hstep => by
      obtain ⟨txRun, rfl⟩ := applyTransaction_steps hstep
      exact ⟨_, rfl⟩) htxs
  obtain ⟨before, next, hb, hn, hpre⟩ := steps i hlt
  -- The frame at `i` is the call trace of that transaction after those before it.
  have htrace : callTraceTransaction config
      (blockEnvironment chain.config hashes record.block.header) i before
      record.block.transactions[i] = .ok traces[i] := by
    have hi' := hat i hti
    simp only [traceTransactionAtWith, List.getElem?_eq_getElem hlt, hstart, hb, bind,
      Except.bind, Functor.map, Except.map] at hi'
    split at hi' <;> simp_all
  obtain ⟨receipt, hnr, hgas⟩ := callTraceTransaction_receipt config _ hn htrace
  have hblen : before.receipts.length = i := by
    rw [applyTransactions_receipts_length hb, List.length_take]
    omega
  obtain ⟨rest, hrest⟩ := hpre
  rw [hnr] at hrest
  -- The receipt at `i` is that receipt, after a cumulative gas equal to that of the body before.
  rw [← applyTransactions_last_cumulativeGasUsed hb] at hgas
  simp only [List.getElem_zipWith, List.getElem_map, ← hrest]
  rw [List.getLast?_eq_getElem?, List.length_map, hblen] at hgas
  cases i <;> simp [List.getElem_cons, hblen, hgas]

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
    -- Some scheme, some operands and some rest of the stack satisfy the parts below.
    ∃ (scheme : CreateScheme) (value start size : U256) (rest : List U256),
      -- The stack holds the value, the code start and size, the salt of CREATE2, then the rest.
      evm.stack.val = value :: start :: size :: (scheme.words ++ rest) ∧
      -- The sender, its nonce, the scheme and the init code in grown memory give `address`.
      scheme.address evm.message.currentTarget
          (evm.state.getAccount evm.message.currentTarget).nonce.toNat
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
  obtain ⟨-, -, _, result, -, -, created, -⟩ := stepWithCharges_collision h
  obtain ⟨value, start, size, scheme, rest, -, stack, named, deployable⟩ :=
    createStepWithCharges_collision created
  refine ⟨scheme, value, start, size, rest, stack, named, deployable, ?_⟩
  simp only [skippedCreateFrame, stack, h]
  rfl

end EthLib.Execution.Rpc
