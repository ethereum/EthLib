module

public import EthLib.Execution.Proofs.Rpc.Trace
public import EthLib.Execution.Proofs.Rpc.CallLogOrder
public import EthLib.Execution.Rpc.Receipt
import EthLib.Execution.Proofs.Blocks.BodyGas
import EthLib.Execution.Proofs.Evm.Call.ContractAddress
import EthLib.Execution.Proofs.Evm.Call.Halts
import EthLib.Execution.Proofs.Evm.Call.LoggedMoves
import EthLib.Execution.Proofs.Evm.Call.LogsGrow
import EthLib.Execution.Proofs.Rpc.Receipt

/-!
# Proofs: the call trace

The call tracer changes nothing in the run of a transaction, for every configuration.

A block whose body runs has one call trace per transaction, each the trace of that one alone.

The frame of a creation whose address collides names that address in its error.

The frame of a transaction has its gas limit.

The frames of a block have the gas used of their receipt objects.

A frame that failed reports no log.

Each log reported has its own index, where the block and the receipt objects hold its contents.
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

The [call tracer schema][src] says:

"gasUsed MUST equal the receipt gasUsed (including intrinsic gas and refunds)".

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

/-- A frame and every frame below it, the frame first. -/
def CallFrame.frames (frame : CallFrame) : List CallFrame :=
  frame :: frame.calls.attach.flatMap fun ⟨child, _⟩ => child.frames
termination_by sizeOf frame
decreasing_by
  have := List.sizeOf_lt_of_mem ‹child ∈ frame.calls›
  cases frame
  simp_all only [CallFrame.mk.sizeOf_spec]
  omega

/-- The logs of a frame and of every frame below it. -/
def CallFrame.allLogs (frame : CallFrame) : List CallLog :=
  frame.frames.flatMap (·.logs)

/-- The frames of a frame are the frame, then the frames of each frame that it made. -/
private theorem CallFrame.frames_eq (frame : CallFrame) :
    frame.frames = frame :: frame.calls.flatMap CallFrame.frames := by
  rw [CallFrame.frames]
  simp

/-- The logs of a frame and below are its own logs, then those of each frame that it made. -/
private theorem CallFrame.allLogs_eq (frame : CallFrame) :
    frame.allLogs = frame.logs ++ frame.calls.flatMap CallFrame.allLogs := by
  rw [CallFrame.allLogs, CallFrame.frames_eq]
  simp only [List.flatMap_cons, List.flatMap_assoc]
  rfl

/-- A frame below a frame is the frame itself, or below one of the frames that it made. -/
private theorem CallFrame.mem_frames {frame sub : CallFrame} :
    sub ∈ frame.frames ↔ sub = frame ∨ ∃ child ∈ frame.calls, sub ∈ child.frames := by
  rw [CallFrame.frames_eq]
  simp

/-- Each frame below a frame with no logs has no log, nor has any frame below it. -/
private theorem CallFrame.allLogs_of_mem_dropLogs (frame : CallFrame) :
    ∀ sub ∈ frame.dropLogs.frames, sub.allLogs = [] := by
  intro sub hsub
  rcases CallFrame.mem_frames.mp hsub with rfl | ⟨child, hchild, hsub⟩
  · rw [CallFrame.allLogs_eq, CallFrame.dropLogs]
    simp only [List.nil_append, List.flatMap_eq_nil_iff, List.mem_map, List.mem_attach,
      true_and, Subtype.exists]
    rintro _ ⟨c, hc, rfl⟩
    exact CallFrame.allLogs_of_mem_dropLogs c _ (CallFrame.mem_frames.mpr (.inl rfl))
  · rw [CallFrame.dropLogs] at hchild
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hchild
    obtain ⟨c, hc, rfl⟩ := hchild
    exact CallFrame.allLogs_of_mem_dropLogs c sub hsub
termination_by sizeOf frame
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem ‹_ ∈ frame.calls›
    cases frame
    simp_all only [CallFrame.mk.sizeOf_spec]
    omega

/-- Every frame below that failed has no log, nor has any frame below it. -/
private def CallFrame.FailedQuiet (frame : CallFrame) : Prop :=
  ∀ sub ∈ frame.frames, sub.error.isSome → sub.allLogs = []

/-- A frame is quiet when failed, if it is quiet itself and each frame that it made is. -/
private theorem CallFrame.failedQuiet_iff {frame : CallFrame} :
    frame.FailedQuiet ↔
      (frame.error.isSome → frame.allLogs = []) ∧ ∀ child ∈ frame.calls, child.FailedQuiet := by
  constructor
  · intro h
    exact ⟨h _ (CallFrame.mem_frames.mpr (.inl rfl)), fun child hc sub hsub =>
      h sub (CallFrame.mem_frames.mpr (.inr ⟨child, hc, hsub⟩))⟩
  · rintro ⟨h, hc⟩ sub hsub
    rcases CallFrame.mem_frames.mp hsub with rfl | ⟨child, hchild, hsub⟩
    · exact h
    · exact hc child hchild sub hsub

/-- A frame with its logs dropped is quiet when failed. -/
private theorem CallFrame.failedQuiet_dropLogs (frame : CallFrame) : frame.dropLogs.FailedQuiet :=
  fun sub hsub _ => CallFrame.allLogs_of_mem_dropLogs frame sub hsub

/-- A frame with no error is quiet when failed if each frame that it made is. -/
private theorem CallFrame.failedQuiet_of_calls {frame : CallFrame} (h : frame.error = none)
    (calls : ∀ child ∈ frame.calls, child.FailedQuiet) : frame.FailedQuiet :=
  CallFrame.failedQuiet_iff.mpr ⟨by simp [h], calls⟩

/-- Every frame that an open frame of the tracer made is quiet when failed. -/
private def CallTracer.FailedQuiet (t : CallTracer) : Prop :=
  ∀ o ∈ t.stack, ∀ child ∈ o.frame.calls, child.FailedQuiet

/-- The frame of a call that starts no message has no logs and no frames. -/
private theorem skippedCallFrame_eq_some {fork : Fork} {Meter : Type} [GasMeter Meter]
    {kind : CallKind} {frameKind : FrameKind} {evm after : Evm fork Meter} {frame : CallFrame}
    (h : skippedCallFrame kind frameKind evm after = some frame) :
    frame.logs = [] ∧ frame.calls = [] := by
  unfold skippedCallFrame at h
  cases hc : (popCallOperands kind evm).toOption with
  | none => simp [hc] at h
  | some p =>
    simp only [hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩

/-- The frame of a creation that starts no message has no logs and no frames. -/
private theorem skippedCreateFrame_eq_some {fork : Fork} {Meter : Type} [GasMeter Meter]
    {frameKind : FrameKind} {evm after : Evm fork Meter} {frame : CallFrame}
    (h : skippedCreateFrame frameKind evm after = some frame) :
    frame.logs = [] ∧ frame.calls = [] := by
  unfold skippedCreateFrame at h
  repeat' split at h
  all_goals simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
    Option.some.injEq, reduceCtorEq] at h
  all_goals (repeat' split at h)
  all_goals try simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals (subst h; exact ⟨rfl, rfl⟩)

/-- The frame of SELFDESTRUCT has no logs and no frames. -/
private theorem selfdestructFrame_eq_some {fork : Fork} {Meter : Type} [GasMeter Meter]
    {evm : Evm fork Meter} {frame : CallFrame} (h : selfdestructFrame evm = some frame) :
    frame.logs = [] ∧ frame.calls = [] := by
  unfold selfdestructFrame at h
  split at h
  · simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  · cases h

/-- A frame that a step makes without a message has no logs and no frames. -/
private theorem stepFrame_eq_some {fork : Fork} {Meter : Type} [GasMeter Meter]
    {evm after : Evm fork Meter} {frame : CallFrame} (h : stepFrame evm after = some frame) :
    frame.logs = [] ∧ frame.calls = [] := by
  unfold stepFrame at h
  split at h
  any_goals exact skippedCallFrame_eq_some h
  any_goals exact skippedCreateFrame_eq_some h
  · exact selfdestructFrame_eq_some h
  · cases h

/-- A frame that a step makes without a message is quiet when failed. -/
private theorem failedQuiet_stepFrame {fork : Fork} {Meter : Type} [GasMeter Meter]
    {evm after : Evm fork Meter} {frame : CallFrame} (h : stepFrame evm after = some frame) :
    frame.FailedQuiet := by
  obtain ⟨logs, calls⟩ := stepFrame_eq_some h
  refine CallFrame.failedQuiet_iff.mpr ⟨fun _ => ?_, by simp [calls]⟩
  rw [CallFrame.allLogs_eq, logs, calls]
  rfl

/-- A frame that closes is quiet when failed if each frame that it made is. -/
private theorem failedQuiet_close {fork : Fork} {Meter : Type} [GasMeter Meter] (o : OpenFrame)
    (child : Evm fork Meter) (calls : ∀ c ∈ o.frame.calls, c.FailedQuiet) :
    (o.close child).FailedQuiet := by
  unfold OpenFrame.close
  dsimp only
  split
  · exact CallFrame.failedQuiet_dropLogs _
  · rename_i h
    refine CallFrame.failedQuiet_of_calls ?_ fun c hc => calls c (List.mem_reverse.mp hc)
    simpa using h

/-- The tracer keeps every frame made by an open frame quiet when failed, at every event. -/
private theorem failedQuiet_record (config : CallTracerConfig) {fork : Fork} {Meter : Type}
    [GasMeter Meter] (event : RunEvent fork Meter) {t : CallTracer} (h : t.FailedQuiet) :
    (CallTracer.record config event t).FailedQuiet := by
  -- A change of the innermost frame that keeps its frames quiet keeps the tracer quiet.
  have update : ∀ g : OpenFrame → OpenFrame,
      (∀ o, (∀ c ∈ o.frame.calls, c.FailedQuiet) → ∀ c ∈ (g o).frame.calls, c.FailedQuiet) →
      (t.update g).FailedQuiet := by
    intro g hg
    unfold CallTracer.update
    split
    · rename_i top rest heq
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hg top (h top (by simp [heq]))
      · exact h o (by simp [heq, ho])
    · exact h
  unfold CallTracer.record
  split
  · split
    · split
      · exact h
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · simp [openedFrame]
        · exact h o ho
    · exact h
  · split
    · exact h
    · split
      · split
        · exact h
        · split
          · exact update _ fun o ho c hc => ho c hc
          · exact h
      · split
        · exact h
        · split
          · rename_i hframe
            refine update _ fun o ho c hc => ?_
            rcases List.mem_cons.mp hc with rfl | hc
            · exact failedQuiet_stepFrame hframe
            · exact ho c hc
          · exact h
  · exact h
  · split
    · exact h
    · split
      · rename_i top caller rest heq
        intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact failedQuiet_close top _ (h top (by simp [heq]))
          · exact h caller (by simp [heq]) c hc
        · exact h o (by simp [heq, ho])
      · exact h

/-- The tracer at the start keeps every frame made by an open frame quiet when failed. -/
private theorem failedQuiet_start (firstLogIndex : Nat) :
    (CallTracer.start firstLogIndex).FailedQuiet := by
  intro o ho c hc
  simp only [CallTracer.start, List.mem_singleton] at ho
  subst ho
  cases hc

/-- The frame of a transaction is quiet when failed, from a tracer whose open frames are. -/
private theorem failedQuiet_rootFrame {t : CallTracer} (h : t.FailedQuiet) (kind : FrameKind)
    (sender : Address) (to : Option Address) (value : U256) (gas gasUsed : Nat)
    (input output : ByteArray) (error : Option EvmError) :
    (t.rootFrame kind sender to value gas gasUsed input output error).FailedQuiet := by
  -- The logs and the frames come from the last open frame, if any.
  have calls : ∀ c ∈ (match t.stack.getLast? with
      | some o => (o.frame.logs.reverse, o.frame.calls.reverse)
      | none => ([], [])).2, c.FailedQuiet := by
    cases hl : t.stack.getLast? with
    | none => simp
    | some o =>
      intro c hc
      exact h o (List.mem_of_getLast? hl) c (List.mem_reverse.mp hc)
  unfold CallTracer.rootFrame
  dsimp only
  split
  · exact CallFrame.failedQuiet_dropLogs _
  · rename_i herror
    exact CallFrame.failedQuiet_of_calls (by simpa using herror) calls

/-- A frame of a call trace that failed reports no log, nor does any frame below it.

The [call tracer schema][src] says that logs "MUST be omitted from failed frames".

A frame fails when "reverted, or halted with any other error".

The same holds for "their descendants, whose logs never take effect."

[src]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/call-tracer.yaml#L133-L138 -/
theorem callTraceTransaction_failed_logs {fork : Fork} (config : CallTracerConfig)
    (env : BlockEnvironment fork) {index : Nat} {before : BodyOutput fork} {tx : Transaction}
    {frame : CallFrame}
    -- The call trace of the transaction, after the body so far, is `frame`.
    (h : callTraceTransaction config env index before tx = .ok frame)
    -- Take a frame of the trace, the frame of the transaction or one below it.
    {sub : CallFrame} (hsub : sub ∈ frame.frames)
    -- That frame failed.
    (failed : sub.error.isSome) :
    -- Neither it nor any frame below it reports a log.
    sub.allLogs = [] := by
  simp only [callTraceTransaction, bind, Except.bind] at h
  split at h
  · cases h
  rename_i included _
  split at h
  · cases h
  rename_i r hrun
  split at h
  · cases h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  -- Every event of the run keeps the frames made by the open frames quiet when failed.
  have quiet : r.2.FailedQuiet :=
    processTransactionWith_inv_of_depth_le CallTracer.FailedQuiet
      (fun event t => CallTracer.record config event t)
      (fun _ _ _ _ hq => failedQuiet_record config _ hq)
      (fun _ _ hq => failedQuiet_record config _ hq) env _ _ tx some {} (fun _ t => t)
      (fun _ _ hq => hq) (failedQuiet_start _) (Base.mapError_ok_iff.mp hrun)
  exact failedQuiet_rootFrame quiet _ _ _ _ _ _ _ _ _ sub hsub failed

/-- A log of the trace sits in the logs `logs`, at its index less `first`. -/
private def LogFits (first : Nat) (logs : Array Blocks.Log) (log : CallLog) : Prop :=
  first ≤ log.index ∧ ∃ l, logs[log.index - first]? = some l ∧
    l.address = log.address ∧ l.topics = log.topics ∧ l.data = log.data

/-- A log that sits in some logs sits in every extension of them. -/
private theorem LogFits.mono {first : Nat} {logs logs' : Array Blocks.Log} {log : CallLog}
    (h : LogFits first logs log) (grow : logs.toList <+: logs'.toList) :
    LogFits first logs' log := by
  obtain ⟨le, l, hl, rest⟩ := h
  refine ⟨le, l, ?_, rest⟩
  rw [← Array.getElem?_toList] at hl ⊢
  obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hl
  rw [List.prefix_iff_getElem?.mp grow _ hi, heq]

/-- A log that sits in the logs of a child, counted from its start, sits in its caller's. -/
private theorem LogFits.append {first : Nat} {logs logs' : Array Blocks.Log} {log : CallLog}
    (h : LogFits (first + logs.size) logs' log) : LogFits first (logs ++ logs') log := by
  obtain ⟨le, l, hl, rest⟩ := h
  refine ⟨by omega, l, ?_, rest⟩
  have : log.index - first = logs.size + (log.index - (first + logs.size)) := by omega
  rw [this, Array.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact hl

/-- A log that sits in the logs `logs` from `first` has an index below their end. -/
private theorem LogFits.lt {first : Nat} {logs : Array Blocks.Log} {log : CallLog}
    (h : LogFits first logs log) : log.index < first + logs.size := by
  obtain ⟨le, l, hl, -⟩ := h
  have := (Array.getElem?_eq_some_iff.mp hl).1
  omega

/-- The logs that an open frame and its frames hold. -/
private def OpenFrame.held (o : OpenFrame) : List CallLog :=
  o.frame.logs ++ o.frame.calls.flatMap CallFrame.allLogs

/-- Every log that an open frame and its frames hold sits in the logs `logs`, at its own index. -/
private def OpenFrame.Fits (o : OpenFrame) (logs : Array Blocks.Log) : Prop :=
  (∀ log, (log ∈ o.frame.logs ∨ ∃ c ∈ o.frame.calls, log ∈ c.allLogs) →
    LogFits o.firstLogIndex logs log) ∧ (o.held.map (·.index)).Nodup

/-- An open frame whose logs sit in some logs has them in every extension of them. -/
private theorem OpenFrame.Fits.mono {o : OpenFrame} {logs logs' : Array Blocks.Log}
    (h : o.Fits logs) (grow : logs.toList <+: logs'.toList) : o.Fits logs' :=
  ⟨fun log mem => (h.1 log mem).mono grow, h.2⟩

/-- A log that an open frame or its frames hold is in the frame or in one of its frames. -/
private theorem OpenFrame.mem_held {o : OpenFrame} {log : CallLog} :
    log ∈ o.held ↔ log ∈ o.frame.logs ∨ ∃ c ∈ o.frame.calls, log ∈ c.allLogs := by
  simp [OpenFrame.held]

/-- The logs of a frame made from an open frame, each list reversed, have distinct indices. -/
private theorem OpenFrame.nodup_reverse {o : OpenFrame} (h : (o.held.map (·.index)).Nodup) :
    ((o.frame.logs.reverse ++ o.frame.calls.reverse.flatMap CallFrame.allLogs).map
      (·.index)).Nodup := by
  refine (List.Perm.nodup_iff (List.Perm.map _ ?_)).mp h
  exact (List.reverse_perm _).symm.append ((List.reverse_perm _).symm.flatMap_right _)

/-- A log of a closed frame is one of the open frame or its frames, after a child that succeeds. -/
private theorem mem_allLogs_close {fork : Fork} {Meter : Type} [GasMeter Meter] {o : OpenFrame}
    {child : Evm fork Meter} {log : CallLog} (h : log ∈ (o.close child).allLogs) :
    child.error = none ∧ (log ∈ o.frame.logs ∨ ∃ c ∈ o.frame.calls, log ∈ c.allLogs) := by
  unfold OpenFrame.close at h
  dsimp only at h
  split at h
  · rw [CallFrame.allLogs_of_mem_dropLogs _ _ (CallFrame.mem_frames.mpr (.inl rfl))] at h
    cases h
  · rename_i herror
    refine ⟨by simpa using herror, ?_⟩
    rw [CallFrame.allLogs_eq] at h
    simp only [List.mem_append, List.mem_reverse, List.mem_flatMap] at h
    exact h

/-- The indices of a closed frame are distinct when its frame held distinct ones, if it succeeds. -/
private theorem nodup_close {fork : Fork} {Meter : Type} [GasMeter Meter] {o : OpenFrame}
    {child : Evm fork Meter} (h : child.error = none → (o.held.map (·.index)).Nodup) :
    ((o.close child).allLogs.map (·.index)).Nodup := by
  unfold OpenFrame.close
  dsimp only
  split
  · rw [CallFrame.allLogs_of_mem_dropLogs _ _ (CallFrame.mem_frames.mpr (.inl rfl))]
    exact List.nodup_nil
  · rename_i herror
    rw [CallFrame.allLogs_eq]
    exact OpenFrame.nodup_reverse (h (by simpa using herror))

/-- A list with no repeat stays so with a list inside, when that list has none and shares none. -/
private theorem nodup_append_middle {α : Type} {front middle back : List α}
    (outer : (front ++ back).Nodup) (inner : middle.Nodup)
    (apart : ∀ a ∈ front ++ back, ∀ b ∈ middle, a ≠ b) : (front ++ (middle ++ back)).Nodup := by
  refine (List.perm_append_comm_assoc front middle back).nodup_iff.mpr ?_
  exact List.nodup_append.mpr ⟨inner, outer, fun b hb a ha => (apart a ha b hb).symm⟩

/-- A step that sends a message is a call or a creation, which sends it one level deeper. -/
private theorem step_child_kind {fork : Fork} {Meter : Type} [GasMeter Meter]
    {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : step fork evm = .ok (.child caller message resume)) :
    message.depth = caller.message.depth + 1 ∧ ∃ kind, FrameKind.ofOp (stepOp evm) = some kind := by
  unfold Evm.step Evm.stepWith at h
  dsimp (config := { zeta := false }) only [id] at h
  split at h
  · rename_i hpc
    dsimp only at h
    split at h
    · cases h
    · rename_i op hop
      split at h
      · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h
        cases hc
      · split at h
        · rename_i run hrun
          have hstep : stepOp evm = some op := by simp [stepOp, hpc, hop]
          rw [hstep]
          refine ⟨?_, ?_⟩
          · rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact callStep_child_depth h
            · exact createStep_child_depth h
          · cases op <;> simp [messageInstruction, callInstruction, callInstructionFor,
              createInstruction, HOrElse.hOrElse, OrElse.orElse, Option.orElse,
              FrameKind.ofOp] at hrun ⊢
        · cases h
  · obtain ⟨_, -, hc⟩ := Base.map_ok_iff.mp h
    cases hc

/-- The address, topics and data of a trace log, as in Yellow Paper §4.4.1. -/
def CallLog.toLog (log : CallLog) : Blocks.Log :=
  { address := log.address, topics := log.topics, data := log.data }

/-- Before transfer logs, a trace of all frames with logging sees every source of receipt logs. -/
private def TracesAllLogs (config : CallTracerConfig) (fork : Fork) : Prop :=
  fork < .glamsterdam ∧ config.withLog = true ∧ config.onlyTopCall = false

/-- The positions recover the logs in order, numbered consecutively from the first index. -/
private def OrderedLogsMatch (own : List CallLog) (calls : List CallFrame) (first : Nat)
    (logs : Array Blocks.Log) : Prop :=
  LogPositionsOrderedOf own calls ∧
    (orderedLogsOf own calls).map CallLog.toLog = logs.toList ∧
    (orderedLogsOf own calls).map (·.index) = List.range' first logs.size

/-- An open frame stores both lists newest first. -/
private def OpenFrame.OrderedLogsMatch (o : OpenFrame) (logs : Array Blocks.Log) : Prop :=
  Rpc.OrderedLogsMatch o.frame.logs.reverse o.frame.calls.reverse o.firstLogIndex logs

/-- A fresh frame reports the empty log series. -/
private theorem OpenFrame.orderedLogsMatch_empty {o : OpenFrame}
    (logs : o.frame.logs = []) (calls : o.frame.calls = []) : o.OrderedLogsMatch #[] := by
  simp [OpenFrame.OrderedLogsMatch, Rpc.OrderedLogsMatch, logs, calls, logPositionsOrderedOf_nil,
    orderedLogsOf_nil]

/-- A LOG step records the current number of children and takes the next block index. -/
private theorem OpenFrame.OrderedLogsMatch.push {o : OpenFrame} {logs : Array Blocks.Log}
    -- The interleaving agrees with the substate before the step.
    (h : o.OrderedLogsMatch logs) (l : Blocks.Log) :
    -- Adding the new log at the current position preserves agreement.
    OpenFrame.OrderedLogsMatch
      { o with frame := { o.frame with logs :=
          { address := l.address, topics := l.topics, data := l.data
            position := o.frame.calls.length, index := o.firstLogIndex + logs.size } ::
              o.frame.logs } }
      (logs.push l) := by
  obtain ⟨pos, contents, indices⟩ := h
  simp only [OpenFrame.OrderedLogsMatch, Rpc.OrderedLogsMatch, List.reverse_cons]
  refine ⟨pos.addLog (by simp), ?_⟩
  rw [orderedLogsOf_addLog (by simp)]
  simp only [List.map_append, List.map_cons, List.map_nil, contents, indices, Array.toList_push,
    Array.size_push, List.range'_1_concat]
  exact ⟨rfl, trivial⟩

/-- A child occupies a position even when it contributes no log. -/
private theorem OpenFrame.OrderedLogsMatch.addCall {o : OpenFrame} {logs more : Array Blocks.Log}
    {child : CallFrame} (h : o.OrderedLogsMatch logs)
    (hc : Rpc.OrderedLogsMatch child.logs child.calls (o.firstLogIndex + logs.size) more) :
    (o.addCall child).OrderedLogsMatch (logs ++ more) := by
  obtain ⟨pos, contents, indices⟩ := h
  obtain ⟨valid, body, numbers⟩ := hc
  rw [← child.orderedLogs_eq] at body numbers
  simp only [OpenFrame.OrderedLogsMatch, Rpc.OrderedLogsMatch, OpenFrame.addCall, List.reverse_cons,
    orderedLogsOf_addCall pos, List.map_append, contents, body, indices, numbers,
    Array.toList_append, Array.size_append, List.range'_append_1]
  exact ⟨pos.addCall (child.logPositionsOrdered_iff.mpr valid), trivial, trivial⟩

/-- A closed child keeps its ordered logs on success, and its subtree reports none on failure. -/
private theorem orderedLogsMatch_close {fork : Fork} {Meter : Type} [GasMeter Meter]
    {o : OpenFrame} {child : Evm fork Meter}
    (h : child.error = none → o.OrderedLogsMatch child.substate.logs) :
    OrderedLogsMatch (o.close child).logs (o.close child).calls o.firstLogIndex
      (passedLogs child) := by
  unfold OrderedLogsMatch
  rw [← CallFrame.logPositionsOrdered_iff, ← CallFrame.orderedLogs_eq]
  cases he : child.error with
  | some e =>
    -- The call tracer schema omits the logs of a frame that reverts or halts with an error.
    simp [OpenFrame.close, he, passedLogs, CallFrame.logPositionsOrdered_dropLogs,
      CallFrame.orderedLogs_dropLogs]
  | none =>
    rw [CallFrame.logPositionsOrdered_iff, CallFrame.orderedLogs_eq]
    simpa only [OpenFrame.OrderedLogsMatch, OrderedLogsMatch, OpenFrame.close, he, passedLogs,
      Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using h he

/-- The tracer skips the frames of `message`: it reports the frame of the transaction alone. -/
private abbrev Skips (config : CallTracerConfig) {fork : Fork} (message : Message fork) : Prop :=
  config.onlyTopCall = true ∧ message.depth ≠ 0

/-- The tracer in a frame: as before if skipped, else the frame on top with its logs in place. -/
private def Tracks (config : CallTracerConfig) {fork : Fork} {Meter : Type} [GasMeter Meter]
    (message : Message fork) (S : List OpenFrame) (first : Nat) (t0 t : CallTracer)
    (evm : Evm fork Meter) : Prop :=
  evm.message = message ∧
    if Skips config message then t = t0
    else ∃ o, t.stack = o :: S ∧ o.firstLogIndex = first ∧
      (o.Fits evm.substate.logs ∨ (evm.running = false ∧ evm.error.isSome)) ∧
      (TracesAllLogs config fork → evm.error = none → o.OrderedLogsMatch evm.substate.logs)

/-- The tracer `t` before a message: skipped, or with a new open frame at `first` above `S`. -/
private def Begins (config : CallTracerConfig) {fork : Fork} (message : Message fork)
    (S : List OpenFrame) (first : Nat) (t : CallTracer) : Prop :=
  Skips config message ∨ ∃ o, t.stack = o :: S ∧ o.firstLogIndex = first ∧ o.frame.logs = [] ∧
    o.frame.calls = []

/-- The tracer `t'` after a message from `t` that ends in `ended`.

It is as before if skipped, else its frame is on top, with its logs in place unless it failed. -/
private def Ends (config : CallTracerConfig) {fork : Fork} {Meter : Type} [GasMeter Meter]
    (message : Message fork) (S : List OpenFrame) (first : Nat) (t t' : CallTracer)
    (ended : Evm fork Meter) : Prop :=
  if Skips config message then t' = t
  else ∃ o, t'.stack = o :: S ∧ o.firstLogIndex = first ∧
    (o.Fits ended.substate.logs ∨ ended.error.isSome) ∧
    (TracesAllLogs config fork → ended.error = none → o.OrderedLogsMatch ended.substate.logs)

section Events

variable (config : CallTracerConfig) {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A step that fails leaves the tracer, and halts the frame. -/
private theorem tracks_error {message : Message fork} {S : List OpenFrame} {first : Nat}
    {t0 t : CallTracer} {evm : Evm fork Meter} (e : EvmError)
    (pre : Tracks config message S first t0 t evm) :
    Tracks config message S first t0 (CallTracer.record config (.step evm (.error e)) t)
      (exceptionalHalt evm e) := by
  obtain ⟨hm, hrest⟩ := pre
  refine ⟨hm, ?_⟩
  split
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)] at hrest
    exact hrest
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)] at hrest
    obtain ⟨o, hstack, hfirst, -⟩ := hrest
    exact ⟨o, hstack, hfirst, .inr ⟨rfl, rfl⟩, fun _ h => nomatch h⟩

/-- A step to the next frame keeps the tracer on that frame. -/
private theorem tracks_next [LawfulGasMeter Meter] {message : Message fork}
    {S : List OpenFrame} {first : Nat}
    {t0 t : CallTracer} {evm after : Evm fork Meter}
    (pre : Tracks config message S first t0 t evm) (running : evm.running = true)
    (hs : step fork evm = .ok (.next after)) :
    Tracks config message S first t0 (CallTracer.record config (.step evm (.ok (.next after))) t)
      after := by
  obtain ⟨hm, hrest⟩ := pre
  have keep := (stepRules_messageCode (fork := fork) (Meter := Meter)).step hs
  have grow : evm.substate.logs.toList <+: after.substate.logs.toList := logs_prefix_step hs
  refine ⟨keep.1.trans hm, ?_⟩
  by_cases skips : Skips config message
  · rw [ite_eq_left_of_eq_true _ _ (eq_true skips)] at hrest ⊢
    subst hrest
    have depth : evm.message.depth ≠ 0 := hm ▸ skips.2
    dsimp only [CallTracer.record]
    split
    · rfl
    · split
      · simp [skips.1, depth]
      · simp [skips.1]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false skips)] at hrest ⊢
    obtain ⟨o, hstack, hfirst, hfits, order⟩ := hrest
    have fits : o.Fits evm.substate.logs := hfits.resolve_right fun ⟨h, _⟩ => by simp_all
    -- Before Glamsterdam, the only possible growth is the one entry of LOG0 to LOG4.
    have stepLogs (full : TracesAllLogs config fork) :
        after.substate.logs = evm.substate.logs ∨
        (∃ n, stepOp evm = some (.log n)) ∧
          ∃ l, after.substate.logs = evm.substate.logs.push l := by
      rcases logs_of_step_next full.1 hs with eq | ⟨⟨pc, n, op⟩, push⟩
      · exact .inl eq
      · exact .inr ⟨⟨n, by simp [stepOp, pc, op]⟩, push⟩
    have before (full : TracesAllLogs config fork) (ok : after.error = none) :=
      order full (error_eq_none_of_step_next hs ok)
    dsimp only [CallTracer.record]
    split
    · rename_i failed
      exact ⟨o, hstack, hfirst, .inl (fits.mono grow), fun _ ok => by simp [ok] at failed⟩
    · split
      · split
        · rename_i disabled
          refine ⟨o, hstack, hfirst, .inl (fits.mono grow), fun full _ => ?_⟩
          simp [full.2.1, full.2.2] at disabled
        · split
          · rename_i log hlog
            simp only [CallTracer.update, hstack]
            refine ⟨_, rfl, hfirst, .inl ⟨fun ℓ hℓ => ?_, ?_⟩, ?_⟩
            · simp only [List.mem_cons] at hℓ
              rcases hℓ with (rfl | hℓ) | ⟨c, hc, hℓ⟩
              · refine ⟨Nat.le_add_right _ _, log, ?_, rfl, rfl, rfl⟩
                rw [Nat.add_sub_cancel_left]
                exact hlog
              · exact (fits.1 ℓ (.inl hℓ)).mono grow
              · exact (fits.1 ℓ (.inr ⟨c, hc, hℓ⟩)).mono grow
            · -- The new log takes the index past every log that the frame holds.
              simp only [OpenFrame.held, List.cons_append, List.map_cons, List.nodup_cons]
              refine ⟨fun hmem => ?_, fits.2⟩
              obtain ⟨ℓ, hℓ, heq⟩ := List.mem_map.mp hmem
              have := (fits.1 ℓ (OpenFrame.mem_held.mp hℓ)).lt
              omega
            · intro full ok
              rcases stepLogs full with same | ⟨-, l, push⟩
              · simp [same] at hlog
              rw [push, Array.getElem?_push_size, Option.some.injEq] at hlog
              subst log
              rw [push]
              exact (before full ok).push l
          · rename_i missing
            refine ⟨o, hstack, hfirst, .inl (fits.mono grow), fun full ok => ?_⟩
            rcases stepLogs full with same | ⟨-, l, push⟩
            · rw [same]
              exact before full ok
            · simp [push] at missing
      · rename_i other
        have unchanged (full : TracesAllLogs config fork) :
            after.substate.logs = evm.substate.logs := by
          rcases stepLogs full with same | ⟨⟨n, op⟩, -⟩
          · exact same
          · exact False.elim (other n op)
        split
        · rename_i top
          refine ⟨o, hstack, hfirst, .inl (fits.mono grow), fun full _ => ?_⟩
          simp [full.2.2] at top
        · split
          · rename_i frame hframe
            simp only [CallTracer.update, hstack, OpenFrame.addCall]
            obtain ⟨logs, calls⟩ := stepFrame_eq_some hframe
            have none : frame.allLogs = [] := by rw [CallFrame.allLogs_eq, logs, calls]; rfl
            refine ⟨_, rfl, hfirst, .inl ⟨fun ℓ hℓ => ?_, ?_⟩, ?_⟩
            · rcases hℓ with hℓ | ⟨c, hc, hℓ⟩
              · exact (fits.1 ℓ (.inl hℓ)).mono grow
              · rcases List.mem_cons.mp hc with rfl | hc
                · rw [none] at hℓ
                  cases hℓ
                · exact (fits.1 ℓ (.inr ⟨c, hc, hℓ⟩)).mono grow
            · simpa [OpenFrame.held, none] using fits.2
            · intro full ok
              rw [unchanged full]
              have silent : OrderedLogsMatch frame.logs frame.calls
                  (o.firstLogIndex + evm.substate.logs.size) #[] := by
                simp [OrderedLogsMatch, logs, calls, logPositionsOrderedOf_nil, orderedLogsOf_nil]
              simpa [OpenFrame.addCall] using (before full ok).addCall silent
          · refine ⟨o, hstack, hfirst, .inl (fits.mono grow), fun full ok => ?_⟩
            rw [unchanged full]
            exact before full ok

/-- A caller that takes in a child keeps its logs first. -/
private theorem logs_prefix_incorporateChild (caller child : Evm fork Meter) :
    caller.substate.logs.toList <+: (incorporateChild fork caller child).substate.logs.toList := by
  rw [logs_incorporateChild, Array.toList_append]
  exact List.prefix_append _ _

/-- A step that sends a message keeps the tracer on its frame, once the message ends. -/
private theorem tracks_child [LawfulGasMeter Meter] {message : Message fork}
    {S : List OpenFrame} {first : Nat}
    {t0 t t2 : CallTracer} {evm caller child : Evm fork Meter} {sent : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The tracer tracks the frame `evm`, which runs.
    (pre : Tracks config message S first t0 t evm) (running : evm.running = true)
    -- The step of `evm` sends the message `sent` from `caller`.
    (hs : step fork evm = .ok (.child caller sent resume))
    -- The tracer after the message ends as the message says, from any start that it accepts.
    (ends : ∀ S' first', Begins config sent S' first'
        (CallTracer.record config (.step evm (.ok (.child caller sent resume))) t) →
      Ends config sent S' first'
        (CallTracer.record config (.step evm (.ok (.child caller sent resume))) t) t2 child) :
    -- After the end of the message, the tracer tracks the frame that resumes.
    (∀ after, resume child = .ok after →
      Tracks config message S first t0 (CallTracer.record config (.ended child) t2) after) ∧
    -- It also tracks the frame halted by a failed resume.
    ∀ e, Tracks config message S first t0 (CallTracer.record config (.ended child) t2)
      (exceptionalHalt evm e) := by
  obtain ⟨hm, hrest⟩ := pre
  obtain ⟨depth, kind, hkind⟩ := step_child_kind hs
  have keep := ((stepRules_messageCode (fork := fork) (Meter := Meter)).step hs).1
  have grow : evm.substate.logs.toList <+: caller.substate.logs.toList := (logs_prefix_step hs).1
  have sentDepth : sent.depth ≠ 0 := by omega
  -- The frame that resumes has the message of the frame and the logs of the caller and child.
  have resumed : ∀ after, resume child = .ok after → after.message = message ∧
      after.substate.logs = (incorporateChild fork caller child).substate.logs :=
    fun after hres =>
      have same := sameContext_of_step_eq_child hs hres
      ⟨same.message.trans ((message_incorporateChild _ _).trans (keep.1.trans hm)),
        by rw [same.substate]⟩
  by_cases top : config.onlyTopCall = true
  · -- The tracer skips the message, and is the same after it.
    have skip : Skips config sent := ⟨top, sentDepth⟩
    have h1 : CallTracer.record config (.step evm (.ok (.child caller sent resume))) t = t := by
      dsimp only [CallTracer.record]
      split
      · simp [top]
      · rfl
    have h2 := ends S first (.inl skip)
    rw [Ends, ite_eq_left_of_eq_true _ _ (eq_true skip), h1] at h2
    rw [h2]
    have h3 : CallTracer.record config (.ended child) t = t := by
      simp [CallTracer.record, top]
    rw [h3]
    by_cases skips : Skips config message
    · rw [ite_eq_left_of_eq_true _ _ (eq_true skips)] at hrest
      refine ⟨fun after hres => ⟨(resumed after hres).1, ?_⟩, fun e => ⟨hm, ?_⟩⟩ <;>
        rw [ite_eq_left_of_eq_true _ _ (eq_true skips)] <;> exact hrest
    · rw [ite_eq_right_of_eq_false _ _ (eq_false skips)] at hrest
      obtain ⟨o, hstack, hfirst, hfits, order⟩ := hrest
      have fits : o.Fits evm.substate.logs := hfits.resolve_right fun ⟨h, _⟩ => by simp_all
      refine ⟨fun after hres => ⟨(resumed after hres).1, ?_⟩, fun e => ⟨hm, ?_⟩⟩ <;>
        rw [ite_eq_right_of_eq_false _ _ (eq_false skips)]
      · refine ⟨o, hstack, hfirst, .inl (fits.mono (grow.trans ?_)),
          fun full _ => by simp [TracesAllLogs, top] at full⟩
        rw [(resumed after hres).2]
        exact logs_prefix_incorporateChild caller child
      · exact ⟨o, hstack, hfirst, .inr ⟨rfl, rfl⟩, fun _ h => nomatch h⟩
  · -- The tracer opens a frame for the message, and closes it into the frame of `evm`.
    have skips : ¬Skips config message := fun h => top h.1
    have notSkip : ¬Skips config sent := fun h => top h.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false skips)] at hrest
    obtain ⟨o, hstack, hfirst, hfits, order⟩ := hrest
    have fits : o.Fits evm.substate.logs := hfits.resolve_right fun ⟨h, _⟩ => by simp_all
    have h1 : CallTracer.record config (.step evm (.ok (.child caller sent resume))) t =
        { stack := openedFrame kind evm caller sent o.firstLogIndex :: o :: S } := by
      simp only [CallTracer.record, hkind, hstack, top]
      rfl
    have h2 := ends (o :: S) (first + caller.substate.logs.size)
      (.inr ⟨_, by rw [h1], by simp [openedFrame, hfirst], rfl, rfl⟩)
    rw [Ends, ite_eq_right_of_eq_false _ _ (eq_false notSkip)] at h2
    obtain ⟨o', hstack', hfirst', hfits', childOrder⟩ := h2
    have h3 : CallTracer.record config (.ended child) t2 =
        { stack := o.addCall (o'.close child) :: S } := by
      simp only [CallTracer.record, top, hstack']
      rfl
    rw [h3]
    refine ⟨fun after hres => ⟨(resumed after hres).1, ?_⟩, fun e => ⟨hm, ?_⟩⟩ <;>
      rw [ite_eq_right_of_eq_false _ _ (eq_false skips)]
    · have inc := logs_prefix_incorporateChild caller child
      rw [(resumed after hres).2]
      refine ⟨_, rfl, hfirst, .inl ⟨fun ℓ hℓ => ?_, ?_⟩, ?_⟩
      · rcases hℓ with hℓ | ⟨c, hc, hℓ⟩
        · exact (fits.1 ℓ (.inl hℓ)).mono (grow.trans inc)
        · rcases List.mem_cons.mp hc with rfl | hc
          · obtain ⟨ok, mem⟩ := mem_allLogs_close hℓ
            rw [(incorporateChild_of_success ok).1]
            have fit := (hfits'.resolve_right (by simp [ok])).1 ℓ mem
            rw [hfirst', ← hfirst] at fit
            exact fit.append
          · exact (fits.1 ℓ (.inr ⟨c, hc, hℓ⟩)).mono (grow.trans inc)
      · -- The logs of the closed frame have distinct indices, past those that the frame held.
        simp only [OpenFrame.held, OpenFrame.addCall, List.flatMap_cons, List.map_append]
        refine nodup_append_middle (by simpa [OpenFrame.held] using fits.2)
          (nodup_close (fun ok => (hfits'.resolve_right (by simp [ok])).2)) ?_
        intro a ha b hb
        rw [← List.map_append] at ha
        obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp ha
        obtain ⟨ℓ', hℓ', rfl⟩ := List.mem_map.mp hb
        have lt := (fits.1 ℓ (OpenFrame.mem_held.mp hℓ)).lt
        obtain ⟨ok, mem⟩ := mem_allLogs_close hℓ'
        have le := ((hfits'.resolve_right (by simp [ok])).1 ℓ' mem).1
        have size := grow.length_le
        simp only [Array.length_toList] at size
        omega
      · intro full ok
        -- The child starts at the next index and passes on exactly its surviving logs.
        have parent := order full (error_eq_none_of_step_resume hs hres ok)
        have closed := orderedLogsMatch_close (childOrder full)
        rw [hfirst', ← hfirst, logs_of_step_child hs] at closed
        rw [logs_incorporateChild, logs_of_step_child hs]
        exact parent.addCall closed
    · exact ⟨_, rfl, hfirst, .inr ⟨rfl, rfl⟩, fun _ h => nomatch h⟩

/-- A traced run of a frame keeps the tracer on the frame, until the frame that ends the run. -/
private theorem runFrameWith_tracks [LawfulGasMeter Meter] {message : Message fork}
    {S : List OpenFrame} {first : Nat} {t0 : CallTracer} {bound : Nat}
    {runChild : MessageRunnerIn (StateT CallTracer (Except EvmError)) fork Meter bound}
    -- Each message that the runner runs ends as it says, from any start that it accepts.
    (children : ∀ caller sent lt t r, runChild caller sent lt t = .ok r →
      ∀ S' first', Begins config sent S' first' t → Ends config sent S' first' t r.2 r.1.val)
    -- The frame holds at most the gas `bound`, and `t` is the tracer before the run.
    (evm : Evm fork Meter) (within : GasMeter.gasHeld evm.gas ≤ bound) (t : CallTracer)
    {r : { after : Evm fork Meter // GasMeter.gasHeld after.gas ≤ bound } × CallTracer}
    -- The traced run of the frame gives `r`.
    (run : runFrameWith (fun event => modify (CallTracer.record config event)) (step fork)
      (step_decreases fork) bound runChild evm within t = .ok r)
    -- The tracer tracks the frame at the start.
    (pre : Tracks config message S first t0 t evm) :
    -- The tracer at the end tracks the frame that ends the run.
    Tracks config message S first t0 r.2 r.1.val := by
  induction h : measure evm using Nat.strongRecOn generalizing evm t r with
  | _ n ih =>
  subst h
  generalize hm : runFrameWith (fun event => modify (CallTracer.record config event))
    (step fork) (step_decreases fork) bound runChild evm within = m at run
  rw [runFrameWith] at hm
  by_cases running : evm.running
  · simp only [running, dite_true] at hm
    split at hm <;> rename_i hs <;> subst hm
    · rename_i e
      by_cases aborts : e.aborts <;>
        simp [aborts, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw, throwThe,
          MonadExceptOf.throw, StateT.lift] at run
      subst run
      exact tracks_error config e pre
    · rename_i after
      simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      exact ih _ (step_decreases fork running hs) _ _ _ run
        (tracks_next config pre running hs) rfl
    · rename_i caller sent resume
      simp only [bind, StateT.bind, modify, modifyGet, MonadStateOf.modifyGet,
        StateT.modifyGet, pure, Except.bind, Except.pure] at run
      generalize Nat.lt_of_lt_of_le (step_decreases fork running hs).1 within = lt at run
      cases hr : runChild caller sent lt
        (CallTracer.record config (.step evm (.ok (.child caller sent resume))) t)
      all_goals rw [hr] at run
      · cases run
      rename_i a
      obtain ⟨⟨child, used⟩, t2⟩ := a
      have back := tracks_child config pre running hs (children _ _ _ _ _ hr)
      dsimp only at run
      cases hres : resume child with
      | error e =>
        rw [runFrameWith_match_error hres] at run
        by_cases aborts : e.aborts <;>
          simp [aborts, pure, StateT.pure, throw, throwThe, MonadExceptOf.throw,
            StateT.lift, Except.pure, bind, Except.bind] at run
        subst run
        exact back.2 e
      | ok after =>
        rw [runFrameWith_match_ok hres] at run
        exact ih _ ((step_decreases fork running hs).2 child _ used hres) _ _ _ run
          (back.1 after hres) rfl
  · simp only [running] at hm
    subst hm
    cases run
    exact pre

end Events

section Messages

variable (config : CallTracerConfig) {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A tracer that a message accepts at its start ends as it says, if no frame of it runs. -/
private theorem ends_of_begins {message : Message fork} {S : List OpenFrame} {first : Nat}
    {t : CallTracer} {state : State.TransactionState} (ended : Evm fork Meter)
    (h : Begins config message S first t)
    (fresh : TracesAllLogs config fork → ended.substate.logs = #[]) :
    Ends config message S first t t (rollbackOnError state ended) := by
  unfold Ends
  split
  · rfl
  · obtain ⟨o, hstack, hfirst, logs, calls⟩ := h.resolve_left ‹_›
    refine ⟨o, hstack, hfirst, .inl ⟨fun ℓ hℓ => ?_, by simp [OpenFrame.held, logs, calls]⟩,
      fun full _ => ?_⟩
    · simp [logs, calls] at hℓ
    · unfold rollbackOnError
      split <;> simpa only [fresh full] using OpenFrame.orderedLogsMatch_empty logs calls

/-- A tracer that a message accepts at its start tracks the first frame of the message. -/
private theorem tracks_of_begins {message : Message fork} {S : List OpenFrame} {first : Nat}
    {t : CallTracer} {evm : Evm fork Meter} (hm : evm.message = message)
    (h : Begins config message S first t)
    (fresh : TracesAllLogs config fork → evm.substate.logs = #[]) :
    Tracks config message S first t t evm := by
  refine ⟨hm, ?_⟩
  split
  · rfl
  · obtain ⟨o, hstack, hfirst, logs, calls⟩ := h.resolve_left ‹_›
    refine ⟨o, hstack, hfirst, .inl ⟨fun ℓ hℓ => ?_, by simp [OpenFrame.held, logs, calls]⟩,
      fun full _ => ?_⟩
    · simp [logs, calls] at hℓ
    · rw [fresh full]
      exact OpenFrame.orderedLogsMatch_empty logs calls

/-- The tracer at the end of the frames of a message ends as it says, after the rollback. -/
private theorem ends_rollbackOnError {message : Message fork} {S : List OpenFrame} {first : Nat}
    {t t' : CallTracer} {evm : Evm fork Meter} (snapshot : State.TransactionState)
    (h : Tracks config message S first t t' evm) :
    Ends config message S first t t' (rollbackOnError snapshot evm) := by
  obtain ⟨-, hrest⟩ := h
  have same : (rollbackOnError snapshot evm).substate = evm.substate ∧
      (rollbackOnError snapshot evm).error = evm.error := by
    rcases rollbackOnError_cases snapshot evm with ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr] <;>
      exact ⟨rfl, rfl⟩
  unfold Ends
  split
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)] at hrest
    exact hrest
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)] at hrest
    obtain ⟨o, hstack, hfirst, hfits, order⟩ := hrest
    rw [same.1, same.2]
    exact ⟨o, hstack, hfirst, hfits.imp_right And.right, order⟩

/-- A deposit of code keeps the end of a message as it says. -/
private theorem ends_depositCode {message : Message fork} {S : List OpenFrame} {first : Nat}
    {t t' : CallTracer} {evm after : Evm fork Meter} {snapshot : State.TransactionState}
    (hd : depositCode fork snapshot evm = .ok after)
    (h : Ends config message S first t t' evm) : Ends config message S first t t' after := by
  unfold Ends at h ⊢
  split
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)] at h
    exact h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)] at h
    obtain ⟨o, hstack, hfirst, hfits, order⟩ := h
    refine ⟨o, hstack, hfirst, ?_⟩
    rcases depositCode_cases_error hd with ⟨-, herr⟩ | ⟨ok, -, hsub, -⟩
    · exact ⟨.inr (Option.isSome_iff_ne_none.mpr herr), fun _ h => absurd h herr⟩
    · rw [hsub]
      exact ⟨.inl (hfits.resolve_right (by simp [ok])), fun full _ => order full ok⟩

/-- A traced run of a call or a creation ends as the message says, from a start it accepts. -/
private theorem process_ends [LawfulGasMeter Meter] (n : Nat) :
    -- Take a message with the gas `n`.
    ∀ message : Message fork, message.gas = n →
      -- A traced call that succeeds ends as the message says, from a start that it accepts.
      (∀ state substate (meter : Meter) held t r,
        processMessageWith (M := StateT CallTracer (Except EvmError)) fork
          (fun event => modify (CallTracer.record config event)) message state substate
          meter held t = .ok r →
        substate.logs = #[] → ∀ S first, Begins config message S first t →
          Ends config message S first t r.2 r.1.val) ∧
      -- So does a traced creation that succeeds.
      (∀ state substate (meter : Meter) held t r,
        processCreateMessageWith (M := StateT CallTracer (Except EvmError)) fork
          (fun event => modify (CallTracer.record config event)) message state substate
          meter held t = .ok r →
        substate.logs = #[] → ∀ S first, Begins config message S first t →
          Ends config message S first t r.2 r.1.val) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro message gas
  have call : ∀ state substate (meter : Meter) held t r,
      processMessageWith (M := StateT CallTracer (Except EvmError)) fork
        (fun event => modify (CallTracer.record config event)) message state substate
        meter held t = .ok r →
      substate.logs = #[] → ∀ S first, Begins config message S first t →
        Ends config message S first t r.2 r.1.val := by
    intro state substate meter held t r h empty S first begins
    rw [processMessageWith] at h
    obtain ⟨r', hx, rfl⟩ := Base.stateT_map_eq_ok_value h
    clear h
    replace h := hx
    dsimp only at h ⊢
    by_cases ht : message.shouldTransferValue = true ∧ message.value ≠ 0
    all_goals
      first | simp only [ite_eq_left ht] at h | simp only [ite_eq_right ht] at h
      obtain ⟨⟨_, mid⟩, h1, hj⟩ := Base.stateT_bind_eq_ok h
      first | obtain rfl := stateT_liftExcept_state h1 | obtain rfl := stateT_pure_state h1
      -- The initial value transfer adds no log before Glamsterdam.
      have fresh (full : TracesAllLogs config fork) :
          pushTransferLog fork substate.logs message.caller message.currentTarget message.value =
            #[] := (pushTransferLog_of_lt full.1 _ _ _ _).trans empty
      cases hp : precompileAddress fork message with
      | some address =>
        simp only [hp] at hj
        by_cases hd : message.disablePrecompiles = true
        · simp only [hd, ite_true] at hj
          cases hj
          refine ends_of_begins config _ begins (fun full => ?_)
          first | exact empty | exact fresh full
        · -- A precompile runs without a step event and preserves the log array.
          simp only [hd] at hj
          generalize hx : processMessageWith.match_1 _ _ _ _ _ = act at hj
          split at hx <;> rename_i hr <;> subst act <;> cases hj
          · refine ends_of_begins config _ begins (fun full => ?_)
            rw [(staticStep_runPrecompile hr).logs]
            first | rw [ite_eq_left ht] | rw [ite_eq_right ht]
            first | exact empty | exact fresh full
          · refine ends_of_begins config _ begins (fun full => ?_)
            first | exact empty | exact fresh full
      | none =>
        simp only [hp] at hj
        refine ends_rollbackOnError config state (runFrameWith_tracks config (message := message)
          (fun caller child lt t r hr S' first' hb => ?_) _ _ _ hj
          (tracks_of_begins config rfl begins (fun full => by
            first | exact empty | exact fresh full)))
        have lt' : child.gas < n := gas ▸ lt
        cases hc : child.target <;> simp only [hc] at hr
        · exact (ih _ lt' child rfl).2 _ _ _ _ _ _ hr rfl S' first' hb
        · exact (ih _ lt' child rfl).1 _ _ _ _ _ _ hr rfl S' first' hb
  refine ⟨call, fun state substate meter held t r h empty S first begins => ?_⟩
  rw [processCreateMessageWith] at h
  obtain ⟨⟨_, mid⟩, h1, hrest⟩ := Base.stateT_bind_eq_ok h
  obtain rfl := stateT_liftExcept_state h1
  obtain ⟨⟨⟨evm, used⟩, mid'⟩, h2, hdep⟩ := Base.stateT_bind_eq_ok hrest
  have post := call _ _ _ _ _ _ h2 empty S first begins
  dsimp only at hdep
  obtain ⟨after, hd, hdep⟩ := processCreateMessageWith_match_eq_ok (fun _ _ => rfl) hdep
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq] at hdep
  have hv := congrArg (fun p => p.1.val) hdep
  have hs := congrArg Prod.snd hdep
  dsimp only at hv hs
  rw [← hv, ← hs]
  exact ends_depositCode config hd post

/-- A failed transaction passes on no logs, and a successful one leaves its frame on top. -/
private def OutputFits (config : CallTracerConfig) (fork : Fork) (first : Nat) (t : CallTracer)
    (error : Option EvmError) (logs : Array Blocks.Log) : Prop :=
  if error.isSome then logs = #[]
  else ∃ o, t.stack = [o] ∧ o.firstLogIndex = first ∧ o.Fits logs ∧
    (TracesAllLogs config fork → o.OrderedLogsMatch logs)

/-- A traced message of a transaction that succeeds leaves the logs of its frame in place. -/
private theorem processMessageCallWith_fits [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : State.TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : Nat}
    {r : CallOutput × CallTracer}
    -- The traced message, from the tracer at the start, gives `r`.
    (h : processMessageCallWith (Meter := Meter) (M := StateT CallTracer (Except EvmError))
      (fun event => modify (CallTracer.record config event)) chainId message state substate
      auths paid (fun _ => pure ()) (CallTracer.start first) = .ok r)
    -- The transaction starts at depth zero with no logs.
    (depth : message.depth = 0) (empty : substate.logs = #[]) :
    -- The output keeps exactly the logs that survive the transaction.
    OutputFits config fork first r.2 r.1.error r.1.logs := by
  rw [processMessageCallWith] at h
  revert h
  rcases hp : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid with
    ⟨e, read⟩ | prepared <;> intro h
  · by_cases aborts : e.aborts
    · simp [aborts, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind] at h
    · simp only [aborts] at h
      simp only [Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Except.pure,
        Except.ok.injEq] at h
      subst h
      rfl
  · obtain ⟨⟨_, t⟩, ha, h⟩ := Base.stateT_bind_eq_ok h
    obtain rfl := stateT_pure_state ha
    -- The first frame is at depth 0, so the tracer opens no frame for it.
    have begins : Begins config prepared.message [] first (CallTracer.start first) := by
      refine .inr ⟨_, rfl, rfl, rfl, rfl⟩
    obtain ⟨⟨_, _, _, hm⟩, ⟨_, same⟩, -⟩ := prepareFirstFrame_fields hp
    have fresh : prepared.substate.logs = #[] := by rw [same]; exact empty
    have notSkip : ¬Skips config prepared.message := by
      rw [hm]
      exact fun h => h.2 depth
    revert h
    cases message.target <;> intro h <;> dsimp only at h
    all_goals
      obtain ⟨⟨⟨evm, used⟩, mid⟩, h1, h2⟩ := Base.stateT_bind_eq_ok h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq] at h2
      subst h2
      first
        | have ends := (process_ends config _ _ rfl).1 _ _ _ _ _ _ h1 fresh [] first begins
        | have ends := (process_ends config _ _ rfl).2 _ _ _ _ _ _ h1 fresh [] first begins
      rw [Ends, ite_eq_right_of_eq_false _ _ (eq_false notSkip)] at ends
      obtain ⟨o, hstack, hfirst, hfits, order⟩ := ends
      dsimp only [OutputFits]
      rw [error_ofFrame]
      unfold CallOutput.ofFrame
      split
      · rfl
      · rename_i fine
        exact ⟨o, hstack, hfirst, hfits.resolve_right fine,
          fun full => order full (Option.not_isSome_iff_eq_none.mp fine)⟩

/-- A traced run of a transaction with one meter that succeeds leaves its logs in place. -/
private theorem runTransactionWith_fits [LawfulGasMeter Meter] {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {tx : Transaction} {first : Nat}
    {r : TransactionOutput × CallTracer}
    (h : runTransactionWith Meter (M := StateT CallTracer (Except EvmError))
      (fun event => modify (CallTracer.record config event)) env block included tx some {}
      (fun _ => pure ()) (CallTracer.start first) = .ok r) :
    OutputFits config fork first r.2 r.1.error r.1.logs := by
  rw [runTransactionWith] at h
  obtain ⟨⟨_, t1⟩, h1, h⟩ := Base.stateT_bind_eq_ok h
  obtain rfl := stateT_liftExcept_state h1
  obtain ⟨⟨_, t2⟩, h2, h⟩ := Base.stateT_bind_eq_ok h
  obtain rfl := stateT_liftExcept_state h2
  obtain ⟨⟨message, t3⟩, h3, h⟩ := Base.stateT_bind_eq_ok h
  have depth := depth_transactionMessage (stateT_liftExcept_value h3)
  obtain rfl := stateT_liftExcept_state h3
  obtain ⟨⟨output, t4⟩, h4, h⟩ := Base.stateT_bind_eq_ok h
  dsimp only at h
  obtain ⟨⟨_, t5⟩, h5, h6⟩ := Base.stateT_bind_eq_ok h
  obtain rfl := stateT_liftExcept_state h5
  dsimp only at h6
  obtain ⟨⟨_, t7⟩, h7, h8⟩ := Base.stateT_bind_eq_ok h6
  obtain rfl := stateT_liftExcept_state h7
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq] at h8
  subst h8
  exact processMessageCallWith_fits config h4 depth rfl

/-- A traced transaction that succeeds leaves the logs of its frame in place. -/
private theorem callTraceRun_fits {first : Nat} {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    {r : TransactionOutput × CallTracer}
    (h : callTraceRun config first env block included tx = .ok r) :
    OutputFits config fork first r.2 r.1.error r.1.logs := by
  unfold callTraceRun at h
  rw [StateT.run, processTransactionWith, withForkMeter] at h
  split at h
  · exact runTransactionWith_fits config h
  · exact runTransactionWith_fits config h

end Messages

/-- At the index of each log of a call trace, the block after it holds a log of the same contents.

This proves the block part of a [call tracer schema][src] rule on the index of a log.

The rule says that the index "MUST equal the logIndex of the same log in the transaction receipt".

[src]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/call-tracer.yaml#L176-L186 -/
theorem callTraceTransaction_log_index {fork : Fork} (config : CallTracerConfig)
    (env : BlockEnvironment fork) {index : Nat} {before after : BodyOutput fork}
    {tx : Transaction} {frame : CallFrame}
    -- The body of the block runs the transaction after `before`, to `after`.
    (happly : applyTransaction env index before tx = .ok after)
    -- The call trace of the transaction, after the same body, is `frame`.
    (h : callTraceTransaction config env index before tx = .ok frame)
    -- Take a log that the trace reports.
    {log : CallLog} (hlog : log ∈ frame.allLogs) :
    -- Its index follows the logs of the transactions before it.
    before.logs.length ≤ log.index ∧
    -- The block holds at that index a log of the same account, topics and data.
    ∃ l, after.logs[log.index]? = some l ∧
      l.address = log.address ∧ l.topics = log.topics ∧ l.data = log.data := by
  simp only [callTraceTransaction, bind, Except.bind] at h
  split at h
  · cases h
  rename_i included hincl
  split at h
  · cases h
  rename_i r hrun
  split at h
  · cases h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  replace hrun := Base.mapError_ok_iff.mp hrun
  -- The body runs the same transaction, with the same output.
  obtain ⟨run, rfl⟩ := applyTransaction_steps happly
  have hi : run.included = included :=
    Except.ok.inj (run.includedOk.symm.trans (Base.mapError_ok_iff.mp hincl))
  have hout : run.out = r.1 := by
    have same := callTraceRun_output config before.logs.length env before.block included tx
    rw [hrun] at same
    have := run.outOk
    rw [hi] at this
    exact Except.ok.inj (this.symm.trans same.symm)
  -- A transaction that fails reports no log.
  cases herror : r.1.error with
  | some e =>
    simp only [CallTracer.ofTransaction, CallTracer.rootFrame, herror, Option.isSome_some,
      ↓reduceIte] at hlog
    rw [CallFrame.allLogs_of_mem_dropLogs _ _ (CallFrame.mem_frames.mpr (.inl rfl))] at hlog
    cases hlog
  | none =>
    have result := callTraceRun_fits config hrun
    simp only [OutputFits, herror, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at result
    obtain ⟨o, hstack, hfirst, fits, -⟩ := result
    simp only [CallTracer.ofTransaction, CallTracer.rootFrame, herror, hstack,
      List.getLast?_singleton, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlog
    rw [CallFrame.allLogs_eq] at hlog
    simp only [List.mem_append, List.mem_reverse, List.mem_flatMap] at hlog
    obtain ⟨le, l, hl, rest⟩ := fits.1 log hlog
    rw [hfirst] at le hl
    refine ⟨le, l, ?_, rest⟩
    simp only [hout]
    rw [List.getElem?_append_right le, ← Array.getElem?_toList] at *
    exact hl

/-- No two logs of a call trace share an index.

This proves a weaker part of a [call tracer schema][src] rule on the index of a log.

The rule says that the index is "the number of logs that took effect in the block before this one".

[src]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/call-tracer.yaml#L179-L183 -/
theorem callTraceTransaction_logs_nodup {fork : Fork} (config : CallTracerConfig)
    (env : BlockEnvironment fork) {index : Nat} {before : BodyOutput fork} {tx : Transaction}
    {frame : CallFrame}
    -- The call trace of the transaction, after the body so far, is `frame`.
    (h : callTraceTransaction config env index before tx = .ok frame) :
    -- The logs that the trace reports have pairwise distinct indices.
    (frame.allLogs.map (·.index)).Nodup := by
  simp only [callTraceTransaction, bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i r hrun
  split at h
  · cases h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  -- A transaction that fails reports no log.
  cases herror : r.1.error with
  | some e =>
    simp only [CallTracer.ofTransaction, CallTracer.rootFrame, herror, Option.isSome_some,
      ↓reduceIte]
    rw [CallFrame.allLogs_of_mem_dropLogs _ _ (CallFrame.mem_frames.mpr (.inl rfl))]
    exact List.nodup_nil
  | none =>
    have result := callTraceRun_fits config (Base.mapError_ok_iff.mp hrun)
    simp only [OutputFits, herror, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at result
    obtain ⟨o, hstack, -, fits, -⟩ := result
    simp only [CallTracer.ofTransaction, CallTracer.rootFrame, herror, hstack,
      List.getLast?_singleton, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [CallFrame.allLogs_eq]
    exact OpenFrame.nodup_reverse fits.2

/-- The trace and receipt at one transaction come from the same run and count the same prefix. -/
private theorem callTraceBlock_log_run {config : CallTracerConfig} {chainConfig : ChainConfig}
    {chain : BlockChain} {checkSeal : Bool} {record : BlockRecord} {traces : List CallFrame}
    {infos : List ReceiptInfo}
    -- The record holds the receipts of its block on this chain.
    (hfollows : ChainView.Follows chain checkSeal record)
    -- The block trace succeeds.
    (htraces : callTraceBlock config chain record.block = .ok traces)
    -- The receipt objects are available.
    (hinfos : record.receiptInfos chainConfig = .ok infos)
    -- Take the same transaction in both lists.
    {i : Nat} (hi : i < traces.length) (hinfo : i < infos.length) :
    -- The transaction enters the body and produces the given frame.
    ∃ env before tx, ∃ run : ApplyTransactionRun (fork := record.fork) env i before tx {},
      applyTransaction env i before tx = .ok run.result ∧
      callTraceTransaction config env i before tx = .ok traces[i] ∧
      -- Both counts of the preceding logs agree.
      record.logsBefore i = before.logs.length ∧
      -- The receipt numbers the logs of that run starting at this count.
      infos[i].logs.map (·.log) = run.out.logs.toList ∧
      infos[i].logs.map (·.logIndex) =
        (List.range run.out.logs.toList.length).map (record.logsBefore i + ·) := by
  obtain ⟨-, result, hrun, hreceipts, -⟩ := hfollows
  obtain ⟨hashes, hHashes, hBody, -⟩ := runBody_eq_ok.mp hrun
  obtain ⟨_, body, txs, hdao, hsys, htxs, hrec⟩ := applyBody_receipts hBody
  have hstart : bodyStart chain record.block =
      .ok (blockEnvironment chain.config hashes record.block.header, body) := by
    simp only [bodyStart, hHashes, hdao, hsys, bind, Except.bind, Except.mapError, pure,
      Except.pure]
  obtain ⟨hlen, hat⟩ := traceBlockWith_eq_ok htraces
  obtain ⟨-, -, hall⟩ := BlockRecord.receiptInfos_eq_ok hinfos
  have hlt : i < record.block.transactions.length := hlen ▸ hi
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
    have hi' := hat i hi
    simp only [traceTransactionAtWith, List.getElem?_eq_getElem hlt, hstart, hb, bind,
      Except.bind, Functor.map, Except.map] at hi'
    split at hi' <;> simp_all
  obtain ⟨run, rfl⟩ := applyTransaction_steps hn
  have hblen : before.receipts.length = i := by
    rw [applyTransactions_receipts_length hb, List.length_take]
    omega
  -- The receipts of the record are those of the body: those before, the transaction's, the rest.
  obtain ⟨rest, hrest⟩ := hpre
  rw [← hreceipts, hrec, ← hrest] at hall
  obtain ⟨tx', receipt, -, hrc, hri⟩ := hall i hinfo
  rw [List.append_assoc, List.getElem?_append_right (by omega), hblen, Nat.sub_self] at hrc
  simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some,
    Option.some.injEq] at hrc
  subst hrc
  -- The logs of the receipts before the transaction are the logs of the body before it.
  have hfirst : record.logsBefore i = before.logs.length := by
    rw [BlockRecord.logsBefore, ← hreceipts, hrec, ← hrest, List.append_assoc,
      List.take_append_of_le_length (by omega), ← hblen, List.take_length,
      ← applyTransactions_logs hb, List.length_flatMap]
  obtain ⟨-, -, -, -, -, hlogs, hindices, -⟩ := BlockRecord.receiptInfo_eq_ok hri
  dsimp only [makeReceipt] at hlogs hindices
  exact ⟨_, _, _, run, hn, htrace, hfirst, hlogs, hindices⟩

/-- The complete frame tree of a transaction reports the logs of the run that entered the body. -/
private theorem orderedLogsMatch_of_run {fork : Fork} {config : CallTracerConfig}
    {env : BlockEnvironment fork} {index : Nat} {before : BodyOutput fork} {tx : Transaction}
    {frame : CallFrame}
    -- The tracer collects all logs and all children before Glamsterdam.
    (full : TracesAllLogs config fork)
    -- The transaction enters the body.
    (run : ApplyTransactionRun env index before tx {})
    -- The tracer runs it after the same prefix.
    (htrace : callTraceTransaction config env index before tx = .ok frame) :
    -- Interleaving the tree gives the logs of this transaction at their block indices.
    OrderedLogsMatch frame.logs frame.calls before.logs.length run.out.logs := by
  have same := callTraceRun_output config before.logs.length env before.block run.included tx
  rw [run.outOk] at same
  obtain ⟨⟨output, tracer⟩, hr, eq⟩ := map_ok_iff.mp same
  dsimp only at eq
  subst output
  have result := callTraceRun_fits config hr
  have inc := run.includedOk
  dsimp only at inc
  simp only [callTraceTransaction, inc, hr, bind, Except.bind, Except.mapError, pure,
    Except.pure] at htrace
  split at htrace
  · cases htrace
  cases htrace
  unfold OrderedLogsMatch
  rw [← CallFrame.logPositionsOrdered_iff, ← CallFrame.orderedLogs_eq]
  cases failed : run.out.error with
  | some e =>
    -- A failed root drops even the logs of its successful children.
    simp only [OutputFits, failed, Option.isSome_some, ↓reduceIte] at result
    simp [CallTracer.ofTransaction, CallTracer.rootFrame, failed, result,
      CallFrame.logPositionsOrdered_dropLogs, CallFrame.orderedLogs_dropLogs]
  | none =>
    simp only [OutputFits, failed, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at result
    obtain ⟨o, stack, first, -, order⟩ := result
    rw [CallFrame.logPositionsOrdered_iff, CallFrame.orderedLogs_eq]
    simpa only [CallTracer.ofTransaction, CallTracer.rootFrame, failed, stack,
      List.getLast?_singleton, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      OpenFrame.OrderedLogsMatch, OrderedLogsMatch, first] using order full

/-- Before Glamsterdam, a [call trace][schema] with logs and all frames gives the receipt logs.

Interleaving each root's logs with its children by position recovers them in order.

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/call-tracer.yaml#L123-L186 -/
theorem callTraceBlock_orderedLogs {config : CallTracerConfig} {chainConfig : ChainConfig}
    {chain : BlockChain} {checkSeal : Bool} {record : BlockRecord} {traces : List CallFrame}
    {infos : List ReceiptInfo}
    -- The block precedes the transfer logs of EIP-7708.
    (preGlamsterdam : record.fork < .glamsterdam)
    -- The trace includes logs and every child frame.
    (withLogs : config.withLog = true) (allFrames : config.onlyTopCall = false)
    -- The receipts come from the execution of this block on the chain.
    (hfollows : ChainView.Follows chain checkSeal record)
    -- Tracing the block succeeds.
    (htraces : callTraceBlock config chain record.block = .ok traces)
    -- Reading the receipt objects succeeds.
    (hinfos : record.receiptInfos chainConfig = .ok infos) :
    -- There is one root per receipt.
    traces.length = infos.length ∧
    -- Pair each root with its receipt in transaction order.
    ∀ i (hi : i < traces.length) (hj : i < infos.length),
      -- In each frame the positions are nondecreasing and within its child count.
      traces[i].LogPositionsOrdered ∧
      -- The interleaving gives the full contents of the receipt logs.
      traces[i].orderedLogs.map CallLog.toLog = infos[i].logs.map (·.log) ∧
      -- Their indices are the block indices in the same order.
      traces[i].orderedLogs.map (·.index) = infos[i].logs.map (·.logIndex) := by
  obtain ⟨len, htxs, -⟩ := BlockRecord.receiptInfos_eq_ok hinfos
  refine ⟨(traceBlockWith_eq_ok htraces).1.trans (htxs.trans len.symm), ?_⟩
  intro i hi hj
  obtain ⟨_, _, _, run, -, trace, first, contents, indices⟩ :=
    callTraceBlock_log_run hfollows htraces hinfos hi hj
  have reported := orderedLogsMatch_of_run ⟨preGlamsterdam, withLogs, allFrames⟩ run trace
  rw [CallFrame.logPositionsOrdered_iff, CallFrame.orderedLogs_eq, contents, indices, first,
    Array.length_toList, ← List.range'_eq_map_range]
  exact reported

/-- Each log of the call trace of a block has the index of the same log in the receipt objects.

The receipt object of the transaction holds that log past the logs of the receipts before it.

The [call tracer schema][src] says of the index of a log:

"MUST equal the logIndex of the same log in the transaction receipt".

This theorem proves it for a block whose receipts come from the run of its body.

[src]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/call-tracer.yaml#L181-L182 -/
theorem callTraceBlock_logIndex (config : CallTracerConfig) (chainConfig : ChainConfig)
    {chain : BlockChain} {checkSeal : Bool} {record : BlockRecord} {traces : List CallFrame}
    {infos : List ReceiptInfo}
    -- The record follows `chain`: its receipts come from the run of its body there.
    (hfollows : ChainView.Follows chain checkSeal record)
    -- The call trace of the block of the record on `chain` gives the frames `traces`.
    (htraces : callTraceBlock config chain record.block = .ok traces)
    -- The receipt objects of the record are `infos`.
    (hinfos : record.receiptInfos chainConfig = .ok infos)
    -- Take the frame of the transaction at `i`, and a log that it or a frame below it reports.
    {i : Nat} (hi : i < traces.length) {log : CallLog} (hlog : log ∈ traces[i].allLogs) :
    -- The receipt object at `i` is `info`.
    ∃ info, infos[i]? = some info ∧
      -- The index of the log is at least the number of logs in the receipts before `i`.
      record.logsBefore i ≤ log.index ∧
      -- The logs of `info`, past those receipts, hold a log object `l` at the index of the log.
      ∃ l, info.logs[log.index - record.logsBefore i]? = some l ∧ l.logIndex = log.index ∧
      -- The log object has the account, the topics and the data of the log.
      l.log.address = log.address ∧ l.log.topics = log.topics ∧ l.log.data = log.data := by
  obtain ⟨len, htxs, -⟩ := BlockRecord.receiptInfos_eq_ok hinfos
  have hinfo : i < infos.length := by
    rw [len, ← htxs, ← (traceBlockWith_eq_ok htraces).1]
    exact hi
  obtain ⟨_, before, _, run, hn, htrace, hfirst, hlogs, hindices⟩ :=
    callTraceBlock_log_run hfollows htraces hinfos hi hinfo
  obtain ⟨le, l, hl, address, topics, data⟩ :=
    callTraceTransaction_log_index config _ hn htrace hlog
  rw [List.getElem?_append_right le] at hl
  rw [hfirst] at hindices
  -- The log object at the position of the log in the receipt holds it, at its index.
  have hk := (List.getElem?_eq_some_iff.mp hl).1
  have hpos : log.index - before.logs.length < infos[i].logs.length := by
    have hsame := congrArg List.length hlogs
    rw [List.length_map] at hsame
    omega
  rw [hfirst]
  refine ⟨infos[i], List.getElem?_eq_getElem hinfo, le, infos[i].logs[_],
    List.getElem?_eq_getElem hpos, ?_⟩
  have hlog' := congrArg (·[log.index - before.logs.length]?) hlogs
  have hindex := congrArg (·[log.index - before.logs.length]?) hindices
  simp only [List.getElem?_map, List.getElem?_eq_getElem hpos, Option.map_some] at hlog' hindex
  rw [hl, Option.some.injEq] at hlog'
  rw [List.getElem?_range (by simpa using hk), Option.map_some, Option.some.injEq] at hindex
  refine ⟨by omega, ?_, ?_, ?_⟩ <;> rw [hlog'] <;> assumption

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
