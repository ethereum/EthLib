module

public import EthLib.Execution.Rpc.Trace

/-!
# `Execution.Rpc.CallTracer`

The call trace of a transaction: a tree with a frame for each call, creation and SELFDESTRUCT.

The call tracer is an observer of the one interpreter, as the opcode logger is.

It opens a frame at each step that starts a message, and closes it at the end of that message.

A call or a creation that starts no message, and a SELFDESTRUCT, give a frame from their step.

Where the source leaves a choice open, the docs of each field say what this specification picks.

Source: [`call-tracer.yaml`][schema], at commit `074c220` of execution-apis.

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/call-tracer.yaml
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState MAX_NONCE)
open EthLib.Execution.Transactions

/-- The type of a call trace frame.

SENDALL shares its type with SELFDESTRUCT. -/
inductive FrameKind where
  | call
  | callcode
  | delegatecall
  | staticcall
  | create
  | create2
  | selfdestruct
  deriving DecidableEq, Repr

/-- The type of the frame that the opcode `op` makes, or none for an opcode that makes none. -/
def FrameKind.ofOp : Option Op → Option FrameKind
  | some .call => some .call
  | some .callcode => some .callcode
  | some .delegatecall => some .delegatecall
  | some .staticcall => some .staticcall
  | some .create => some .create
  | some .create2 => some .create2
  | some .selfdestruct => some .selfdestruct
  | _ => none

/-- Why a frame failed. -/
inductive FrameError where
  /-- The frame halted: a revert, or an exceptional halt with its error. -/
  | halt (e : EvmError)
  /-- The caller lacked the value, so the message did not start. -/
  | insufficientBalance
  /-- The message would be deeper than 1024 frames, so it did not start. -/
  | depth
  /-- The creator held the greatest nonce of EIP-2681, so the creation did not start. -/
  | nonceOverflow

/-- A log that a frame wrote, as the call tracer reports it. -/
structure CallLog where
  /-- The account whose code wrote the log. -/
  address : Address
  /-- The topics of the log. -/
  topics : List Hash32
  /-- The data of the log. -/
  data : ByteArray
  /-- The number of frames that the frame had made when it wrote the log. -/
  position : Nat
  /-- The index of the log in its block, as its receipt gives it.

  For a call outside a block, the first log of the call has index 0.

  The transfer logs of EIP-7708 count, as in the receipt. -/
  index : Nat

/-- A frame of the call trace. -/
structure CallFrame where
  /-- The opcode that made the frame: CALL or CREATE for the frame of the transaction. -/
  kind : FrameKind
  /-- The account that the frame runs for: the current account of the frame that made it. -/
  sender : Address
  /-- The account called, the new account, or the beneficiary of SELFDESTRUCT.

  It is none for a creation that failed, which made no account. -/
  to : Option Address
  /-- The value of the frame, none for STATICCALL.

  DELEGATECALL gives the value of the frame that makes it. -/
  value : Option U256
  /-- The gas that the frame has.

  It is the gas limit for the frame of the transaction, and 0 for SELFDESTRUCT.

  From Glamsterdam, it is the execution gas, without the reservoir of state gas. -/
  gas : Nat
  /-- The gas that the frame used.

  It is the gas used of the receipt for the frame of the transaction, and 0 for SELFDESTRUCT.

  A frame that did not start uses none, and a frame that halts exceptionally uses all its gas. -/
  gasUsed : Nat
  /-- The call data, or the init code of a creation. -/
  input : ByteArray
  /-- The output of the frame, the code of a new account, or the data of a revert. -/
  output : ByteArray
  /-- Why the frame failed, or none. -/
  error : Option FrameError
  /-- The logs that LOG0 to LOG4 of the frame wrote, oldest first.

  From Glamsterdam, the transfer logs of EIP-7708 are in no frame, EthLib's choice. -/
  logs : List CallLog
  /-- The frames that the frame made, oldest first. -/
  calls : List CallFrame

/-- The options of the call tracer. -/
structure CallTracerConfig where
  /-- Report the frame of the transaction alone. -/
  onlyTopCall : Bool := false
  /-- Report the logs of each frame. -/
  withLog : Bool := false

/-- The frame with none of its logs, nor any log of its frames.

A frame that failed has no logs, since they never take effect, and neither have its frames. -/
def CallFrame.dropLogs (frame : CallFrame) : CallFrame :=
  { frame with logs := [], calls := frame.calls.attach.map fun ⟨child, _⟩ => child.dropLogs }
termination_by sizeOf frame
decreasing_by
  have := List.sizeOf_lt_of_mem ‹child ∈ frame.calls›
  cases frame
  simp_all only [CallFrame.mk.sizeOf_spec]
  omega

/-- A frame that runs, whose end is not yet known. -/
structure OpenFrame where
  /-- The frame so far: its logs and its frames are newest first. -/
  frame : CallFrame
  /-- The index in the block of the first log of the substate of the frame. -/
  firstLogIndex : Nat

/-- The state of the call tracer during a run. -/
structure CallTracer where
  /-- The frames that run, innermost first: the frame of the transaction comes last. -/
  stack : List OpenFrame

/-- The call tracer at the start of a transaction whose first log has index `firstLogIndex`.

The frame of the transaction gets its header once the run ends. -/
def CallTracer.start (firstLogIndex : Nat) : CallTracer :=
  { stack :=
      [{ frame :=
           { kind := .call
             sender := 0
             to := none
             value := none
             gas := 0
             gasUsed := 0
             input := .empty
             output := .empty
             error := none
             logs := []
             calls := [] }
         firstLogIndex }] }

/-- The tracer once the innermost frame has a new frame or a new log. -/
def CallTracer.update (f : OpenFrame → OpenFrame) (t : CallTracer) : CallTracer :=
  match t.stack with
  | top :: rest => { stack := f top :: rest }
  | [] => t

/-- The innermost frame with one more frame, which comes last. -/
def OpenFrame.addCall (child : CallFrame) (o : OpenFrame) : OpenFrame :=
  { o with frame := { o.frame with calls := child :: o.frame.calls } }

/-- The frame of a call of `evm` that starts no message, with the error that stopped it.

The call takes back its grant, which is the gas of the frame, and uses none. -/
def skippedCallFrame {fork : Fork} {Meter : Type} [GasMeter Meter] (kind : CallKind)
    (frameKind : FrameKind) (evm after : Evm fork Meter) : Option CallFrame := do
  let (call, _) ← (popCallOperands kind evm).toOption
  -- The call stops when the current account lacks the value, then when it is too deep.
  let error :=
    if (evm.state.getAccount evm.message.currentTarget).balance < call.value then
      FrameError.insufficientBalance
    else .depth
  return { kind := frameKind, sender := evm.message.currentTarget, to := some call.address
           value := match kind with
             | .call | .callcode => some call.value
             | .delegatecall => some evm.message.value
             | .staticcall => none
           gas := returnedCallGas evm, gasUsed := 0
           input := memoryReadBytes after.memory call.inputStart.toNat call.inputSize.toNat
           output := .empty, error := some error, logs := [], calls := [] }

/-- The frame of a creation of `evm` that starts no message, or none when there is no frame.

An address that collides burns the gas of the message, which the frame uses.

A check of the balance, the nonce or the depth that stops it leaves it no gas used.

From Glamsterdam, such a creation has no frame, as the source says of EIP-8037. -/
def skippedCreateFrame {fork : Fork} {Meter : Type} [GasMeter Meter] (frameKind : FrameKind)
    (evm after : Evm fork Meter) : Option CallFrame := do
  -- The value, the start and the size of the init code: `mu_s[0]`, `mu_s[1]` and `mu_s[2]`.
  let value :: start :: size :: _ := evm.stack.val | none
  let sender := evm.message.currentTarget
  let input := memoryReadBytes after.memory start.toNat size.toNat
  let frame : CallFrame :=
    { kind := frameKind, sender, to := none, value := some value, gas := 0, gasUsed := 0
      input, output := .empty, error := none, logs := [], calls := [] }
  match (stepWithCharges fork evm).2 with
  -- EIP-684: a collision burns the gas of the message, as an init code that halts at once.
  --
  -- That gas can be 0, when the creation leaves no gas to pass on.
  --
  -- The error names the address that collides, as the error of a creation transaction does.
  | some (.collision address burned) =>
    return { frame with gas := burned, gasUsed := burned
                        error := some (.halt (.addressCollision address)) }
  | _ =>
    if fork ≥ .glamsterdam then none
    else
      let account := evm.state.getAccount sender
      -- The checks of the balance, the nonce and the depth, in the order of the step.
      let error ←
        if account.balance < value then some FrameError.insufficientBalance
        else if account.nonce = MAX_NONCE then some .nonceOverflow
        else if evm.message.depth + 1 > STACK_DEPTH_LIMIT then some .depth
        else none
      -- The frame has the gas that the message would have had, all but one 64th of the gas left.
      return { frame with gas := createMessageGas fork (GasMeter.gasLeft after.gas)
                          error := some error }

/-- The frame of SELFDESTRUCT in `evm`: the balance of the current account goes to the beneficiary.

Its gas and its gas used are 0, since the step charges its cost to its own frame. -/
def selfdestructFrame {fork : Fork} {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) :
    Option CallFrame := do
  -- The beneficiary is `mu_s[0] mod 2^160`.
  let word :: _ := evm.stack.val | none
  let sender := evm.message.currentTarget
  return { kind := .selfdestruct, sender, to := some (toAddressMasked word)
           value := some (evm.state.getAccount sender).balance, gas := 0, gasUsed := 0
           input := .empty, output := .empty, error := none, logs := [], calls := [] }

/-- The frame that a step of `evm` that gives `after` makes without a message, or none. -/
def stepFrame {fork : Fork} {Meter : Type} [GasMeter Meter] (evm after : Evm fork Meter) :
    Option CallFrame :=
  match FrameKind.ofOp (stepOp evm) with
  | some .call => skippedCallFrame .call .call evm after
  | some .callcode => skippedCallFrame .callcode .callcode evm after
  | some .delegatecall => skippedCallFrame .delegatecall .delegatecall evm after
  | some .staticcall => skippedCallFrame .staticcall .staticcall evm after
  | some .create => skippedCreateFrame .create evm after
  | some .create2 => skippedCreateFrame .create2 evm after
  | some .selfdestruct => selfdestructFrame evm
  | none => none

/-- The frame that the step of `evm` opens for its message `message`, sent from `caller`. -/
def openedFrame {fork : Fork} {Meter : Type} [GasMeter Meter] (kind : FrameKind)
    (evm caller : Evm fork Meter) (message : Message fork) (firstLogIndex : Nat) : OpenFrame :=
  let creates := kind = .create ∨ kind = .create2
  -- The account called is `mu_s[1] mod 2^160`, which DELEGATECALL and CALLCODE run the code of.
  let to := if creates then none else evm.stack.val[1]?.map toAddressMasked
  { frame :=
      { kind, sender := evm.message.currentTarget, to
        value := if kind = .staticcall then none else some message.value
        gas := message.gas, gasUsed := 0
        input := if creates then message.code else message.calldata
        output := .empty, error := none, logs := [], calls := [] }
    -- The logs of the message follow those that its caller holds when the message starts.
    firstLogIndex := firstLogIndex + caller.substate.logs.size }

/-- The output of a frame that ended with `error`: none after a halt other than a revert.

Before Byzantium, a creation that cannot pay for its code keeps the output of its init code. -/
def haltedOutput (error : Option FrameError) (output : ByteArray) : ByteArray :=
  match error with
  | none | some (.halt .revert) => output
  | some _ => .empty

/-- The frame `o` once its message ends with the frame `child`. -/
def OpenFrame.close {fork : Fork} {Meter : Type} [GasMeter Meter] (o : OpenFrame)
    (child : Evm fork Meter) : CallFrame :=
  let frame := o.frame
  let error := child.error.map .halt
  let closed : CallFrame :=
    { frame with
      -- A creation that succeeds names the new account.
      to := if frame.kind = .create ∨ frame.kind = .create2 then
          if error.isNone then some child.message.currentTarget else none
        else frame.to
      gasUsed := frame.gas - GasMeter.gasLeft child.gas
      output := haltedOutput error child.output
      error
      logs := frame.logs.reverse
      calls := frame.calls.reverse }
  -- The logs of a frame that failed never take effect, nor do those of its frames.
  if error.isSome then closed.dropLogs else closed

/-- The tracer after it sees an event of a run at `fork`. -/
def CallTracer.record (config : CallTracerConfig) {fork : Fork} {Meter : Type} [GasMeter Meter] :
    RunEvent fork Meter → CallTracer → CallTracer
  -- A step that starts a message opens a frame, unless only the frame of the transaction counts.
  | .step evm (.ok (.child caller message _)), t =>
    match FrameKind.ofOp (stepOp evm), t.stack with
    | some kind, top :: _ =>
      if config.onlyTopCall then t
      else { stack := openedFrame kind evm caller message top.firstLogIndex :: t.stack }
    | _, _ => t
  | .step evm (.ok (.next after)), t =>
    -- A step that halts its frame makes no frame and writes no log.
    if after.error.isSome then t
    else
      match stepOp evm with
      -- LOG0 to LOG4 add the log to the frame, with the number of frames it has made so far.
      | some (.log _) =>
        if !config.withLog || (config.onlyTopCall && evm.message.depth ≠ 0) then t
        else
          match after.substate.logs[evm.substate.logs.size]? with
          | some log => t.update fun o =>
            { o with frame := { o.frame with logs :=
              { address := log.address, topics := log.topics, data := log.data
                position := o.frame.calls.length
                -- Its index in the block, after the logs that its substate held before it.
                index := o.firstLogIndex + evm.substate.logs.size } :: o.frame.logs } }
          | none => t
      -- A call or a creation that starts no message, or SELFDESTRUCT, makes a frame at once.
      | _ =>
        if config.onlyTopCall then t
        else match stepFrame evm after with
          | some frame => t.update (OpenFrame.addCall frame)
          | none => t
  | .step _ _, t => t
  -- The end of a message closes the innermost frame, which joins the frames of its caller.
  | .ended child, t =>
    if config.onlyTopCall then t
    else
      match t.stack with
      | top :: caller :: rest => { stack := caller.addCall (top.close child) :: rest }
      | _ => t

/-- The frame of a transaction or a call, from the tracer at the end of its run.

The run gives its error, its output and its gas used; `to` is the account called or created. -/
def CallTracer.rootFrame (t : CallTracer) (kind : FrameKind) (sender : Address)
    (to : Option Address) (value : U256) (gas gasUsed : Nat) (input output : ByteArray)
    (error : Option EvmError) : CallFrame :=
  let (logs, calls) := match t.stack.getLast? with
    | some o => (o.frame.logs.reverse, o.frame.calls.reverse)
    | none => ([], [])
  let frame : CallFrame :=
    { kind, sender, to := if kind = .create ∧ error.isSome then none else to
      value := some value, gas, gasUsed, input, output := haltedOutput (error.map .halt) output
      error := error.map .halt, logs, calls }
  -- A transaction that fails writes no log.
  if error.isSome then frame.dropLogs else frame

/-- The call trace of a transaction of `sender` to `target`, from its output and the tracer. -/
def CallTracer.ofTransaction (t : CallTracer) (sender target : Address) (tx : Transaction)
    (output : TransactionOutput) : CallFrame :=
  t.rootFrame (if tx.to.isNone then .create else .call) sender (some target) tx.value tx.gas.toNat
    output.gasUsed tx.data output.messageOutput output.error

/-- Run a transaction on the block state `block` at `fork`, with the call tracer.

Its first log has index `firstLogIndex` in its block.

It gives what the run gives, and the tracer at its end. -/
def callTraceRun {fork : Fork} (config : CallTracerConfig) (firstLogIndex : Nat)
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction) :
    Except EvmError (TransactionOutput × CallTracer) :=
  (processTransactionWith (M := StateT CallTracer (Except EvmError))
    (fun event => modify (CallTracer.record config event)) env block included tx).run
    (CallTracer.start firstLogIndex)

/-- The call trace of `tx`, the `index`-th transaction of its block, after the body so far.

It runs the transaction as the body of the block does. -/
def callTraceTransaction {fork : Fork} (config : CallTracerConfig) (env : BlockEnvironment fork)
    (index : Nat) (before : BodyOutput fork) (tx : Transaction) : Except BlockError CallFrame := do
  -- The checks of inclusion that the body runs, then the run with the tracer.
  let included ← (checkInclusion env.chainId env before.gas (.ofBlock before.block) tx).mapError
    (.invalidTransaction index)
  -- The first log of the transaction follows the logs of the transactions before it.
  let (output, tracer) ←
    (callTraceRun config before.logs.length env before.block included tx).mapError .aborted
  -- The target of the message: the account called, or the address of the new account.
  let state := State.TransactionState.ofBlock before.block
  let target ←
    (messageTarget included.sender (state.getAccount included.sender).nonce.toNat tx).mapError
      .aborted
  return tracer.ofTransaction included.sender target tx output

/-- The call traces of the transactions of `block` on `chain`, in order. -/
def callTraceBlock (config : CallTracerConfig) (chain : BlockChain) {fork : Fork}
    (block : Block fork Transaction) : Except BlockError (List CallFrame) :=
  traceBlockWith chain block (callTraceTransaction config)

/-- The call trace of the transaction at `index` of `block` on `chain`, or none past the last one.
-/
def callTraceTransactionAt (config : CallTracerConfig) (chain : BlockChain) {fork : Fork}
    (block : Block fork Transaction) (index : Nat) : Except BlockError (Option CallFrame) :=
  traceTransactionAtWith chain block index (callTraceTransaction config)

end EthLib.Execution.Rpc
