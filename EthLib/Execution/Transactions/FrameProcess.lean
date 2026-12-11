module

public import EthLib.Execution.Evm.FrameApproval
public import EthLib.Execution.Evm.Machine.FrameGas
public import EthLib.Execution.Transactions.FrameFees
public import EthLib.Execution.Transactions.FrameValidity
public import EthLib.Execution.Transactions.Process

/-!
# `Transactions.FrameProcess`

The frames of a frame transaction, run in order, and the settlement of its gas.

[EIP-8141][eip-8141] gives the frame loop, the atomic batches and the default code.

Its set-delegate operation gives a sender with no code an indicator of EIP-7851.

At the provisional fork, [EIP-7906][eip-7906] gives the trailing `ASSERT` frames.

Once the fees are paid, each account that SELFDESTRUCT marked in a kept frame is deleted.

That is the end of the transaction of [EIP-6780][eip-6780].

From Glamsterdam it loses its nonce, code and storage, and keeps its balance.

That is [EIP-8246][eip-8246].

The failure of one reverts the execution body.

A failed claim or `VERIFY` frame, a `SENDER` frame before approval, or no payer makes it invalid.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#behavior
[eip-7906]: https://github.com/ethereum/EIPs/blob/bdec619add117cc7d79d21a0d6551216016b4104/EIPS/eip-7906.md#the-assert-frame-mode
[eip-6780]: https://github.com/ethereum/EIPs/blob/3dd83967d8cda1310c450fd65c48c119ab2da323/EIPS/eip-6780.md#specification
[eip-8246]: https://github.com/ethereum/EIPs/blob/f1ade090fd315895461fc3e249cb1a675aeb55a9/EIPS/eip-8246.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Blocks (Log)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

/-- The entry point `0xaa`, the caller of `DEFAULT`, `VERIFY` and `ASSERT` frames. -/
def ENTRY_POINT : Address := toAddressMasked (BitVec.ofNat 256 0xaa)

/-! ## One frame -/

/-- What the frames that succeeded leave for the frames after them. -/
structure FrameJournal where
  /-- The addresses that stay warm. -/
  warmAddresses : Std.ExtTreeSet Address
  /-- The storage keys that stay warm, at each address. -/
  warmKeys : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)
  /-- The refund counter, summed over the frames that succeeded. -/
  refund : Int
  /-- The accounts that SELFDESTRUCT marked in the frames that succeeded and no rollback undid. -/
  marked : Std.ExtTreeSet Address

/-- The state of the frame loop between two frames. -/
structure FrameRun where
  /-- The state of the transaction. -/
  state : TransactionState
  /-- The approval context and the records of outstanding charges. -/
  st : FrameTxState
  /-- The receipt of each frame so far, in order. -/
  receipts : List FrameReceipt
  /-- What the frames that succeeded leave. -/
  journal : FrameJournal

/-- What one frame leaves: its receipt, then the loop state after it. -/
structure FrameOutcome where
  /-- The receipt of the frame. -/
  receipt : FrameReceipt
  /-- The refund counter of the frame, 0 unless it succeeded. -/
  refund : Int
  /-- The loop state after the frame, with the receipts as they were before it. -/
  run : FrameRun

/-- The receipt of a frame that failed: no logs and no state gas. -/
def failedReceipt (execution : Nat) : FrameReceipt :=
  ⟨.failure, ⟨execution, 0⟩, []⟩

/-- The receipt of a frame that never ran. -/
def skippedReceipt : FrameReceipt :=
  ⟨.skipped, ⟨0, 0⟩, []⟩

/-- A receipt as an unrolled batch or a reverted body leaves it: no logs and no state gas. -/
def FrameReceipt.unrolled (r : FrameReceipt) : FrameReceipt :=
  { r with gasUsed := { r.gasUsed with state := 0 }, logs := [] }

/-- What the default code of a `VERIFY` frame does: the approval it grants, or a failure. -/
def defaultVerifyCode (fork : Fork) (state : TransactionState) (view : FrameView) (pool : Nat)
    (st : FrameTxState) (frame : Frame) : ApprovalOutcome :=
  let env := view.env
  let target := env.tx.resolveTarget frame
  -- EIP-8141, Default code: the scope that the flags of the frame allow, which must not be empty.
  let scope := frame.flags.toNat % 4
  if scope = 0 then .refused
  -- The data of the frame must be empty.
  else if frame.data.size ≠ 0 then .refused
  -- The transaction must prove the claim of the target, left-padded, on the canonical hash.
  --
  -- The claim is that of the secp256k1 verifier, as `HASCLAIM` tests it.
  else if env.hasClaim SECP256K1_VERIFIER.toU256 target.toU256
      (U256.fromBeBytes env.signatureHash) then
    attemptApproval fork state view pool st scope
  else .refused

/-- The caller of a frame, which ORIGIN returns at every depth. -/
def frameOrigin (env : FrameTxEnv) (frame : Frame) : Address :=
  if frame.mode = .sender then env.tx.sender else ENTRY_POINT

/-- The addresses warm when a frame starts: the journal, the coinbase and the precompiles. -/
def frameWarm (fork : Fork) (blockEnv : BlockEnvironment fork) (run : FrameRun) :
    Std.ExtTreeSet Address :=
  (run.journal.warmAddresses.insert blockEnv.coinbase).insertMany (precompileAddresses fork)

/-- The call of the frame at `index` that runs code: its message and the substate it starts with.

The loop state `run` gives the receipts so far, the warm accesses and the approval context. -/
def frameCall (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address) (index : Nat) (frame : Frame)
    (run : FrameRun) : Message fork × Substate :=
  let tx := env.tx
  let target := tx.resolveTarget frame
  let origin := frameOrigin env frame
  let warm := frameWarm fork blockEnv run
  -- The execution gas left after the access to the target.
  let gas := frame.limits.execution.toNat - accountAccessCost fork (target ∉ warm)
  let txEnv : TransactionEnvironment fork :=
    { origin, gasPrice, blobVersionedHashes := fun _ => tx.blobVersionedHashes, precompiles,
      frame := some ⟨env, index, run.receipts⟩ }
  let message : Message fork :=
    { blockEnv, txEnv, caller := origin, target := some target, currentTarget := target, gas,
      reservoir := frame.limits.state.toNat, value := frame.value, data := frame.data,
      codeAddress := some target, code := .empty, depth := 0, shouldTransferValue := true,
      -- `VERIFY` and `ASSERT` frames run as a static call.
      isStatic := frame.mode = .verify ∨ frame.mode = .assert, disablePrecompiles := false }
  let substate : Substate :=
    { Substate.empty with
      accessedAddresses := warm.insert target, accessedStorageKeys := run.journal.warmKeys,
      frame := run.st }
  (message, substate)

/-- The access sets of a proof frame when it starts: the precompiles and the protocol verifiers. -/
def proofFrameWarm (fork : Fork) : Std.ExtTreeSet Address :=
  (∅ : Std.ExtTreeSet Address).insertMany (precompileAddresses fork ++ protocolVerifierAddresses)

/-- The message of the call to the contract verifier of the proof frame at `index`, with `code`.

It sends the claim `key ‖ msg ‖ proof` from the entry point, with no value, as a static call.

Its gas is the execution limit of the frame, less the access to the verifier. -/
def proofMessage (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address) (index : Nat) (frame : Frame)
    (run : FrameRun) (code : ByteArray) : Message fork :=
  let target := env.tx.resolveTarget frame
  -- EIP-8141, Proof Frames: the claim, with the canonical signature hash for a zero message.
  let (key, msg, proof) := frame.resolveClaim (U256.fromBeBytes env.signatureHash)
  -- The access to the verifier, against the own access sets of the frame.
  let gas := frame.limits.execution.toNat - accountAccessCost fork (target ∉ proofFrameWarm fork)
  -- A contract verifier runs in the pure context, on `key ‖ msg ‖ proof`, with no value.
  let txEnv : TransactionEnvironment fork :=
    { origin := ENTRY_POINT, gasPrice, blobVersionedHashes := fun _ => env.tx.blobVersionedHashes,
      precompiles, frame := some ⟨env, index, run.receipts⟩ }
  { blockEnv, txEnv, caller := ENTRY_POINT, target := some target, currentTarget := target, gas,
    reservoir := 0, value := 0,
    data := ⟨key.toBeBytes.toArray⟩ ++ ⟨msg.toBeBytes.toArray⟩ ++ proof,
    codeAddress := some target, code, depth := 0, shouldTransferValue := false,
    isStatic := true, disablePrecompiles := false }

/-- The substate of the call to the contract verifier of a proof frame.

Its accessed addresses are the own access sets of the frame and the verifier. -/
def proofSubstate (fork : Fork) (env : FrameTxEnv) (frame : Frame) (run : FrameRun) : Substate :=
  { Substate.empty with
    accessedAddresses := (proofFrameWarm fork).insert (env.tx.resolveTarget frame)
    frame := run.st }

/-- Whether the claim of the proof frame at `index` holds, and the state with its reads.

The frame uses its own access sets, so it warms nothing for the frames after it.

It changes no state: a contract verifier runs as a static call, and its accesses go. -/
def proveClaim (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address) (index : Nat) (frame : Frame)
    (run : FrameRun) : Except EvmError (Bool × TransactionState) := do
  let target := env.tx.resolveTarget frame
  let budget := frame.limits.execution.toNat
  -- EIP-8141, Proof Frames: the claim, with the canonical signature hash for a zero message.
  let (key, msg, proof) := frame.resolveClaim (U256.fromBeBytes env.signatureHash)
  let key := key.toBeBytes
  let msg := msg.toBeBytes
  -- The access to the verifier, against the own access sets of the frame, before anything else.
  --
  -- A frame that cannot pay it halts.
  let warm := proofFrameWarm fork
  let access := accountAccessCost fork (target ∉ warm)
  if budget < access then return (false, run.state)
  let gas := budget - access
  -- A protocol verifier evaluates the claim natively, and reads no state.
  if isProtocolVerifier fork target then
    return (proveWithProtocolVerifier blockEnv.verifiers target key msg proof gas, run.state)
  -- The frame reads its verifier, which EIP-7928 records.
  let state := run.state.recordAccountRead target
  -- A precompile, an account with no code and a delegated account are no verifiers.
  if target ∈ precompileAddresses fork then return (false, state)
  let account := state.getAccount target
  if account.codeHash = EMPTY_CODE_HASH then return (false, state)
  let code ← (state.getCode account.codeHash).mapError .state
  -- From Hegotá, an indicator of EIP-7851 is a delegation as well.
  if isDelegation fork code then return (false, state)
  -- A contract verifier runs on the claim, and the claim holds when the call succeeds.
  --
  -- What it returns does not matter.
  let ⟨evm, _⟩ ← processMessage (Meter := FrameGasMeter) fork
    (proofMessage fork blockEnv env gasPrice precompiles index frame run code) state
    (proofSubstate fork env frame run)
  -- The reads of the call stay, and nothing else does.
  return (evm.error.isNone, state.withReadsOf evm.state)

/-- What the set-delegate operation of the default code does. -/
inductive SetDelegateOutcome where
  /-- The data or the claim is wrong, so the frame reverts. -/
  | reverted
  /-- A pool cannot pay a charge, so the frame halts. -/
  | halted
  /-- A state write failed, which never occurs, since a write of code cannot fail. -/
  | aborted (error : StateError)
  /-- The indicator is written, with the execution gas left and the state gas left. -/
  | written (state : TransactionState) (gasLeft pool : Nat)

/-- Whether a frame runs the set-delegate operation of the default code, at a target `account`.

It is a `SENDER` frame to the sender, whose data starts with the selector.

The target runs the default code: it is no precompile and no protocol verifier, and has no code.

The check of Hegotá only mirrors the fork of the frame transaction, which starts there. -/
def runsSetDelegate (fork : Fork) (env : FrameTxEnv) (frame : Frame) (account : Account) : Bool :=
  let target := env.tx.resolveTarget frame
  -- Frame transactions, and the indicators of EIP-7851, start at Hegotá.
  decide (.hegota ≤ fork) &&
  -- EIP-8141, Behavior: the default code runs at an empty code hash, after the other targets.
  decide (target ∉ precompileAddresses fork) && !isProtocolVerifier fork target &&
    account.codeHash == EMPTY_CODE_HASH &&
    -- EIP-8141, Default code: a `SENDER` frame to the sender, with the selector.
    frame.mode == .sender && target == env.tx.sender &&
    decide (4 ≤ frame.data.size) && frame.data.extract 0 4 == SET_DELEGATE_SELECTOR

/-- The delegate that the data of a set-delegate frame names: the 20 bytes after the selector. -/
def setDelegateAddress (data : ByteArray) (h : data.size = SET_DELEGATE_DATA_LENGTH) : Address :=
  Vector.ofFn fun i : Fin 20 => data[4 + i.val]'(by rw [h, SET_DELEGATE_DATA_LENGTH]; omega)

/-- The set-delegate operation of the default code, once the frame has entered.

It gives the sender an indicator of EIP-7851, from `gasLeft` execution gas and `pool` state gas.

[EIP-8141][eip-8141] defines it.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#set-delegate-operation -/
def setDelegateOperation (fork : Fork) (state : TransactionState) (env : FrameTxEnv)
    (frame : Frame) (gasLeft pool : Nat) : SetDelegateOutcome :=
  let sender := env.tx.sender
  -- Step 1: the data is the selector and a delegate, which is not the zero address.
  if h : frame.data.size = SET_DELEGATE_DATA_LENGTH then
    let delegate := setDelegateAddress frame.data h
    if delegate = NULL_ADDRESS then .reverted
    -- Step 2: the transaction proves the claim of the sender, as `HASCLAIM` tests it.
    else if !env.hasClaim SECP256K1_VERIFIER.toU256 sender.toU256
        (U256.fromBeBytes env.signatureHash) then .reverted
    else
      -- Step 3: a new account when the sender does not exist, from the state gas.
      let newAccount := if state.isAccountAlive sender then 0 else NEW_ACCOUNT_STATE_GAS
      -- Step 4: the write from the execution gas, the indicator from the state gas.
      --
      -- A charge that its pool cannot pay halts.
      if pool < newAccount + AUTH_BASE_STATE_GAS ∨ gasLeft < SETSELFDELEGATE_WRITE_GAS then
        .halted
      -- Step 5: the code of the sender is the indicator of the delegate.
      else match state.setCode fork sender (ecdsaDisabledIndicator delegate) with
        | .error e => .aborted e
        | .ok state => .written state (gasLeft - SETSELFDELEGATE_WRITE_GAS)
            (pool - (newAccount + AUTH_BASE_STATE_GAS))
  else .reverted

/-- Run the frame at `index`, with execution gas `budget` and state gas `stateBudget`. -/
def executeFrame (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address) (index : Nat) (frame : Frame)
    (run : FrameRun) : Except EvmError FrameOutcome := do
  let tx := env.tx
  let target := tx.resolveTarget frame
  let budget := frame.limits.execution.toNat
  -- EIP-8141: a proof frame is charged its whole execution limit, and leaves only its reads.
  --
  -- A claim that fails makes the transaction invalid, so its receipt is never kept.
  if frame.mode = .proof then
    let (holds, state) ← proveClaim fork blockEnv env gasPrice precompiles index frame run
    let status := if holds then FrameStatus.success else .failure
    return ⟨⟨status, ⟨budget, 0⟩, []⟩, 0, { run with state }⟩
  let stateBudget := frame.limits.state.toNat
  let origin := frameOrigin env frame
  let view : FrameView := ⟨env, index, run.receipts⟩
  let warm := frameWarm fork blockEnv run
  -- EIP-8141, Behavior: the access to the resolved target, warm or cold, before anything else.
  let access := accountAccessCost fork (target ∉ warm)
  let failed := fun (execution : Nat) => FrameOutcome.mk (failedReceipt execution) 0 run
  if budget < access then return failed budget
  let warm := warm.insert target
  -- The frame reads its target.
  let state := run.state.recordAccountRead target
  let run := { run with state }
  let account := state.getAccount target
  -- A `VERIFY` frame whose target has no code runs the default code.
  --
  -- The target must be no precompile, and from Hegotá no protocol verifier, by EIP-8141.
  if frame.mode = .verify ∧ target ∉ precompileAddresses fork ∧
      !isProtocolVerifier fork target ∧ account.codeHash = EMPTY_CODE_HASH then
    match defaultVerifyCode fork state view stateBudget run.st frame with
    | .approved state pool st =>
      let receipt : FrameReceipt := ⟨.success, ⟨access, stateBudget - pool⟩, []⟩
      return ⟨receipt, 0, { run with
        state := state, st := st, journal := { run.journal with warmAddresses := warm } }⟩
    | .refused => return ⟨⟨.failure, ⟨access, 0⟩, []⟩, 0, run⟩
    -- A halted frame keeps the read of its target.
    | .halted => return ⟨failedReceipt budget, 0, run⟩
    | .aborted e => throw (.state e)
  -- A frame that sends value fails when its caller cannot pay it, keeping what it paid.
  let state := if frame.value ≠ 0 then state.recordAccountRead origin else state
  let run := { run with state }
  if frame.value ≠ 0 ∧ (state.getAccount origin).balance.toNat < frame.value.toNat then
    return ⟨⟨.failure, ⟨access, 0⟩, []⟩, 0, run⟩
  -- The message of the frame: a top-level call from the caller to the target.
  --
  -- The entry charges of the frame: a new account for its value, then the code and its delegate.
  let call := frameCall fork blockEnv env gasPrice precompiles index frame run
  match prepareFirstFrame (Meter := FrameGasMeter) blockEnv.chainId.toNat call.1 state call.2
      [] ((∅ : Std.ExtTreeSet Address).insert tx.sender) with
  | .error (e, read) =>
    if e.aborts then throw e
    -- A charge past either budget halts the frame, which consumes its execution budget.
    return ⟨failedReceipt budget, 0, { run with state := state.withReadsOf read }⟩
  | .ok first =>
    let ⟨evm, _⟩ ← processMessage fork first.message first.state first.substate first.meter
      first.held
    let used := budget - GasMeter.gasLeft evm.gas
    if evm.error.isNone then
      -- The default code of a `SENDER` frame to the sender may run the set-delegate operation.
      --
      -- It runs once the entry succeeds, as a call to empty code does.
      if runsSetDelegate fork env frame account then
        match setDelegateOperation fork (evm.state.writePendingCode fork) env frame
            (GasMeter.gasLeft evm.gas) (GasMeter.reservoir evm.gas) with
        -- A revert keeps the reads and the execution gas used, and nothing else.
        | .reverted => return ⟨⟨.failure, ⟨used, 0⟩, []⟩, 0,
            { run with state := evm.state.restoreTxState state }⟩
        -- A halt consumes the execution budget.
        | .halted => return ⟨failedReceipt budget, 0,
            { run with state := evm.state.restoreTxState state }⟩
        | .aborted e => throw (.state e)
        -- The frame ends successfully, with no logs.
        --
        -- The default code runs no instruction, so it marks no account and has no refund.
        | .written written gasLeft pool =>
          return ⟨⟨.success, ⟨budget - gasLeft, stateBudget - pool⟩, []⟩, 0, { run with
            state := written, st := evm.substate.frame,
            journal := { run.journal with
              warmAddresses := evm.substate.accessedAddresses,
              warmKeys := evm.substate.accessedStorageKeys } }⟩
      else
      -- A frame that succeeds keeps its logs, its refund, its approvals and its warm accesses.
      --
      -- It keeps the accounts that SELFDESTRUCT marked, which are deleted after the last frame.
      --
      -- It ends a top-level frame, so from Hegotá it writes the pending indicators, by EIP-7851.
      let receipt : FrameReceipt :=
        ⟨.success, ⟨used, stateBudget - GasMeter.reservoir evm.gas⟩, evm.substate.logs.toList⟩
      return ⟨receipt, evm.substate.refundCounter, { run with
        state := evm.state.writePendingCode fork, st := evm.substate.frame,
        journal := { run.journal with
          warmAddresses := evm.substate.accessedAddresses,
          warmKeys := evm.substate.accessedStorageKeys
          marked := run.journal.marked.insertMany evm.substate.accountsToDelete.toList } }⟩
    else
      -- A frame that fails keeps its reads and the execution gas it used, and nothing else.
      return ⟨⟨.failure, ⟨used, 0⟩, []⟩, 0, { run with state := evm.state }⟩

/-! ## The loop -/

/-- Why a frame transaction is invalid once its frames run. -/
inductive FrameExecError where
  /-- The transaction is invalid, for `reason`. -/
  | invalid (reason : FrameInvalidity)
  /-- A state read or write failed, a case that no valid chain reaches. -/
  | aborted (error : EvmError)
  deriving Repr

/-- A point that the loop can roll back to: the loop state at the start of a frame. -/
structure FrameCheckpoint where
  /-- The index of the first frame after the point. -/
  first : Nat
  /-- The loop state at the point. -/
  run : FrameRun

/-- The loop state rolled back to a checkpoint, with the frames since kept as unrolled receipts.

The writes of the frames since go, and their reads and created accounts stay. -/
def FrameRun.rollback (run : FrameRun) (point : FrameCheckpoint) : FrameRun :=
  -- EIP-8141: the receipts of the frames that ran keep their status and execution gas.
  --
  -- Their logs and their state gas go.
  { point.run with
    -- EIP-7928: the accesses of the frames that unroll stay in the block access list.
    state := run.state.restoreTxState point.run.state
    receipts := point.run.receipts ++ (run.receipts.drop point.first).map FrameReceipt.unrolled }

/-- The receipts with the refills of a frame taken off the receipts of the frames that paid. -/
def applyRefunds (receipts : List FrameReceipt) (refunds : Std.ExtTreeMap Nat Nat) :
    List FrameReceipt :=
  receipts.mapIdx fun i r =>
    { r with gasUsed := { r.gasUsed with state := r.gasUsed.state - refunds.getD i 0 } }

/-- The state of the loop across frames: the run, the open batch and the end of the prefix. -/
structure FrameLoop where
  /-- The loop state. -/
  run : FrameRun
  /-- The point before the open atomic batch, if one is open. -/
  batch : Option FrameCheckpoint
  /-- Whether the rest of the open batch is skipped, after a frame of it failed. -/
  skip : Bool
  /-- The point at the end of the validation prefix, once a frame set the payer. -/
  prefixEnd : Option FrameCheckpoint

/-- Run the frames from `index` on, after the loop state `loop`. -/
def runFrames (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address) :
    List Frame → (index : Nat) → FrameLoop → Except FrameExecError FrameRun
  | [], _, loop => .ok loop.run
  | frame :: rest, index, loop => do
    let batched := frame.flags.atomicBatch
    -- A frame with the atomic batch flag opens a batch, unless one is open.
    let loop := if batched ∧ loop.batch.isNone then
        { loop with batch := some ⟨index, loop.run⟩ } else loop
    -- A frame of a failed batch never runs.
    if loop.skip then
      let run := { loop.run with receipts := loop.run.receipts ++ [skippedReceipt] }
      let loop :=
        if batched then { loop with run } else { loop with run, batch := none, skip := false }
      return ← runFrames fork blockEnv env gasPrice precompiles rest (index + 1) loop
    -- A `SENDER` frame needs the approval of execution.
    if frame.mode = .sender ∧ !loop.run.st.senderApproved then
      throw (.invalid (.senderNotApproved index))
    -- The transient storage goes between frames.
    let run := { loop.run with state := { loop.run.state with transientStorage := ∅ } }
    let outcome ← (executeFrame fork blockEnv env gasPrice precompiles index frame run).mapError
      .aborted
    let receipt := outcome.receipt
    -- A proof frame whose claim fails makes the transaction invalid.
    if frame.mode = .proof ∧ receipt.status = .failure then throw (.invalid (.claimFailed index))
    -- A `VERIFY` frame that fails makes the transaction invalid.
    if frame.mode = .verify ∧ receipt.status = .failure then throw (.invalid (.verifyFailed index))
    -- The refills of this frame come off the receipts of the frames that paid them.
    let run := outcome.run
    let run := { run with
      receipts := applyRefunds run.receipts run.st.refunds ++ [receipt]
      st := { run.st with refunds := ∅ }
      journal := { run.journal with refund := run.journal.refund + outcome.refund } }
    -- EIP-7906: an `ASSERT` frame that fails reverts the body, and the rest is skipped.
    if frame.mode = .assert ∧ receipt.status = .failure then
      let run := match loop.prefixEnd with
        | some point => run.rollback point
        | none => run
      return { run with receipts := run.receipts ++ rest.map fun _ => skippedReceipt }
    -- A frame that fails in a batch unrolls it, and the rest of the batch is skipped.
    let ends := loop.batch.isSome ∧ !batched
    let loop := { loop with run }
    let loop :=
      match loop.batch with
      | some point =>
        if receipt.status = .failure then
          if ends then { loop with run := run.rollback point, batch := none }
          else { loop with run := run.rollback point, skip := true }
        else if ends then { loop with batch := none } else loop
      | none => loop
    -- The validation prefix ends with the first frame after which a payer is set.
    let loop := if loop.prefixEnd.isNone ∧ loop.run.st.payer.isSome then
        { loop with prefixEnd := some ⟨index + 1, loop.run⟩ } else loop
    runFrames fork blockEnv env gasPrice precompiles rest (index + 1) loop

/-! ## The transaction -/

/-- The frame loop before the first frame, from `state`: no batch, no skip and no prefix end.

The sender starts warm, and nothing else does. -/
def FrameLoop.start (tx : FrameTransaction) (state : TransactionState) : FrameLoop :=
  ⟨⟨state, {}, [], ⟨(∅ : Std.ExtTreeSet Address).insert tx.sender, ∅, 0, ∅⟩⟩, none, false, none⟩

/-- How a frame transaction settles its gas once its frames ran. -/
structure FrameSettlement where
  /-- The gas that the payer pays for: its execution gas, held to the floor, plus its state gas. -/
  gasUsed : Nat
  /-- The execution gas that the block counts, before the refund, held to the floor. -/
  executionGas : Nat
  /-- The state gas that the block counts: the state gas of the receipts. -/
  stateGas : Nat
  deriving DecidableEq, Repr

/-- The settlement from the anchor, the floor, the gas left unused, the refund and the state gas. -/
def settleFrameGas (standardGasLimit calldataFloor unused refund stateGas : Nat) :
    FrameSettlement :=
  -- EIP-8141, Gas Accounting: the gas used before the refund.
  let before := standardGasLimit - unused
  -- The refund, capped at a fifth of that, by EIP-3529.
  let applied := min refund (before / 5)
  -- The payer pays the execution gas after the refund, held to the floor, plus the state gas.
  let execution := max ((before - applied : Int) - stateGas) calldataFloor
  -- The block counts the execution gas before the refund, held to the floor, by EIP-7778.
  { gasUsed := execution.toNat + stateGas
    executionGas := max (before - stateGas) calldataFloor
    stateGas }

/-- What a frame transaction leaves once it has run. -/
structure FrameTxOutput where
  /-- The state of the transaction once it has run and paid. -/
  state : TransactionState
  /-- The account that paid. -/
  payer : Address
  /-- The receipt of each frame. -/
  receipts : List FrameReceipt
  /-- The settlement of its gas. -/
  settlement : FrameSettlement
  /-- The logs of its frames, in order. -/
  logs : List Log

/-- Run the frames of a validated frame transaction, then settle its gas and pay its fees.

Then the accounts that SELFDESTRUCT marked in the frames that it keeps are deleted.

From Glamsterdam, each one keeps its balance, by EIP-8246.

The block gives the base fee and the blob base fee. -/
def processFrameTransaction (fork : Fork) (blockEnv : BlockEnvironment fork)
    (validation : FrameValidation) (env : FrameTxEnv) (fees : FrameFees) (baseFee blobBaseFee : Nat)
    (state : TransactionState) (precompiles : Address → Option Address := some) :
    Except FrameExecError FrameTxOutput := do
  let tx := env.tx
  let run ← runFrames fork blockEnv env fees.gasPrice precompiles tx.frames 0 (.start tx state)
  -- No payer at the end makes the transaction invalid.
  let some payer := run.st.payer | throw (.invalid .noPayer)
  -- The gas of each frame that its receipt does not use counts as unused.
  let pairs := tx.frames.zip run.receipts
  let unused := (pairs.map fun (f, r) =>
    (f.limits.execution.toNat - r.gasUsed.execution) + (f.limits.state.toNat - r.gasUsed.state)).sum
  let stateGas := (run.receipts.map (·.gasUsed.state)).sum
  -- The refund counter never goes below zero across frames that succeeded.
  let settlement := settleFrameGas env.standardGasLimit validation.intrinsic.calldataFloor unused
    run.journal.refund.toNat stateGas
  -- The base fees burn, the coinbase gets the tip, and the payer the rest of the escrow.
  let split := frameDisbursement tx env.maxCost settlement.gasUsed baseFee blobBaseFee
  let state ← (run.state.createEther fork payer (BitVec.ofNat 256 split.payerRefund)).mapError
    (.aborted ∘ .state)
  let state ← (state.createEther fork blockEnv.coinbase
    (BitVec.ofNat 256 split.priorityFee)).mapError (.aborted ∘ .state)
  -- Then, after the fees, the accounts that SELFDESTRUCT marked are deleted.
  --
  -- That is the end of the transaction of EIP-6780, as for any transaction.
  let state ← (deleteMarkedAccounts fork state run.journal.marked).mapError (.aborted ∘ .state)
  return ⟨state, payer, run.receipts, settlement, (run.receipts.map (·.logs)).flatten⟩

end EthLib.Execution.Transactions
