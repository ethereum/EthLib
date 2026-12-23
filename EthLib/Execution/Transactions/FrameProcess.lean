module

public import EthLib.Execution.Evm.FrameApproval
public import EthLib.Execution.Evm.Machine.FrameGas
public import EthLib.Execution.Transactions.FrameFees
public import EthLib.Execution.Transactions.FrameKey
public import EthLib.Execution.Transactions.FrameValidity
public import EthLib.Execution.Transactions.Process
public import EthLib.Execution.Transactions.SetKey

/-!
# `Transactions.FrameProcess`

The frames of a frame transaction, run in order, and the settlement of its gas.

[EIP-8141][eip-8141] gives the frame loop, the atomic batches and the default code.

Set-delegate installs a wallet for a sender without code or replaces a keyed account's indicator.

A failed claim or `VERIFY` frame, a `SENDER` frame before approval, or no payer makes it invalid.

SENDALL marks no account for deletion, by [EIP-4758][sendall].

Its proof frames send the resolved claim and the proof, by [EIP-8141][claims].

[eip-8141]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#behavior
[sendall]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-4758.md#specification
[claims]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#proof-frames
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Blocks (Log)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

/-- The entry point `0xaa`, the caller of `DEFAULT`, `VERIFY` and `PROOF` frames. -/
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

/-- The default code of a `VERIFY` frame at an account without code. -/
def defaultVerifyCode (fork : Fork) (state : TransactionState) (view : FrameView) (pool : Nat)
    (st : FrameTxState) (frame : Frame) : ApprovalOutcome :=
  let env := view.env
  let target := env.tx.resolveTarget frame
  -- EIP-8141, Default code: the scope that the flags of the frame allow, which must not be empty.
  let scope := frame.flags.toNat % 4
  if scope = 0 then .refused
  -- The data of the frame must be empty.
  else if frame.data.size ≠ 0 then .refused
  -- The transaction must prove, by the secp256k1 verifier, the 66-byte claim of the target.
  --
  -- Both lengths are 32: the key is the target, left-padded, and the message the signature hash.
  else if env.provesWordClaim SECP256K1_VERIFIER.toU256 target.toU256
      (U256.fromBeBytes env.signatureHash) then
    attemptApproval fork state view pool st scope
  else .refused

/-- The stored key check of a `VERIFY` frame, after the checks that need no storage.

An account with no code reads no storage, so its result is unused and the approval checks its claim.

It follows the [default code][default] of EIP-8141.

[default]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#default-code -/
def verifyKeyCheck (fork : Fork) (state : TransactionState) (env : FrameTxEnv) (frame : Frame)
    (target : Address) (empty : Bool) (gas : Nat)
    (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) : KeyCheck :=
  -- The scope must be nonzero and the data empty before a keyed account reads its key.
  if empty ∨ frame.flags.toNat % 4 = 0 ∨ frame.data.size ≠ 0 then
    { result := some false, gasLeft := gas, slots := [] }
  else checkAccountKey fork state env target gas warm

/-- A native `VERIFY` approval: by the secp256k1 claim without code, else by the stored key. -/
def verifyApproval (fork : Fork) (state : TransactionState) (view : FrameView) (pool : Nat)
    (st : FrameTxState) (frame : Frame) (empty : Bool) (check : KeyCheck) : ApprovalOutcome :=
  if empty then defaultVerifyCode fork state view pool st frame else
  -- EIP-8141, Default code: halt on a shortfall, revert on a failed check, else approve.
  match check.result with
  | none => .halted
  | some false => .refused
  | some true => attemptApproval fork state view pool st (frame.flags.toNat % 4)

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
  let gas := frame.limits.execution.toNat - accountAccessCost fork (AccessKind.of target warm)
  let txEnv : TransactionEnvironment fork :=
    { origin, gasPrice, blobVersionedHashes := fun _ => tx.blobVersionedHashes, precompiles,
      frame := some ⟨env, index, run.receipts⟩ }
  let message : Message fork :=
    { blockEnv, txEnv, caller := origin, target := some target, currentTarget := target, gas,
      reservoir := frame.limits.state.toNat, value := frame.value, calldata := frame.data,
      codeAddress := some target, code := .empty, depth := 0, shouldTransferValue := true,
      -- `VERIFY` frames run as a static call.
      isStatic := frame.mode = .verify, disablePrecompiles := false }
  let substate : Substate :=
    { Substate.empty with
      accessedAddresses := warm.insert target, accessedStorageKeys := run.journal.warmKeys,
      frame := run.st }
  (message, substate)

/-- The access sets of a proof frame when it starts: the precompiles and the protocol verifiers. -/
def proofFrameWarm (fork : Fork) : Std.ExtTreeSet Address :=
  (∅ : Std.ExtTreeSet Address).insertMany (precompileAddresses fork ++ protocolVerifierAddresses)

/-- The input of the verifier of a proof frame: its resolved claim, then its proof. -/
def verifierInput (env : FrameTxEnv) (frame : Frame) : ByteArray :=
  -- EIP-8141, Behavior: `claim || proof`, the claim with both length bytes.
  env.resolvedClaim frame.data ++ frame.proof

/-- The message of the call to the contract verifier of the proof frame at `index`, with `code`.

It sends the resolved claim and the proof from the entry point, with no value, as a static call.

Its gas is the execution limit of the frame, less the access to the verifier. -/
def proofMessage (fork : Fork) (blockEnv : BlockEnvironment fork) (env : FrameTxEnv)
    (gasPrice : Nat) (precompiles : Address → Option Address) (index : Nat) (frame : Frame)
    (run : FrameRun) (code : ByteArray) : Message fork :=
  let target := env.tx.resolveTarget frame
  -- The access to the verifier, against the own access sets of the frame.
  let gas := frame.limits.execution.toNat - accountAccessCost fork
      (AccessKind.of target (proofFrameWarm fork))
  -- A contract verifier runs in the pure context, on the resolved claim and the proof.
  let txEnv : TransactionEnvironment fork :=
    { origin := ENTRY_POINT, gasPrice, blobVersionedHashes := fun _ => env.tx.blobVersionedHashes,
      precompiles, frame := some ⟨env, index, run.receipts⟩ }
  { blockEnv, txEnv, caller := ENTRY_POINT, target := some target, currentTarget := target, gas,
    reservoir := 0, value := 0,
    calldata := verifierInput env frame,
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
  -- The access to the verifier, against the own access sets of the frame, before anything else.
  --
  -- A frame that cannot pay it halts.
  let warm := proofFrameWarm fork
  let access := accountAccessCost fork (AccessKind.of target warm)
  if budget < access then return (false, run.state)
  let gas := budget - access
  -- A protocol verifier evaluates the claim natively, and reads no state.
  if isProtocolVerifier fork target then
    -- It takes the same input as a contract verifier.
    return (proveProtocolInput blockEnv.verifiers target (verifierInput env frame) gas, run.state)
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

/-- Whether the frame's call selects a precompile at its target.

A simulation can move a precompile, so use the same map as the message call. -/
def frameHasPrecompile (fork : Fork) (precompiles : Address → Option Address)
    (target : Address) : Bool :=
  (precompiles target).any fun address => Precompiles.isPrecompile fork address.toU256.toNat

/-- Whether a `SENDER` frame to the sender selects an operation of the [default code][default].

The first byte of the frame data must equal the selector.

[default]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#default-code -/
def runsDefaultOperation (fork : Fork) (state : TransactionState) (env : FrameTxEnv)
    (frame : Frame) (target : Address) (precompiles : Address → Option Address)
    (selector : ByteArray) : Bool :=
  -- EIP-8141, Default code: a sender frame to the sender with this one-byte selector.
  decide (.hegota ≤ fork) && frame.mode == .sender && target == env.tx.sender &&
    decide (1 ≤ frame.data.size) && frame.data.extract 0 1 == selector &&
    -- EIP-8141, Behavior: precompiles and protocol verifiers take precedence.
    !frameHasPrecompile fork precompiles target && !isProtocolVerifier fork target &&
    ((state.getAccount target).codeHash == EMPTY_CODE_HASH || isKeyedAccount fork state target)

/-- Whether a sender without code runs set-delegate at a target `account`.

The [default code][default] checks the first byte of a `SENDER` frame to the sender.

A keyed account takes the separate path that reads its stored key.

The check of Hegotá only mirrors the fork of the frame transaction, which starts there.

[default]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#default-code -/
def runsSetDelegate (fork : Fork) (env : FrameTxEnv) (frame : Frame) (account : Account)
    (precompiles : Address → Option Address) : Bool :=
  let target := env.tx.resolveTarget frame
  -- Frame transactions, and the indicators of EIP-7851, start at Hegotá.
  decide (.hegota ≤ fork) &&
  -- EIP-8141, Behavior: the default code runs at an empty code hash, after the other targets.
  !frameHasPrecompile fork precompiles target && !isProtocolVerifier fork target &&
    account.codeHash == EMPTY_CODE_HASH &&
    -- EIP-8141, Default code: a `SENDER` frame to the sender, with the selector.
    frame.mode == .sender && target == env.tx.sender &&
    decide (1 ≤ frame.data.size) && frame.data.extract 0 1 == SET_DELEGATE_SELECTOR

/-- The delegate that the data of a set-delegate frame names: the 20 bytes after the selector. -/
def setDelegateAddress (data : ByteArray) (h : data.size = SET_DELEGATE_DATA_LENGTH) : Address :=
  Vector.ofFn fun i : Fin 20 => data[1 + i.val]'(by rw [h, SET_DELEGATE_DATA_LENGTH]; omega)

/-- The set-delegate operation for a sender without code, once the frame has entered.

It gives the sender an indicator of EIP-7851, from `gasLeft` execution gas and `pool` state gas.

[EIP-8141][eip-8141] defines it.

[eip-8141]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#set-delegate-operation -/
def setDelegateOperation (fork : Fork) (state : TransactionState) (env : FrameTxEnv)
    (frame : Frame) (gasLeft pool : Nat) : SetDelegateOutcome :=
  let sender := env.tx.sender
  -- Step 1: the data has 21 bytes, and its 20-byte delegate is neither zero nor reserved.
  if h : frame.data.size = SET_DELEGATE_DATA_LENGTH then
    let delegate := setDelegateAddress frame.data h
    if delegate = NULL_ADDRESS ∨ delegate = DEFAULT_ACCOUNT then .reverted
    -- Step 2: the 66-byte secp256k1 claim of the sender, left-padded, on the signature hash.
    --
    -- The secp256k1 verifier accepts only a 32-byte message, so the 40-byte claim never holds.
    else if !env.provesWordClaim SECP256K1_VERIFIER.toU256 sender.toU256
        (U256.fromBeBytes env.signatureHash) then .reverted
    else
      -- Step 3: a new account when the sender does not exist, from the state gas.
      let newAccount := nonceStateGas state env.tx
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

/-- When a keyed account runs [set-delegate][op] at frame entry.

[op]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#set-delegate-operation -/
def runsKeyedSetDelegate (fork : Fork) (state : TransactionState) (env : FrameTxEnv)
    (frame : Frame) (target : Address) (precompiles : Address → Option Address) : Bool :=
  -- EIP-8141, Default code: a sender frame to the sender with the one-byte selector.
  decide (.hegota ≤ fork) && frame.mode == .sender && target == env.tx.sender &&
    decide (1 ≤ frame.data.size) && frame.data.extract 0 1 == SET_DELEGATE_SELECTOR &&
    -- Precompiles and protocol verifiers take precedence over the default code.
    !frameHasPrecompile fork precompiles target && !isProtocolVerifier fork target &&
    isKeyedAccount fork state target

/-- A wallet address allowed by step 1 of the set-delegate operation. -/
abbrev WalletDelegate := { a : Address // a ≠ NULL_ADDRESS ∧ a ≠ DEFAULT_ACCOUNT }

/-- Reject a malformed, zero or reserved destination before any key read. -/
def setDelegateRecipient (data : ByteArray) : Option WalletDelegate :=
  if h : data.size = SET_DELEGATE_DATA_LENGTH then
    let address := setDelegateAddress data h
    if valid : address ≠ NULL_ADDRESS ∧ address ≠ DEFAULT_ACCOUNT then
      some ⟨address, valid⟩
    else none
  else none

/-- Step 2 of set-delegate checks the key in storage at the time of this frame. -/
def keyedSetDelegateCheck (fork : Fork) (state : TransactionState) (env : FrameTxEnv)
    (target : Address) (delegate : Option WalletDelegate) (gas : Nat)
    (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) : KeyCheck :=
  -- An earlier approval may have come from a different key or from wallet code.
  match delegate with
  | none => { result := some false, gasLeft := gas, slots := [] }
  | some _ => checkAccountKey fork state env target gas warm

/-- A keyed sender replaces an existing indicator, so only the execution pool pays. -/
def keyedSetDelegateOperation (fork : Fork) (state : TransactionState) (env : FrameTxEnv)
    (delegate : Option WalletDelegate) (check : KeyCheck) (pool : Nat) : SetDelegateOutcome :=
  -- EIP-8141, Set-delegate operation, steps 1 and 2: distinguish rejection from a shortfall.
  match delegate, check.result with
  | none, _ | _, some false => .reverted
  | some _, none => .halted
  | some address, some true =>
    -- Steps 3 and 4: the sender exists and already has code.
    if check.gasLeft < SETSELFDELEGATE_WRITE_GAS then .halted
    else
      -- Step 5: the next frame sees the new wallet, without an access to its address.
      match state.setCode fork env.tx.sender (ecdsaDisabledIndicator address.val) with
      | .error e => .aborted e
      | .ok written => .written written (check.gasLeft - SETSELFDELEGATE_WRITE_GAS) pool

/-- The key and value after the selector of the [vouch operation][vouch].

[vouch]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#vouch-operation -/
def vouchWords (data : ByteArray) (h : data.size = VOUCH_DATA_LENGTH) : Bytes32 × U256 :=
  -- The frame supplies the key already hashed, so the operation never sees the signature.
  let key : Bytes32 := Vector.ofFn fun i => data[1 + i.val]'(by rw [h, VOUCH_DATA_LENGTH]; omega)
  let value : Bytes32 := Vector.ofFn fun i =>
    data[33 + i.val]'(by rw [h, VOUCH_DATA_LENGTH]; omega)
  (key, U256.fromBeBytes value)

/-- Run the [vouch operation][vouch] after the frame pays for entry.

[vouch]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#vouch-operation -/
def executeVouch (fork : Fork) (env : FrameTxEnv) (frame : Frame) (run : FrameRun)
    (target : Address) (access : Nat) (warm : Std.ExtTreeSet Address) : FrameOutcome :=
  let budget := frame.limits.execution.toNat
  -- Step 1: reject a length other than 65 before reading the current key.
  if h : frame.data.size = VOUCH_DATA_LENGTH then
    -- Step 2: the transaction must prove the sender's key at this frame.
    let check := senderKeyCheck fork run.state env target (budget - access) run.journal.warmKeys
    let state := check.record run.state target
    if check.result = some true ∧ OPCODE_VOUCH ≤ check.gasLeft then
      -- Step 3: charge VOUCH_GAS, the price of VOUCH, from execution gas, even for a zero value.
      let left := check.gasLeft - OPCODE_VOUCH
      -- Step 4: set or clear the sender's vouch in the same store as VOUCH of EIP-8565.
      let (key, value) := vouchWords frame.data h
      { receipt := {
          status := .success, gasUsed := { execution := budget - left, state := 0 }, logs := [] },
        refund := 0,
        run := { run with
          state := state.setVouchStorage target key value,
          -- Account key: each read of a key slot warms that slot.
          journal := { run.journal with
            warmAddresses := warm, warmKeys := check.warmKeys run.journal.warmKeys target } } }
    else
      -- A wrong key reverts, and a shortfall at a read or at the write consumes the full budget.
      let left := if check.result = some false then check.gasLeft else 0
      { receipt := failedReceipt (budget - left), refund := 0, run := { run with state } }
  else
    { receipt := failedReceipt access, refund := 0, run }

/-- Commit the writes and refunds only on success. A revert or halt keeps the reads alone. -/
def applySetKey (fork : Fork) (sender : Address) (budget stateBudget : Nat) (run : FrameRun)
    (warm : Std.ExtTreeSet Address) (plan : SetKeyPlan) : FrameOutcome :=
  let reads : KeyCheck := { result := none, gasLeft := plan.gasLeft, slots := plan.slots }
  let state := reads.record run.state sender
  let failed := fun gas =>
    { receipt := failedReceipt gas, refund := 0, run := { run with state } : FrameOutcome }
  match plan.writes with
  | none => failed (budget - plan.gasLeft)
  | some (paid, words) =>
    match storeKey fork state sender words with
    -- Unreachable unless an indicator hashes to the empty code, since it makes the sender exist.
    | .error _ => failed budget
    | .ok written =>
      let st := { run.st with owners := paid.st.owners, refunds := paid.st.refunds }
      let journal := { run.journal with
        warmAddresses := warm, warmKeys := reads.warmKeys run.journal.warmKeys sender }
      let used : FrameGasUsed :=
        { execution := budget - paid.gasLeft, state := stateBudget - paid.pool }
      { receipt := { status := .success, gasUsed := used, logs := [] },
        refund := paid.refund, run := { run with state := written, st, journal } }

/-- Run [set-key][set] once the sender frame has paid for its target and checked its value.

[set]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#set-key-operation -/
def executeSetKey (fork : Fork) (env : FrameTxEnv) (index : Nat) (frame : Frame)
    (run : FrameRun) (gas : Nat) (warm : Std.ExtTreeSet Address) : FrameOutcome :=
  let pool := frame.limits.state.toNat
  let plan := prepareSetKey fork run.state env index frame.data gas pool run.st run.journal.warmKeys
  applySetKey fork env.tx.sender frame.limits.execution.toNat pool run warm plan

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
  let access := accountAccessCost fork (AccessKind.of target warm)
  let failed := fun (execution : Nat) => FrameOutcome.mk (failedReceipt execution) 0 run
  if budget < access then return failed budget
  let warm := warm.insert target
  -- The frame reads its target.
  let state := run.state.recordAccountRead target
  let run := { run with state }
  let account := state.getAccount target
  -- EIP-8141, Default code: an account without code or a keyed account runs it natively.
  --
  -- Precompiles and protocol verifiers take precedence.
  if frame.mode = .verify ∧ frameHasPrecompile fork precompiles target = false ∧
      !isProtocolVerifier fork target ∧
      (account.codeHash = EMPTY_CODE_HASH ∨ isKeyedAccount fork state target) then
    let empty := account.codeHash == EMPTY_CODE_HASH
    let check := verifyKeyCheck fork state env frame target empty (budget - access)
      run.journal.warmKeys
    let used := budget - check.gasLeft
    -- All outcomes keep the paid storage reads, but only success keeps the warmth.
    match verifyApproval fork state view stateBudget run.st frame empty check with
    | .approved approved pool st =>
      let receipt : FrameReceipt :=
        { status := .success, gasUsed := { execution := used, state := stateBudget - pool },
          logs := [] }
      return { receipt, refund := 0, run := { run with
        state := check.record approved target, st,
        journal := { run.journal with
          warmAddresses := warm, warmKeys := check.warmKeys run.journal.warmKeys target } } }
    | .refused =>
      return {
        receipt := failedReceipt used, refund := 0,
        run := { run with state := check.record state target } }
    | .halted =>
      return {
        receipt := failedReceipt budget, refund := 0,
        run := { run with state := check.record state target } }
    | .aborted e => throw (.state e)
  -- A frame that sends value fails when its caller cannot pay it, keeping what it paid.
  let state := if frame.value ≠ 0 then state.recordAccountRead origin else state
  let run := { run with state }
  if frame.value ≠ 0 ∧ (state.getAccount origin).balance.toNat < frame.value.toNat then
    return ⟨⟨.failure, ⟨access, 0⟩, []⟩, 0, run⟩
  -- EIP-8141, Vouch operation: the sender can vouch only in a frame to itself.
  if runsDefaultOperation fork state env frame target precompiles VOUCH_SELECTOR then
    return executeVouch fork env frame run target access warm
  -- EIP-8141, Set-delegate operation: a keyed sender can replace its own indicator.
  --
  -- After the balance check above, a transfer to itself changes no balance.
  if runsKeyedSetDelegate fork state env frame target precompiles then
    let delegate := setDelegateRecipient frame.data
    let check := keyedSetDelegateCheck fork state env target delegate (budget - access)
      run.journal.warmKeys
    match keyedSetDelegateOperation fork state env delegate check stateBudget with
    | .reverted =>
      return {
        receipt := failedReceipt (budget - check.gasLeft), refund := 0,
        run := { run with state := check.record state target } }
    | .halted =>
      return {
        receipt := failedReceipt budget, refund := 0,
        run := { run with state := check.record state target } }
    | .aborted e => throw (.state e)
    | .written written gasLeft _ =>
      return {
        receipt := {
          status := .success,
          gasUsed := { execution := budget - gasLeft, state := 0 }, logs := [] },
        refund := 0,
        run := { run with
          state := check.record written target,
          journal := { run.journal with
            warmAddresses := warm, warmKeys := check.warmKeys run.journal.warmKeys target } } }

  -- Both kinds of sender can set a key. A transfer to the sender itself changes no balance.
  if runsDefaultOperation fork state env frame target precompiles SET_KEY_SELECTOR then
    return executeSetKey fork env index frame run (budget - access) warm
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
      if runsSetDelegate fork env frame account precompiles then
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
        -- The default code runs no instruction, so it has no refund.
        | .written written gasLeft pool =>
          return ⟨⟨.success, ⟨budget - gasLeft, stateBudget - pool⟩, []⟩, 0, { run with
            state := written, st := evm.substate.frame,
            journal := { run.journal with
              warmAddresses := evm.substate.accessedAddresses,
              warmKeys := evm.substate.accessedStorageKeys } }⟩
      else
      -- A frame that succeeds keeps its logs, its refund, its approvals and its warm accesses.
      --
      -- It ends a top-level frame, so from Hegotá it writes the pending indicators, by EIP-7851.
      let receipt : FrameReceipt :=
        ⟨.success, ⟨used, stateBudget - GasMeter.reservoir evm.gas⟩, evm.substate.logs.toList⟩
      return ⟨receipt, evm.substate.refundCounter, { run with
        state := evm.state.writePendingCode fork, st := evm.substate.frame,
        journal := { run.journal with
          warmAddresses := evm.substate.accessedAddresses,
          warmKeys := evm.substate.accessedStorageKeys } }⟩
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

/-- The state of the loop across frames: the run and the open batch. -/
structure FrameLoop where
  /-- The loop state. -/
  run : FrameRun
  /-- The point before the open atomic batch, if one is open. -/
  batch : Option FrameCheckpoint
  /-- Whether the rest of the open batch is skipped, after a frame of it failed. -/
  skip : Bool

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
    -- EIP-8141 clears transient storage between frames.
    --
    -- EIP-8565 keeps vouch storage across frames.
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
    runFrames fork blockEnv env gasPrice precompiles rest (index + 1) loop

/-! ## The transaction -/

/-- The frame loop before the first frame, from `state`: no batch and no skip.

The sender starts warm, and nothing else does. -/
def FrameLoop.start (tx : FrameTransaction) (state : TransactionState) : FrameLoop :=
  ⟨⟨state, {}, [], ⟨(∅ : Std.ExtTreeSet Address).insert tx.sender, ∅, 0⟩⟩, none, false⟩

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
  -- From Hegotá, the only fork with frame transactions, EIP-4758 leaves no account to delete.
  return ⟨state, payer, run.receipts, settlement, (run.receipts.map (·.logs)).flatten⟩

end EthLib.Execution.Transactions
