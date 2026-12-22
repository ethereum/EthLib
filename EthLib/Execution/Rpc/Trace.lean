module

public import EthLib.Execution.Blocks.Transition

/-!
# `Execution.Rpc.Trace`

The opcode trace of a transaction, as the opcode logger of the debug methods returns it.

Where the source leaves a choice open, the docs of each field say what this specification picks.

Source: [`opcode-tracer.yaml`][schema], at commit `074c220` of execution-apis.

That schema gives the entries, the configuration and the trace.

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/opcode-tracer.yaml
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open EthLib.Base
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions

/-- The mnemonic of an opcode at `fork`.

PREVRANDAO is DIFFICULTY before Paris, by EIP-4399.

SELFDESTRUCT becomes SENDALL at Hegotá, by [EIP-4758][sendall].

[sendall]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-4758.md#specification -/
def opMnemonic (fork : Fork) : Op → String
  | .stop => "STOP"
  | .add => "ADD"
  | .mul => "MUL"
  | .sub => "SUB"
  | .div => "DIV"
  | .sdiv => "SDIV"
  | .mod => "MOD"
  | .smod => "SMOD"
  | .addmod => "ADDMOD"
  | .mulmod => "MULMOD"
  | .exp => "EXP"
  | .signextend => "SIGNEXTEND"
  | .lt => "LT"
  | .gt => "GT"
  | .slt => "SLT"
  | .sgt => "SGT"
  | .eq => "EQ"
  | .iszero => "ISZERO"
  | .and => "AND"
  | .or => "OR"
  | .xor => "XOR"
  | .not => "NOT"
  | .byte => "BYTE"
  | .shl => "SHL"
  | .shr => "SHR"
  | .sar => "SAR"
  | .clz => "CLZ"
  | .keccak256 => "KECCAK256"
  | .address => "ADDRESS"
  | .balance => "BALANCE"
  | .origin => "ORIGIN"
  | .caller => "CALLER"
  | .callvalue => "CALLVALUE"
  | .calldataload => "CALLDATALOAD"
  | .calldatasize => "CALLDATASIZE"
  | .calldatacopy => "CALLDATACOPY"
  | .codesize => "CODESIZE"
  | .codecopy => "CODECOPY"
  | .gasprice => "GASPRICE"
  | .extcodesize => "EXTCODESIZE"
  | .extcodecopy => "EXTCODECOPY"
  | .returndatasize => "RETURNDATASIZE"
  | .returndatacopy => "RETURNDATACOPY"
  | .extcodehash => "EXTCODEHASH"
  | .blockhash => "BLOCKHASH"
  | .coinbase => "COINBASE"
  | .timestamp => "TIMESTAMP"
  | .number => "NUMBER"
  | .prevrandao => if fork < .paris then "DIFFICULTY" else "PREVRANDAO"
  | .gaslimit => "GASLIMIT"
  | .chainid => "CHAINID"
  | .selfbalance => "SELFBALANCE"
  | .basefee => "BASEFEE"
  | .blobhash => "BLOBHASH"
  | .blobbasefee => "BLOBBASEFEE"
  | .slotnum => "SLOTNUM"
  | .pop => "POP"
  | .mload => "MLOAD"
  | .mstore => "MSTORE"
  | .mstore8 => "MSTORE8"
  | .sload => "SLOAD"
  | .sstore => "SSTORE"
  | .jump => "JUMP"
  | .jumpi => "JUMPI"
  | .pc => "PC"
  | .msize => "MSIZE"
  | .gas => "GAS"
  | .jumpdest => "JUMPDEST"
  | .tload => "TLOAD"
  | .tstore => "TSTORE"
  | .vouch => "VOUCH"
  | .mcopy => "MCOPY"
  | .push n => s!"PUSH{n.val}"
  | .dup n => s!"DUP{n.val + 1}"
  | .swap n => s!"SWAP{n.val + 1}"
  | .log n => s!"LOG{n.val}"
  | .setselfdelegate => "SETSELFDELEGATE"
  | .dupn => "DUPN"
  | .swapn => "SWAPN"
  | .exchange => "EXCHANGE"
  | .create => "CREATE"
  | .call => "CALL"
  | .callcode => "CALLCODE"
  | .«return» => "RETURN"
  | .delegatecall => "DELEGATECALL"
  | .create2 => "CREATE2"
  | .staticcall => "STATICCALL"
  | .revert => "REVERT"
  | .selfdestruct => if fork ≥ .hegota then "SENDALL" else "SELFDESTRUCT"
  | .approve => "APPROVE"
  | .txparam => "TXPARAM"
  | .framedataload => "FRAMEDATALOAD"
  | .framedatacopy => "FRAMEDATACOPY"
  | .frameparam => "FRAMEPARAM"
  | .hasclaim => "HASCLAIM"

/-- The name of the opcode `op` read from the byte `byte` at `fork`.

A byte that is no opcode at `fork` has a name of its own.

It is INVALID for `0xfe`, the name that EIP-141 gives it.

It is `opcode 0xNN not defined` for any other byte, with NN its lowercase hex digits.

The hex digits have no leading zeros. -/
def mnemonicOf (fork : Fork) (byte : UInt8) : Option Op → String
  | some op => opMnemonic fork op
  | none =>
    if byte = 0xfe then "INVALID"
    else s!"opcode 0x{String.ofList (Nat.toDigits 16 byte.toNat)} not defined"

/-- What the opcode logger records of one step of a frame. -/
structure StructLog where
  /-- The position of the opcode in the code. -/
  pc : Nat
  /-- The mnemonic of the opcode. -/
  op : String
  /-- The byte of the opcode, 0 for the STOP past the end of the code. -/
  opcode : Nat
  /-- The size in bytes of the memory before the step, recorded whatever the configuration. -/
  memSize : Nat
  /-- The gas left before the step.

  From Glamsterdam, it is the execution gas, without the reservoir of state gas. -/
  gas : Nat
  /-- The execution gas that the step charges.

  A call counts the gas that it passes on, without the stipend, even when it starts no message.

  CREATE and CREATE2 exclude their initcode gas, including when a collision burns it.

  A step that halts its frame exceptionally counts 0, though it burns all the execution gas left.

  From Glamsterdam, no state gas counts, even when it spills into the gas left or comes back. -/
  gasCost : Nat
  /-- The depth of the frame, 1 for the frame of the transaction. -/
  depth : Nat
  /-- The error of a step that fails, or none. -/
  error : Option EvmError
  /-- The refund counter of the transaction before the step.

  It holds the refund of the EIP-7702 authorizations, and the counters of the frame and its callers.

  A total below zero counts as zero. -/
  refund : Nat
  /-- The stack before the step, bottom first, or none when the stack is not recorded. -/
  stack : Option (List U256)
  /-- The memory before the step, or none when the memory is not recorded. -/
  memory : Option ByteArray
  /-- The return data before the step, or none when it is not recorded. -/
  returnData : Option ByteArray
  /-- At SLOAD and SSTORE, each slot of the current account that the trace has seen so far.

  Each slot holds its value after the last step that read or wrote it.

  A step that fails adds no slot, and has none of this field, as it runs no opcode.

  It is none at another opcode, or when the storage is not recorded. -/
  storage : Option (List (Bytes32 × U256))

/-- What the opcode logger records, and how many entries at most. -/
structure TraceConfig where
  /-- Leave out the stack of each entry. -/
  disableStack : Bool := false
  /-- Record the memory of each entry. -/
  enableMemory : Bool := false
  /-- Record the return data of each entry. -/
  enableReturnData : Bool := false
  /-- Leave out the storage of each entry. -/
  disableStorage : Bool := false
  /-- The most entries to record, or 0 for no bound.

  Past the bound, the run goes on and records nothing more. -/
  limit : Nat := 0

/-- The state of the opcode logger during a run. -/
structure Tracer where
  /-- The entries so far, oldest first. -/
  logs : Array StructLog := #[]
  /-- For each account, the slots that the trace has seen, with their last values.

  It stays as it was when the configuration disables the storage. -/
  slots : List (Address × List (Bytes32 × U256)) := []
  /-- The refund counters of the frames that called the current one, outermost first. -/
  refunds : List Int := []
  /-- The refund that the authorizations of the transaction give before its first frame. -/
  authorizationRefund : Nat := 0

/-- The slots after one more slot is seen with its value, which replaces any earlier value. -/
def setSlot (slots : List (Bytes32 × U256)) (key : Bytes32) (value : U256) :
    List (Bytes32 × U256) :=
  if slots.any (·.1 == key) then slots.map fun (k, v) => (k, if k == key then value else v)
  else slots ++ [(key, value)]

/-- The slot that an SLOAD or SSTORE step reads or writes, with its value after the step.

It is none for another opcode, or for a step that fails. -/
def touchedSlot {fork : Fork} {Meter : Type} [GasMeter Meter] (op : Option Op)
    (evm : Evm fork Meter) : Except EvmError (StepResult fork Meter) → Option (Bytes32 × U256)
  | .ok (.next after) =>
    if (op = some .sload ∨ op = some .sstore) ∧ after.error.isNone then
      -- The key is `mu_s[0]` as 32 bytes, in the storage of the current account.
      --
      -- Its value is the one after the step, so the new value for SSTORE.
      evm.stack.val.head?.map fun word =>
        let key := word.toBeBytes
        (key, after.state.getStorage evm.message.currentTarget key)
    else none
  | _ => none

/-- The error of a step that fails, or none.

A step can fail by giving a frame that it halted, which holds the error.

A revert is no error of the step. -/
def stepError {fork : Fork} {Meter : Type} :
    Except EvmError (StepResult fork Meter) → Option EvmError
  | .error e => some e
  -- A frame that the step halted holds its error.
  --
  -- A revert gives no error of the step, EthLib's choice.
  | .ok (.next after) => after.error.filter (· != .revert)
  | .ok (.child _ _ _) => none

/-- The opcode of the step of the frame `evm` at `fork`: STOP past the end of the code. -/
def stepOp {fork : Fork} {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) : Option Op :=
  -- Yellow Paper §9.4.1: `w = I_b[mu_{pc}]`, and STOP past the end of the code.
  if h : evm.pc < evm.code.size then Op.ofByte fork evm.code[evm.pc] else some .stop

/-- The byte of the step of the frame `evm`: 0, the byte of STOP, past the end of the code. -/
def stepByte {fork : Fork} {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) : UInt8 :=
  if h : evm.pc < evm.code.size then evm.code[evm.pc] else 0

/-- The grant and stipend that a call of the frame `evm` gets back, as it starts no message.

It is 0 for any other step. -/
def returnedCallGas {fork : Fork} {Meter : Type} [GasMeter Meter]
    (evm : Evm fork Meter) : Nat :=
  match (stepWithCharges fork evm).2 with
  | some (.call charge) =>
    if charge.returnedReservoir.isSome then charge.grantedGas + charge.stipend else 0
  | _ => 0

/-- The gas of the message that a creation of the frame `evm` burns, as its address collides.

It is 0 for any other step. -/
def collisionGas {fork : Fork} {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) : Nat :=
  match (stepWithCharges fork evm).2 with
  | some (.collision _ burned) => burned
  | _ => 0

/-- The gas cost that the logger reports for the step `result` of `evm`.

It is 0 when the step halts the frame exceptionally.

It reads the gas held, so state gas that spills or refills does not count. -/
def stepCost {fork : Fork} {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter)
    (result : Except EvmError (StepResult fork Meter)) : Nat :=
  -- A step that halts its frame exceptionally counts 0, as the source asks.
  if (stepError result).isSome then 0 else
  match result with
  | .ok (.next after) =>
    -- The gas held adds to the gas left the state gas paid from it, which a rollback gives back.
    --
    -- A charge of state gas and a refill keep it, so only execution gas counts.
    let beforeGas := GasMeter.gasHeld evm.gas
    let afterGas := GasMeter.gasHeld after.gas
    match stepOp evm with
    -- A call that starts no message counts its grant, which comes back with the stipend.
    --
    -- Adding back the grant and the stipend cancels their credit, which leaves the charge.
    | some .call | some .callcode | some .delegatecall | some .staticcall =>
      beforeGas + returnedCallGas evm - afterGas
    -- EIP-684 treats a collision as an init code that fails, whose gas the schema leaves out.
    | some .create | some .create2 => beforeGas - afterGas - collisionGas evm
    | _ => beforeGas - afterGas
  -- A call counts the gas it passes on, without the stipend that the callee gets on top.
  --
  -- A creation leaves out the gas that it passes on to its initcode.
  | .ok (.child caller message _) =>
    let paid := GasMeter.gasHeld evm.gas - GasMeter.gasHeld caller.gas
    if message.target.isNone then paid - message.gas else paid
  | .error _ => 0

/-- The logger after it sees the step `result` of the frame `evm`, at `fork`.

A frame with no code adds no entry, so a plain transfer has none.

A frame with code adds one for each step. -/
def Tracer.record (config : TraceConfig) {fork : Fork} {Meter : Type} [GasMeter Meter]
    (evm : Evm fork Meter) (result : Except EvmError (StepResult fork Meter))
    (tracer : Tracer) : Tracer :=
  -- A frame with no code adds no entry, as the source asks for a plain transfer.
  --
  -- Past the step limit no entry is added, and a limit of 0 sets no bound.
  if evm.code.size = 0 ∨ (config.limit ≠ 0 ∧ config.limit ≤ tracer.logs.size) then tracer
  else
    -- A step past the end of its code runs STOP, and adds an entry too.
    let op := stepOp evm
    let account := evm.message.currentTarget
    let touched := touchedSlot op evm result
    -- Only a trace that prints the storage keeps the slots it has seen.
    --
    -- Each update walks every seen slot, so a trace without the storage keeps none.
    let keep := config.disableStorage = false ∧ (op = some .sload ∨ op = some .sstore)
    let seen := if config.disableStorage then [] else
      let seen := (tracer.slots.lookup account).getD []
      match touched with
      | some (key, value) => setSlot seen key value
      | none => seen
    let slots := if keep then (account, seen) :: tracer.slots.filter (·.1 != account)
      else tracer.slots
    let callers := tracer.refunds.take evm.message.depth
    let entry : StructLog :=
      -- The program counter, the name and the byte of the opcode, and the memory size in bytes.
      { pc := evm.pc
        op := mnemonicOf fork (stepByte evm) op
        opcode := if h : evm.pc < evm.code.size then evm.code[evm.pc].toNat else 0
        memSize := evm.memory.size
        -- The gas remaining before the opcode, and its cost under the trace schema.
        gas := GasMeter.gasLeft evm.gas
        gasCost := stepCost evm result
        -- The depth, 1 for the outermost call.
        depth := evm.message.depth + 1
        -- The error of the step, absent when there is none.
        error := stepError result
        -- The refund counter of the transaction before the step.
        --
        -- It adds the refund of the authorizations and the counters of the calling frames.
        --
        -- A negative total counts as 0.
        refund := (tracer.authorizationRefund + callers.sum + evm.substate.refundCounter).toNat
        -- The stack from bottom to top, unless the configuration disables it.
        stack := if config.disableStack then none else some evm.stack.val.reverse
        -- The memory and the return data, only when the configuration enables them.
        memory := if config.enableMemory then some evm.memory else none
        returnData := if config.enableReturnData then some evm.returnData else none
        -- The slots of the current account seen so far, at an SLOAD or SSTORE that succeeds.
        --
        -- None when the configuration disables the storage.
        storage := if config.disableStorage ∨ touched.isNone then none else some seen }
    let refunds := match result with
      | .ok (.child caller _ _) => callers ++ [caller.substate.refundCounter]
      | _ => callers
    { tracer with logs := tracer.logs.push entry, slots, refunds }

/-- The logger after it sees an event of a run at `fork`.

The end of a message adds no entry: the steps of the frames give them all. -/
def Tracer.observe (config : TraceConfig) {fork : Fork} {Meter : Type} [GasMeter Meter] :
    RunEvent fork Meter → Tracer → Tracer
  | .step evm result => Tracer.record config evm result
  | .ended _ => id

/-- The logger once it knows the refund of the authorizations. -/
def Tracer.authorize (refund : Nat) (tracer : Tracer) : Tracer :=
  { tracer with authorizationRefund := refund }

/-- The opcode trace of a transaction. -/
structure TransactionTrace where
  /-- The gas that the transaction used, after its refund. -/
  gas : Nat
  /-- Whether its message failed: a revert or an exceptional halt.

  The source names a revert and a lack of gas.

  This specification counts every halt. -/
  failed : Bool
  /-- The output of its message. -/
  returnValue : ByteArray
  /-- The entries of the opcode logger, oldest first. -/
  structLogs : Array StructLog

/-- The trace of a transaction from what its run gives and the logger at its end. -/
def TransactionTrace.ofRun (output : TransactionOutput) (tracer : Tracer) : TransactionTrace where
  -- The gas used after the refund, a failure for a revert or an exceptional halt.
  --
  -- Then the output of the message and the entries.
  gas := output.gasUsed
  failed := output.error.isSome
  returnValue := output.messageOutput
  structLogs := tracer.logs

/-- Run a transaction on the block state `block` at `fork`, with the opcode logger.

It gives what the run gives, and the logger at its end.

The logger is an observer of the one interpreter, so it changes nothing in the run.

It learns the refund of the authorizations before the first frame runs. -/
def traceRun {fork : Fork} (config : TraceConfig) (env : BlockEnvironment fork)
    (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address := some) (lifted : LiftedRules := {}) :
    Except EvmError (TransactionOutput × Tracer) :=
  (processTransactionWith (M := StateT Tracer (Except EvmError))
    (fun event => modify (Tracer.observe config event)) env block included tx
    precompiles lifted (fun refund => modify (Tracer.authorize refund))).run {}

/-- The opcode trace of `tx`, the `index`-th transaction of its block, after the body so far.

It runs the transaction as the body of the block does. -/
def traceTransaction {fork : Fork} (config : TraceConfig) (env : BlockEnvironment fork)
    (index : Nat) (before : BodyOutput fork) (tx : Transaction) :
    Except BlockError TransactionTrace := do
  -- The checks of inclusion that the body runs, then the run with the logger.
  let included ← (checkInclusion env.chainId env before.gas (.ofBlock before.block) tx).mapError
    (.invalidTransaction index)
  let (output, tracer) ← (traceRun config env before.block included tx).mapError .aborted
  return .ofRun output tracer

/-- The environment of a block on `chain`, and its body after the system calls at its start.

The transactions of the block run from that body. -/
def bodyStart (chain : BlockChain) {fork : Fork} (block : Block fork Transaction) :
    Except BlockError (BlockEnvironment fork × BodyState) := do
  -- The environment of the block, with the hashes of the recent blocks.
  let hashes ← recentHashes chain.recent
  let env := blockEnvironment chain.config hashes block.header
    (verifiers := chain.verifiers)
  -- The transfer of the DAO Fork at its block, then the system calls at the start of the block.
  let state ← daoTransfer chain.config fork block.header.number ⟨chain.state, ∅, ∅, ∅, ∅⟩
  let body ← (startSystemCalls env block.header.parentHash (.init state)).mapError .aborted
  return (env, body)

/-- A tracer of one transaction, which runs after the body of the block so far. -/
abbrev TransactionTracer (fork : Fork) (α : Type) : Type :=
  (env : BlockEnvironment fork) → (index : Nat) → (before : BodyOutput fork) →
    (tx : Transaction) → Except BlockError α

/-- The traces of the transactions of `block` on `chain`, in order, with a tracer of a transaction.

`trace` traces one transaction from the block environment, its index and the body before it.

Each transaction runs after those before it, as the body of the block runs them. -/
def traceBlockWith {α : Type} (chain : BlockChain) {fork : Fork} (block : Block fork Transaction)
    (trace : TransactionTracer fork α) :
    Except BlockError (List α) := do
  let (env, body) ← bodyStart chain block
  let (_, traces) ← block.transactions.zipIdx.foldlM
    (init := ((⟨body, .zero, 0, [], [], []⟩ : BodyOutput fork), ([] : List α)))
    fun (before, traces) (tx, index) => do
      -- Each transaction is traced, then applied to the body, so the next one runs on its writes.
      let t ← trace env index before tx
      let after ← applyTransaction env index before tx
      return (after, traces ++ [t])
  return traces

/-- The trace of the transaction at `index` of `block` on `chain`, or none past the last one.

`trace` traces a transaction after the body so far, as for the block. -/
def traceTransactionAtWith {α : Type} (chain : BlockChain) {fork : Fork}
    (block : Block fork Transaction) (index : Nat)
    (trace : TransactionTracer fork α) :
    Except BlockError (Option α) := do
  match block.transactions[index]? with
  | none => return none
  | some tx =>
    let (env, body) ← bodyStart chain block
    -- The transactions before it run first.
    let before ← applyTransactions env body (block.transactions.take index)
    some <$> trace env index before tx

/-- The opcode traces of the transactions of `block` on `chain`, in order. -/
def traceBlock (config : TraceConfig) (chain : BlockChain) {fork : Fork}
    (block : Block fork Transaction) : Except BlockError (List TransactionTrace) :=
  traceBlockWith chain block (traceTransaction config)

/-- The opcode trace of the transaction at `index` of `block` on `chain`, or none past the last one.
-/
def traceTransactionAt (config : TraceConfig) (chain : BlockChain) {fork : Fork}
    (block : Block fork Transaction) (index : Nat) :
    Except BlockError (Option TransactionTrace) :=
  traceTransactionAtWith chain block index (traceTransaction config)

end EthLib.Execution.Rpc
