module

public import EthLib.Execution.Rpc.Simulate
public import EthLib.Execution.Rpc.Block
public import EthLib.Execution.Rpc.Receipt
public import EthLib.Execution.Rpc.Submit

/-!
# `Execution.Rpc.Simulate.Blocks`

The blocks of `eth_simulateV1`, and the answer of the method.

A simulated block runs through the body of a real block, with the changes of the [notes][notes]:

- its header takes the default values of the notes, then the overrides of the request;
- without validation, its base fee per gas defaults to 0;
- in both modes, its excess blob gas gives its [base fee per blob gas][blob-fee], unless overridden;
- each call runs as a transaction from its given sender, with no signature;
- the cap at `2^32 - 1` on the gas limit never applies;
- without validation, a call skips the nonce check and the caps at `2^24` of EIP-8037;
- without validation, by EthLib's reading, a call also skips the cap of EIP-7825;
- without validation, a fee cap of 0 waives the fee for gas, as a fixture shows;
- without validation, a blob fee cap of 0 or none waives the fee for [blob gas][blob-fee];
- without validation, the block access list need not fit the gas limit, as a fixture shows;
- code that the overrides set at a precompile address replaces it, by the [schema][schema].

Its roots, its gas used, its hash and its size are computed as for a real block.

After a parent without a slot, they leave out the slot, which the [schema][schema] omits.

[notes]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/docs-api/docs/ethsimulatev1-notes.mdx
[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/execute.yaml
[blob-fee]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/docs-api/docs/ethsimulatev1-notes.mdx
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Serialization.JsonRpc
open EthLib.Execution.Blocks
open EthLib.Execution.Evm (BlockEnvironment)
open EthLib.Execution.Evm.GasCosts (TX_MAX_GAS_LIMIT)
open EthLib.Execution.State (BlockState State TransactionState)
open EthLib.Execution.Transactions

/-! ## The codes -/

namespace SimulateCode

/-- The code of a nonce below the nonce of the sender. -/
def nonceTooLow : ErrorCode := ⟨-38010, "Transactions nonce is too low"⟩

/-- The code of a nonce above the nonce of the sender. -/
def nonceTooHigh : ErrorCode := ⟨-38011, "Transactions nonce is too high"⟩

/-- The code of a fee cap below the base fee of the block. -/
def baseFeeTooLow : ErrorCode := ⟨-38012, "Transactions baseFeePerGas is too low"⟩

/-- The code of a gas limit below the intrinsic gas. -/
def intrinsicGasTooLow : ErrorCode :=
  ⟨-38013, "Not enough gas provided to pay for intrinsic gas for a transaction"⟩

/-- The code of a sender that cannot pay the fees and the value. -/
def insufficientFunds : ErrorCode :=
  ⟨-38014, "Insufficient funds to pay for gas fees and value for a transaction"⟩

/-- The code of a call that does not fit in what its block has left. -/
def blockGasLimitExceeded : ErrorCode :=
  ⟨-38015, "Block gas limit exceeded by the block's transactions"⟩

/-- The code of init code above the limit. -/
def initCodeTooLarge : ErrorCode := ⟨-38025, "Max init code size exceeded"⟩

end SimulateCode

/-- The error of a call that cannot enter its simulated block. -/
def simulateInclusionError (e : InclusionError) : RpcError :=
  let detail := some (inclusionErrorText e)
  match e with
  | .nonceTooLow .. => SimulateCode.nonceTooLow.toRpcError detail
  | .nonceTooHigh .. => SimulateCode.nonceTooHigh.toRpcError detail
  | .insufficientMaxFeePerGas .. => SimulateCode.baseFeeTooLow.toRpcError detail
  | .transaction (.insufficientGas ..) => SimulateCode.intrinsicGasTooLow.toRpcError detail
  | .insufficientBalance .. => SimulateCode.insufficientFunds.toRpcError detail
  | .gasAllowanceExceeded .. | .blobGasLimitExceeded .. =>
    SimulateCode.blockGasLimitExceeded.toRpcError detail
  | .transaction (.initCodeTooLarge _) => SimulateCode.initCodeTooLarge.toRpcError detail
  -- A nonce at the limit of EIP-2681 gives an internal error, as the fixtures show.
  --
  -- A simulation gives the sender of each call, so the rule on the code of the sender never runs.
  --
  -- That error cannot occur, and EthLib maps it to an internal error.
  | .transaction (.nonceOverflow _) | .missingCode _ | .senderNotEoa _ =>
    internalError.toRpcError detail
  -- The source gives no code to the other rules, so EthLib reads them as invalid parameters.
  | _ => RpcError.invalidParams (inclusionErrorText e)

/-- The error of a simulated block whose body fails: that of its call, else an internal error. -/
def simulateBlockError : BlockError → RpcError
  | .invalidTransaction _ e => simulateInclusionError e
  -- A block hash that the node does not hold, which BLOCKHASH reads: code 4444, EthLib's choice.
  | .aborted (.unknownBlockHash n) => unknownHashError n
  | _ => internalError.toRpcError (some "simulated block: the block is invalid")

/-! ## The defaults of a block -/

/-- The header of a simulated block at `fork`, before its body runs.

It follows the block `parent`, whose hash is `parentHash`, and takes the overrides `o`.

The other fields take the default values of the notes, and those that the body gives are 0. -/
def simulatedHeader (config : ChainConfig) (fork : Fork) (base parent : RecentBlock)
    (parentHash : Hash32) (number time : Nat) (o : BlockOverrides) (validation : Bool) :
    Header fork :=
  { parentHash
    ommersHash := EMPTY_OMMER_HASH
    -- The fee recipient of the overrides, else that of the block before, as the notes say.
    --
    -- So the first simulated block takes the fee recipient of the base block.
    coinbase := o.feeRecipient.getD parent.header.coinbase
    stateRoot := 0
    transactionsRoot := 0
    receiptRoot := 0
    bloom := Vector.replicate 256 0
    -- From Paris 0, before it the difficulty of the base block, as the notes say.
    difficulty := if fork ≥ .paris then 0 else base.header.difficulty
    number
    -- The gas limit of the overrides, else that of the block before, as the notes say.
    --
    -- So the first simulated block takes the gas limit of the base block.
    gasLimit := o.gasLimit.getD parent.header.gasLimit
    gasUsed := 0
    timestamp := BitVec.ofNat 256 time
    -- Empty, as the notes say.
    extraData := .empty
    prevRandao := o.prevRandao.getD 0
    nonce := Vector.replicate 8 0
    -- The base fee of the overrides, else the one of EIP-1559 with validation, else 0.
    --
    -- With validation, the base fee follows the parent.
    baseFeePerGas := fun _ =>
      match o.baseFeePerGas with
      | some fee => fee.toNat
      | none => if validation then expectedBaseFeeAcross parent.header else 0
    withdrawalsRoot := fun _ => 0
    blobGasUsed := fun _ => 0
    -- The excess blob gas of EIP-4844 after the parent, on which the notes are silent.
    --
    -- The caller has checked that it is below `2^64`, so the header holds it exactly.
    excessBlobGas := fun _ =>
      UInt64.ofNat (childExcessBlobGas config fork parent.header number time)
    -- The notes give no root of the parent beacon block.
    --
    -- EthLib takes a zero root, as the fixtures do.
    parentBeaconBlockRoot := fun _ => 0
    requestsHash := fun _ => 0
    blockAccessListHash := fun _ => 0
    -- The slot after that of the parent, as the notes say.
    --
    -- After a base without a slot, the schema omits it: EthLib keeps 0, out of its hash and JSON.
    --
    -- So SLOTNUM reads 0 in every block of such a simulation.
    slotNumber := fun _ =>
      if h : .glamsterdam ≤ parent.fork ∧ .glamsterdam ≤ base.fork then
        parent.header.slotNumber h.1 + 1
      else 0 }

/-- A header item without its last field, the slot that EIP-7843 appends from Glamsterdam. -/
def withoutSlot : Serialization.Rlp.Item → Serialization.Rlp.Item
  | .list fields => .list fields.dropLast
  | item => item

/-- The hash of a simulated header, without its slot when `slot` is false from Glamsterdam.

By the [schema][result], a simulated block omits its slot when its parent has none.

[result]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/execute.yaml#L143-L146
-/
def simulatedHash {fork : Fork} (slot : Bool) (header : Header fork) :
    Except Serialization.Rlp.RlpError Hash32 :=
  -- With a slot, or before Glamsterdam, the hash of a real header.
  if slot ∨ fork < .glamsterdam then header.hash
  -- Without it, `KEC` of the RLP list of the other fields.
  else Cryptography.Hash.Keccak.keccak256 <$>
    Serialization.Rlp.encode (withoutSlot (Serialization.Rlp.Codec.toItem header))

/-- The state after the overrides of a block at `fork`.

From Spurious Dragon, an override creates no account that it leaves empty, as the fixtures show.

An account is empty when it has no nonce, no balance, no code and no storage. -/
def overrideState (fork : Fork) (before : State) (overrides : List (Address × AccountOverride)) :
    State :=
  let s := applyOverrides before overrides
  -- EthLib's choice: before Spurious Dragon, which brings EIP-161, an override may leave it empty.
  if fork < .spuriousDragon then s
  -- From it, an account that the override created and left empty is removed, as the fixtures show.
  else overrides.foldl (init := s) fun s (a, _) =>
    match before.accounts[a]?, s.accounts[a]? with
    | none, some account =>
      if account.nonce = 0 ∧ account.balance = 0 ∧ account.codeHash = State.EMPTY_CODE_HASH ∧
          (s.storage.getD a ∅).isEmpty then
        { s with accounts := s.accounts.erase a, storage := s.storage.erase a }
      else s
    | _, _ => s

/-- The precompile that a call to each address runs, after the moves of a block.

A moved precompile runs at its new address, and its old address runs none. -/
def movedPrecompiles (moves : List (Address × Address)) (a : Address) : Option Address :=
  match moves.find? (·.2 == a) with
  -- A new address runs the precompile that moved there, the first one if two did, EthLib's choice.
  | some (from_, _) => some from_
  -- An address that a precompile left runs none; any other runs its own.
  | none => if moves.any (·.1 == a) then none else some a

/-- The precompile that a call to each address runs, after the overrides of a block.

The [state override schema][schema] says that such code replaces the precompile.

It also says that a move comes before the code.

So, by EthLib's reading, code at the address that a precompile moved to replaces it too.

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/execute.yaml -/
def simulatedPrecompiles (overrides : List (Address × AccountOverride)) (a : Address) :
    Option Address :=
  -- The moves of precompiles in the overrides apply first.
  --
  -- Then an address whose code the overrides set runs that code and no precompile.
  if overrides.any fun (b, o) => b == a && o.code.isSome then none
  -- Any other address runs the precompile that the moves leave at it, if any.
  else movedPrecompiles (precompileMoves overrides) a

/-- The rules that a simulation lifts.

The cap at `2^32 - 1` on the gas limit never applies.

Without validation, the nonce check and the caps at `2^24` of EIP-7825 and EIP-8037 do not apply.

Without validation, a zero fee cap waives the fee for its gas or blob gas.

With `precompileCode`, a precompile address runs its precompile even over a delegation. -/
def simulateLifted (validation precompileCode : Bool) : LiftedRules :=
  { nonce := !validation, gasCap := !validation, totalGasCap := true, zeroFee := !validation
    precompilesOverDelegations := precompileCode }

/-- Whether the overrides set code at an address that holds a precompile at some fork.

Such code stays in the state of the later blocks, where the precompile runs again. -/
def setsPrecompileCode (overrides : List (Address × AccountOverride)) : Bool :=
  overrides.any fun (a, o) => o.code.isSome && (Evm.Precompiles.addedAt a.toU256.toNat).isSome

/-! ## The defaults of a call -/

/-- The gas limit of a call that names none, after the gas `used` of the earlier calls of its block.

It is at most the gas `budget` that the simulation has left. -/
def defaultCallGas (fork : Fork) (validation : Bool) (gasLimit : Nat) (used : BlockGas)
    (budget : Nat) : Nat :=
  let left :=
    -- From Glamsterdam with validation: the largest gas limit that the block can still include.
    if fork ≥ .glamsterdam ∧ validation then
      let execution := gasLimit - used.execution
      let state := gasLimit - used.state
      -- That gas limit is:
      --
      -- - the state gas left, when the execution gas left is at least `2^24`;
      -- - else the smaller of the two.
      if TX_MAX_GAS_LIMIT ≤ execution then state else min execution state
    -- From Fusaka to BPO5 with validation, EthLib's choice: at most `2^24`, the cap of EIP-7825.
    --
    -- The notes give the gas left, which a call above that cap could not use with validation.
    else if fork ≥ .fusaka ∧ fork < .glamsterdam ∧ validation then
      min TX_MAX_GAS_LIMIT (gasLimit - used.gasUsed)
    -- Else the gas limit of the block minus the gas that the block has used, as the notes say.
    --
    -- Without validation, EthLib lifts the cap of EIP-7825, so this holds from Fusaka to BPO5 too.
    --
    -- The notes say that such a simulation behaves like a call, which ignores that cap.
    else gasLimit - used.gasUsed
  -- Never above the budget that the simulation has left.
  min left budget

/-- Fill one call of a simulated block, run it under the hash guard, and charge its gas. -/
def fillCall {fork : Fork} (env : BlockEnvironment fork) (validation precompileCode : Bool)
    (precompiles : Address → Option Address)
    (acc : BodyOutput fork × List (Transaction × Address) × Nat)
    (indexed : GenericTransaction × Nat) :
    Except RpcError (BodyOutput fork × List (Transaction × Address) × Nat) := do
  let lifted := simulateLifted validation precompileCode
  let (before, filled, budget) := acc
  let (call, index) := indexed
  let sender := call.sender.getD (Vector.replicate 20 0)
  -- Before London a call without a type or a fee cap is legacy, or type 1 with an access list.
  let call := if fork < .london ∧ call.type.isNone ∧ call.simulateKind = .feeMarket ∧
      call.maxFeePerGas.isNone ∧ call.maxPriorityFeePerGas.isNone then
      { call with
        type := some (if fork ≥ .berlin ∧ call.accessList.isSome then TxType.accessList
          else .legacy).toByte }
    else call
  -- The nonce of the sender after the earlier calls, and the default gas of the call.
  let nonce := ((TransactionState.ofBlock before.block).getAccount sender).nonce.toNat
  let gas := defaultCallGas fork validation env.gasLimit before.gas budget
  let call := call.withDefaults nonce gas
  -- A blob fee cap on a call without blobs is dropped, as the fixtures show.
  let call := if call.kind = some .blob then call else { call with maxFeePerBlobGas := none }
  -- The notes say that a simulation cannot exceed its global gas limit over its lifespan.
  --
  -- They do not say what a call that names more gas than the budget left gets.
  --
  -- EthLib's choice, with validation: code -38026 before the call runs, and before its checks.
  --
  -- Validation checks the call as the request names it, so its gas is not changed.
  let named := call.gas.getD gas
  if validation then
    ensure (named ≤ budget) (clientLimitExceeded.toRpcError (some "gas budget exceeded"))
  -- Without validation: a named gas above the budget left is lowered to it, as the default is.
  let limit := min named budget
  let tx ← call.toTransaction env.chainId (call.nonce.getD nonce) limit
    (call.maxFeePerGas.getD 0)
  -- The call runs as a transaction from its given sender, with no signature.
  --
  -- It stops when BLOCKHASH reads a hash of its window that the node does not hold.
  let after ← (applyTransactionWith hashGuardedBody env index before tx
    { senders := fun _ => some sender, precompiles, lifted }).mapError simulateBlockError
  -- The gas that the call used comes off the global budget, as the notes say.
  --
  -- The gas limit is at most the budget left, so this check guards the subtraction only.
  let used := after.cumulativeGasUsed - before.cumulativeGasUsed
  ensure (used ≤ budget) (clientLimitExceeded.toRpcError (some "gas budget exceeded"))
  return (after, filled ++ [(tx, sender)], budget - used)

/-- The calls of a block filled with their defaults, as unsigned transactions with their senders.

The gas that each call uses comes off the `budget` of the simulation, which is returned.

`body` is the block after its first system calls. -/
def fillCalls {fork : Fork} (env : BlockEnvironment fork) (validation precompileCode : Bool)
    (precompiles : Address → Option Address) (body : BodyState) (budget : Nat)
    (calls : List GenericTransaction) :
    Except RpcError (List (Transaction × Address) × Nat) := do
  let (_, filled, budget) ← calls.zipIdx.foldlM (fillCall env validation precompileCode precompiles)
    (⟨body, .zero, 0, [], [], []⟩, [], budget)
  return (filled, budget)

/-! ## The blocks -/

/-- A simulated block, with the sender and the result of each of its transactions. -/
structure SimulatedBlock where
  /-- The block, its hash, the state after it, its receipts and its logs. -/
  record : BlockRecord
  /-- Whether the block has a slot, which it omits from Glamsterdam when false. -/
  slot : Bool
  /-- The sender of each transaction, in order. -/
  senders : List Address
  /-- The result of each transaction, in order. -/
  results : List TransactionResult

/-- Simulate a block at `fork` with its number, its time and its request, on a chain.

The block `base` is the base block of the simulation, and `budget` the gas that it has left.

`precompileCode` says whether an earlier block of the request set code at a precompile address.

It returns the chain after the block, the gas left, and the block. -/
def simulateBlock (chain : BlockChain) (base : RecentBlock) (fork : Fork) (number time : Nat)
    (request : BlockStateCall) (validation precompileCode : Bool) (budget : Nat) :
    Except RpcError (BlockChain × Nat × SimulatedBlock) := do
  let some parent := chain.recent.getLast? | throw (callInternalError "no parent block")
  -- The header holds the excess blob gas in 64 bits, so a larger excess builds no block.
  let excess := childExcessBlobGas chain.config fork parent.header number time
  ensure (excess < 2 ^ 64) (callInternalError "the excess blob gas is 2^64 or more")
  -- The first block follows the base, and each later one a simulated block.
  --
  -- So a block has a slot exactly when the base has one, from Glamsterdam.
  let slot := decide (.glamsterdam ≤ base.fork)
  let parentHash ← (simulatedHash slot parent.header).mapError fun _ =>
    BlockRecord.encodingError "parent hash"
  -- BLOCKHASH reads that hash for the parent where it differs from the hash of a real header.
  let lastHash := if slot ∨ parent.fork < .glamsterdam then none else some parentHash
  let o := request.blockOverrides
  let header : Header fork :=
    simulatedHeader chain.config fork base parent parentHash number time o validation
  -- The overrides of the accounts change the state before the block.
  --
  -- So they are not in its access list.
  let chain := { chain with state := overrideState fork chain.state request.stateOverrides }
  -- The notes compute the base fee per blob gas in both modes, unless the request sets it.
  let blobGasPrice := o.blobBaseFee
  let precompiles := simulatedPrecompiles request.stateOverrides
  let hashes ← (recentHashes chain.recent).mapError simulateBlockError
  let blockHashes := ({ parentHash := lastHash } : BodyOverrides).blockHashes hashes
  let env := blockEnvironment chain.config blockHashes header blobGasPrice
  let start ← (daoTransfer chain.config fork number ⟨chain.state, ∅, ∅, ∅, ∅⟩).mapError
    simulateBlockError
  let body ← (startSystemCalls env parentHash (.init start)).mapError fun _ =>
    callInternalError "the system calls aborted"
  -- The calls with their defaults, then the body of a real block with the overrides.
  let (filled, budget) ←
    fillCalls env validation precompileCode precompiles body budget request.calls
  let senders := filled.map (·.2)
  -- Without validation, the block access list need not fit the gas limit, as a fixture shows.
  let overrides : BodyOverrides :=
    { senders := (senders[·]?), precompiles, lifted := simulateLifted validation precompileCode
      enforceItemCap := validation, parentHash := lastHash }
  let block : Block fork Transaction :=
    ⟨header, filled.map (·.1), [], fun _ => o.withdrawals.getD []⟩
  let result ← (runBody chain block overrides blobGasPrice).mapError simulateBlockError
  -- The header takes the fields that the run of the body gives.
  let block := { block with header := fillHeader header result.output result.roots }
  let hash ← (simulatedHash slot block.header).mapError fun _ =>
    BlockRecord.encodingError "block hash"
  let record : BlockRecord :=
    { fork, block, hash, postState := result.postState, receipts := result.output.receipts
      logs := result.output.logs }
  return (chain.addBlock block result.postState, budget,
    { record, slot, senders, results := result.output.transactionResults })

/-- A simulated block with other transactions in place of its calls, with their root.

Such transactions can be the signed form of the calls, which a real block needs. -/
def SimulatedBlock.withTransactions (b : SimulatedBlock) (txs : List Transaction)
    (root : Hash32) : Block b.record.fork Transaction :=
  { b.record.block with
    header := { b.record.block.header with transactionsRoot := root }
    transactions := txs }

/-- What a simulation carries from one block to the next. -/
structure SimulateStep where
  /-- The chain after the last block. -/
  chain : BlockChain
  /-- The gas that the simulation has left. -/
  budget : Nat
  /-- The number of the last block. -/
  number : Nat
  /-- The time of the last block. -/
  time : Nat
  /-- The blocks so far, gap blocks included. -/
  blocks : List SimulatedBlock
  /-- Whether a block so far set code at a precompile address. -/
  precompileCode : Bool := false

/-- Simulate a block of the request after the empty blocks that fill the gap before it. -/
def SimulateStep.simulateNextBlock (config : ChainConfig) (base : RecentBlock) (validation : Bool)
    (blockTime : Nat) (s : SimulateStep) (planned : PlannedBlock × Fork) :
    Except RpcError SimulateStep := do
  let (b, fork) := planned
  -- The empty blocks of the gap first, a block time apart, each at its own fork.
  let gaps := (List.range b.gap).map fun k => (s.number + 1 + k, s.time + blockTime * (k + 1))
  let s ← gaps.foldlM (init := s) fun s (number, time) => do
    let some fork := config.activeFork number time
      | throw (callInternalError "no fork for the block")
    let (chain, budget, block) ←
      simulateBlock s.chain base fork number time {} validation s.precompileCode s.budget
    return { s with chain, budget, number, time, blocks := s.blocks ++ [block] }
  let (chain, budget, block) ← simulateBlock s.chain base fork b.number b.time b.request
    validation s.precompileCode s.budget
  -- Code that the overrides set at a precompile address stays for the later blocks.
  return { chain, budget, number := b.number, time := b.time, blocks := s.blocks ++ [block]
           precompileCode := s.precompileCode || setsPrecompileCode b.request.stateOverrides }

/-- The blocks of a simulation on top of the block that `p` names, gap blocks included.

The base block must be canonical, so that the hashes before each block are those of its chain. -/
def ChainView.simulateBlocks (v : ChainView) (payload : SimulatePayload) (p : BlockParam)
    (choices : SimulateChoices) : Except RpcError (List SimulatedBlock) := do
  let plan ← v.planSimulate payload p choices
  let some i := v.canonical.findFinIdx? (·.hash == plan.base.hash)
    | throw (invalidInput.toRpcError (some "base block not canonical"))
  let start : SimulateStep :=
    { chain := v.chainAt i i.2, budget := choices.gasCap
      number := plan.base.block.header.number, time := plan.base.block.header.timestamp.toNat
      blocks := [] }
  -- Each block follows the canonical block that the chain ends with, so its slot follows that one.
  let s ← plan.blocks.foldlM
    (SimulateStep.simulateNextBlock v.config v.canonical[i].recent payload.validation
      choices.blockTime) start
  return s.blocks

/-! ## The call results -/

namespace SimulateCode

/-- The code of a call that fails for a reason other than a revert. -/
def callFailed : ErrorCode := ⟨-32015, "Execution error"⟩

end SimulateCode

/-- The error of a call that failed with `e`, with `output` the output of its message.

A revert has the code 3, with that output as its data.

Any other error has the code `-32015`, whose message the source leaves to the client. -/
def callResultError (e : Evm.EvmError) (output : ByteArray) : RpcError :=
  match e with
  | .revert => revertError output
  | _ => SimulateCode.callFailed.toRpcError

/-- The result of a call as JSON, from its result, its gas used and its logs. -/
def callResultJson (result : TransactionResult) (gasUsed : Nat) (logs : List LogInfo) : Json :=
  -- The gas before the refund is the `maxUsedGas` of the source.
  let common := [("logs", listJson (logInfoJson false) logs), ("gasUsed", quantityJson gasUsed),
    ("maxUsedGas", quantityJson result.gasBeforeRefund)]
  -- The status follows the error, at every fork.
  match result.error with
  -- A call that succeeds has the status `0x1` and returns the output of its message.
  | none =>
    Json.mkObj ([("returnData", dataJson result.output.toList)] ++ common ++
      [("status", quantityJson 1)])
  -- A call that fails has the status `0x0`, no return data, no logs, and its error.
  | some e =>
    Json.mkObj ([("returnData", dataJson [])] ++ common ++
      [("status", quantityJson 0), ("error", rpcErrorJson (callResultError e result.output))])

/-- The logs that a call reports, from its receipt and its result.

With transfers traced, they are the logs that a simulation reports.

Without traced transfers, they are the logs of the receipt. -/
def callLogs {fork : Fork} (trace : Bool) (receipt : Receipt fork) (result : TransactionResult) :
    List Log :=
  -- Before Glamsterdam, traced transfers add a log from `0xee…ee` for each move of ether.
  --
  -- A move of 0 wei or by CALLCODE adds none, and from Glamsterdam neither does a move to itself.
  if trace then result.simulatedLogs else receipt.logs

/-- The number of logs that the calls before `index` report, with transfers traced or not. -/
def SimulatedBlock.firstLog (b : SimulatedBlock) (trace : Bool) (index : Nat) : Nat :=
  (((b.record.receipts.zip b.results).take index).map fun (receipt, result) =>
    (callLogs trace receipt.2 result).length).sum

/-- The log objects that the call at `index` reports, with the hash `hash` of its transaction. -/
def SimulatedBlock.callLogInfos (b : SimulatedBlock) (trace : Bool) (index : Nat) (hash : Hash32)
    (receipt : Receipt b.record.fork) (result : TransactionResult) : List LogInfo :=
  b.record.logInfos index (b.firstLog trace index) hash (callLogs trace receipt result)

/-- The results of the calls of a simulated block as JSON, in order.

The logs of a call are numbered among all the logs that the calls of the block report.

With transfers traced, before Glamsterdam, each move of ether adds a log.

The body gives one result per receipt, so no call is left out. -/
def SimulatedBlock.callsJson (b : SimulatedBlock) (trace : Bool := false) :
    Except RpcError Json := do
  let r := b.record
  let calls := (r.block.transactions.zip (r.receipts.zip b.results)).zipIdx
  let items ← calls.mapM fun ((tx, (_, receipt), result), index) => do
    let hash ← (transactionHash tx).mapError fun _ => BlockRecord.encodingError "transaction hash"
    let logs := b.callLogInfos trace index hash receipt result
    return callResultJson result (receipt.cumulativeGasUsed - r.gasBefore index) logs
  return .arr items.toArray

/-- The size of a simulated block: that of its RLP form, without the slot of a block without one.
-/
def SimulatedBlock.size (b : SimulatedBlock) : Except RpcError Nat := do
  let r := b.record
  if b.slot ∨ r.fork < .glamsterdam then r.size else
  -- The header is the first item of the block, as in its RLP form.
  let block ← (bodyItems r.block).mapError fun _ => BlockRecord.encodingError "block"
  let item := match block.toItem with
    | .list (header :: rest) => .list (withoutSlot header :: rest)
    | item => item
  ((·.size) <$> Serialization.Rlp.encode item).mapError fun _ => BlockRecord.encodingError "block"

/-- The objects of the transactions of a simulated block, in order, with their given senders.

Without validation, a call with a fee cap of 0 reports a gas price of 0, which it paid. -/
def SimulatedBlock.transactionInfos (b : SimulatedBlock) (validation : Bool) :
    Except RpcError (List TransactionInfo) :=
  let r := b.record
  (r.block.transactions.zip b.senders).zipIdx.mapM fun ((tx, sender), index) => do
    let hash ← (transactionHash tx).mapError fun _ => BlockRecord.encodingError "transaction hash"
    return { blockHash := r.hash, blockNumber := r.block.header.number
             blockTimestamp := r.block.header.timestamp.toNat, index, sender, hash
             gasPrice := effectiveGasPrice
               (if !validation && tx.maxFeePerGas == 0 then 0 else r.baseFee) tx, tx }

/-- A simulated block as a block object, with the objects of its transactions when asked for.

It also holds the results of its calls, with traced transfers when asked for. -/
def SimulatedBlock.json (b : SimulatedBlock) (full validation : Bool) (trace : Bool := false) :
    Except RpcError Json := do
  let r := b.record
  let size ← b.size
  let transactions ← if full then listJson transactionInfoJson <$> b.transactionInfos validation
    else listJson hash32Json <$> r.transactionHashes
  let calls ← b.callsJson trace
  -- A block without a slot omits the field, by the schema.
  let header := (headerFields r.hash r.block.header).filter fun (name, _) =>
    b.slot || name != "slotNumber"
  return Json.mkObj (header ++ blockFields size [] transactions r.block.withdrawals ++
    [("calls", calls)])

/-- The answer of `eth_simulateV1`: the simulated blocks, gap blocks included. -/
def ChainView.simulate (v : ChainView) (payload : SimulatePayload) (p : BlockParam)
    (choices : SimulateChoices) : Except RpcError Json := do
  let blocks ← v.simulateBlocks payload p choices
  let full := payload.returnFullTransactions
  return .arr (← blocks.mapM (·.json full payload.validation payload.traceTransfers)).toArray

end EthLib.Execution.Rpc
