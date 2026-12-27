module

public import EthLib.Base.List
public import EthLib.Execution.Rpc.Call
public import EthLib.Execution.Rpc.Json

/-!
# `Execution.Rpc.Simulate`

The request of `eth_simulateV1` of [`execute.yaml`][method], and its checks before the execution.

The method runs calls in a sequence of blocks on top of a base block, `latest` by default.

The [schemas][schema], the [notes][notes] and the fixtures fix the request and its codes.

The schema requires at least one block.

The rule of 64 bits on a computed number or time follows [the notes][bounds].

[method]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/execute.yaml
[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/execute.yaml
[notes]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/docs-api/docs/ethsimulatev1-notes.mdx
[bounds]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/docs-api/docs/ethsimulatev1-notes.mdx#L103
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Serialization.JsonRpc
open EthLib.Execution.Blocks (Withdrawal)
open EthLib.Execution.State (State Account EMPTY_ACCOUNT)
open EthLib.Execution.Transactions (precompileAddresses TxType)
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-! ## The request -/

/-- The fields of the header of a simulated block that a request overrides. -/
structure BlockOverrides where
  /-- The number of the block. -/
  number : Option Nat := none
  /-- The randomness of the beacon chain. -/
  prevRandao : Option Bytes32 := none
  /-- The time of the block. -/
  time : Option Nat := none
  /-- The gas limit of the block. -/
  gasLimit : Option Nat := none
  /-- The recipient of the priority fees. -/
  feeRecipient : Option Address := none
  /-- The base fee per gas. -/
  baseFeePerGas : Option U256 := none
  /-- The withdrawals of the block. -/
  withdrawals : Option (List Withdrawal) := none
  /-- The base fee per blob gas. -/
  blobBaseFee : Option Nat := none

/-- The new storage of an account: every slot, or only some slots. -/
inductive StorageOverride where
  /-- The whole storage: these slots, and zero everywhere else. -/
  | full (slots : List (Bytes32 × U256))
  /-- These slots, and the other slots unchanged. -/
  | diff (slots : List (Bytes32 × U256))

/-- The override of an account. -/
structure AccountOverride where
  /-- The nonce of the account. -/
  nonce : Option UInt64 := none
  /-- The balance of the account. -/
  balance : Option U256 := none
  /-- The code of the account. -/
  code : Option ByteArray := none
  /-- The address that receives the precompile at this address. -/
  movePrecompileToAddress : Option Address := none
  /-- The storage of the account, from `state` or `stateDiff`. -/
  storage : Option StorageOverride := none

/-- One block of the request: its overrides and its calls. -/
structure BlockStateCall where
  /-- The fields of the header that the request overrides. -/
  blockOverrides : BlockOverrides := {}
  /-- The accounts that the request overrides, each address at most once. -/
  stateOverrides : List (Address × AccountOverride) := []
  /-- The calls of the block. -/
  calls : List GenericTransaction := []

/-- The first parameter of the method. -/
structure SimulatePayload where
  /-- The blocks to simulate. -/
  blockStateCalls : List BlockStateCall
  /-- Whether ether transfers are added to the logs. -/
  traceTransfers : Bool := false
  /-- Whether the calls are validated as transactions of a block. -/
  validation : Bool := false
  /-- Whether the blocks carry full transactions rather than their hashes. -/
  returnFullTransactions : Bool := false

/-- The keys of the schema of block overrides, the properties of [`BlockOverrides`][schema].

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/execute.yaml#L104-L137 -/
def blockOverrideKeys : List String :=
  ["number", "prevRandao", "time", "gasLimit", "feeRecipient", "baseFeePerGas", "withdrawals",
    "blobBaseFee"]

/-- The keys of the schema of an account override, the properties of [`AccountOverride`][schema].

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/execute.yaml#L65-L96 -/
def accountOverrideKeys : List String :=
  ["nonce", "balance", "code", "movePrecompileToAddress", "state", "stateDiff"]

/-- Block overrides, with only the keys of their schema. -/
def blockOverrides (j : Json) : Read BlockOverrides := do
  onlyKeys "blockOverrides" blockOverrideKeys j
  let fs ← fields "blockOverrides" j
  let opt {α : Type} (name : String) (f : String → Json → Read α) : Read (Option α) :=
    (fs.lookup name).mapM (f name)
  return {
    number := ← opt "number" fun what => quantity what 64
    prevRandao := ← opt "prevRandao" bytes32
    time := ← opt "time" fun what => quantity what 64
    gasLimit := ← opt "gasLimit" fun what => quantity what 64
    feeRecipient := ← opt "feeRecipient" address
    baseFeePerGas := ← opt "baseFeePerGas" uint256
    withdrawals := ← opt "withdrawals" fun what j => do
      let withdrawals ← array what withdrawal j
      -- The schema `Withdrawals` allows at most 16 withdrawals:
      --
      -- https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/withdrawal.yaml#L26
      if 16 < withdrawals.length then reject s!"{what}: more than 16 withdrawals"
      return withdrawals
    blobBaseFee := ← opt "blobBaseFee" fun what => quantity what 64 }

/-- The slots of a storage override: each 32-byte key with its word, and no key twice. -/
def storageSlots (what : String) (j : Json) : Read (List (Bytes32 × U256)) := do
  let .obj kvs := j | reject s!"{what}: not an object"
  let slots ← kvs.toList.mapM fun (key, value) => do
    let key ← fixedBytes "slot" 32 (.str key) (upper := true)
    return (key, U256.fromBeBytes (← hash32 "slot value" value))
  unless (Base.firstRepeated (slots.map (·.1))).isNone do reject s!"{what}: a slot twice"
  return slots

/-- Whether an object has a key, whatever its value, `null` included. -/
def hasKey (j : Json) (name : String) : Bool :=
  match j with
  | .obj kvs => kvs.toList.any (·.1 == name)
  | _ => false

/-- An account override, with only the keys of its schema, and not both `state` and `stateDiff`.

The two keys are rejected together even when one of them is `null`, as the schema does. -/
def accountOverride (j : Json) : Read AccountOverride := do
  onlyKeys "account override" accountOverrideKeys j
  if hasKey j "state" && hasKey j "stateDiff" then
    reject "account override: both state and stateDiff"
  let fs ← fields "account override" j
  let opt {α : Type} (name : String) (f : String → Json → Read α) : Read (Option α) :=
    (fs.lookup name).mapM (f name)
  let full ← opt "state" storageSlots
  let diff ← opt "stateDiff" storageSlots
  let storage := match full, diff with
    | some slots, _ => some (StorageOverride.full slots)
    | none, some slots => some (StorageOverride.diff slots)
    | none, none => none
  return {
    nonce := ← opt "nonce" uint64
    balance := ← opt "balance" uint256
    code := ← opt "code" bytes
    movePrecompileToAddress := ← opt "movePrecompileToAddress" address
    storage }

/-- The account overrides of a block, by address, with no address twice. -/
def stateOverrides (j : Json) : Read (List (Address × AccountOverride)) := do
  let .obj kvs := j | reject "stateOverrides: not an object"
  let overrides ← kvs.toList.mapM fun (name, value) => do
    return (← address "address" (.str name), ← accountOverride value)
  unless (Base.firstRepeated (overrides.map (·.1))).isNone do
    reject "stateOverrides: an address twice"
  return overrides

/-- The keys of a call that EthLib reads: those of [`GenericCallTransaction`][schema], and one.

The authorization list of EIP-7702 is the one, which the [fixtures][fixture] send in a call.

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/execute.yaml#L242-L318
[fixture]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/tests/eth_simulateV1/ethSimulate-missing-authority-not-created-by-later-call.io
-/
def genericCallTransactionKeys : List String :=
  ["type", "nonce", "to", "from", "gas", "value", "input", "gasPrice", "maxPriorityFeePerGas",
    "maxFeePerGas", "maxFeePerBlobGas", "accessList", "blobVersionedHashes", "authorizationList"]

/-- A call of a block, by the schema [`GenericCallTransaction`][schema].

It ignores any key outside `genericCallTransactionKeys`.

[schema]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/execute.yaml#L242-L318
-/
def genericCallTransaction (j : Json) : Read GenericTransaction := do
  -- The schema sets no `additionalProperties: false`, so a key that it does not name is allowed.
  let fs := (← fields "transaction" j).filter (genericCallTransactionKeys.contains ·.1)
  -- The keys left are keys of a call request, read as `eth_call` reads them.
  let tx ← genericTransaction (Json.mkObj fs)
  let opt (name : String) (bits : Nat) : Read (Option Nat) :=
    (fs.lookup name).mapM (quantity name bits)
  -- The schema bounds the numbers: `uint64` for the nonce and the gas, `uint256` for the others.
  return { tx with
    nonce := ← opt "nonce" 64
    gas := ← opt "gas" 64
    value := ← opt "value" 256
    gasPrice := ← opt "gasPrice" 256
    maxPriorityFeePerGas := ← opt "maxPriorityFeePerGas" 256
    maxFeePerGas := ← opt "maxFeePerGas" 256
    maxFeePerBlobGas := ← opt "maxFeePerBlobGas" 256 }

/-- One block of the request. -/
def blockStateCall (j : Json) : Read BlockStateCall := do
  let fs ← fields "block state call" j
  return {
    blockOverrides := ← ((fs.lookup "blockOverrides").mapM blockOverrides).map (·.getD {})
    stateOverrides := ← ((fs.lookup "stateOverrides").mapM stateOverrides).map (·.getD [])
    calls := ← ((fs.lookup "calls").mapM (array "calls" genericCallTransaction)).map (·.getD []) }

/-- The first parameter of the method, with each flag `false` when absent.

The block list is nonempty, as [the schema][block-list] requires.

[block-list]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/execute.yaml#L29-L33
-/
def simulatePayload (j : Json) : Read SimulatePayload := do
  let fs ← fields "payload" j
  let flag (name : String) : Read Bool := ((fs.lookup name).mapM (bool name)).map (·.getD false)
  let blocks ← array "blockStateCalls" blockStateCall (← field "payload" fs "blockStateCalls")
  if blocks.isEmpty then reject "blockStateCalls: empty array"
  return {
    blockStateCalls := blocks
    traceTransfers := ← flag "traceTransfers"
    validation := ← flag "validation"
    returnFullTransactions := ← flag "returnFullTransactions" }

/-! ## The defaults of a call -/

namespace GenericTransaction

/-- The type of a call of a simulation that names none, in place of the kind its fields imply. -/
def simulateKind (tx : GenericTransaction) : TxType :=
  -- The source is silent on the kinds that type 2 cannot carry: EthLib makes authorizations type 4.
  if tx.authorizationList.any (!·.isEmpty) then .setCode
  -- Blob hashes make type 3, as the fixtures show, and a blob fee cap alone does not.
  else if tx.blobVersionedHashes.any (!·.isEmpty) then .blob
  -- EthLib's choice: a gas price makes type 0, or type 1 with an access list.
  else if tx.gasPrice.isSome then if tx.accessList.isSome then .accessList else .legacy
  -- Else type 2, as the notes say.
  else .feeMarket

/-- A call of a simulation with its defaults filled in. -/
def withDefaults (tx : GenericTransaction) (nonce gas : Nat) : GenericTransaction :=
  -- Each field that the call omits takes its default.
  --
  -- The other fields keep their defaults of a call: no value, no data and no fee.
  { tx with
    -- The type of the call, else that of a simulation, as the byte of the field.
    type := some (tx.type.getD tx.simulateKind.toByte)
    -- The nonce of the sender, its default included, after the earlier calls.
    nonce := some (tx.nonce.getD nonce)
    -- The gas that the block has left.
    gas := some (tx.gas.getD gas)
    -- The zero address, as the notes say.
    sender := some (tx.sender.getD (Vector.replicate 20 0)) }

end GenericTransaction

/-! ## The sequence of blocks -/

/-- The choices that the source leaves to the node, for a simulation. -/
structure SimulateChoices where
  /-- The seconds from a block to the next one, when the request gives no time.

  The [schema of the time][time] takes the block time of the network, 12 seconds on Mainnet.

  [time]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/schemas/execute.yaml#L118-L121
  -/
  blockTime : Nat := 12
  /-- The block time is positive, so the gap blocks have increasing times. -/
  blockTime_pos : 0 < blockTime := by decide
  /-- The most blocks of a simulation, gap blocks included. -/
  maxBlocks : Nat := 256
  /-- The gas budget of a whole simulation, which each call spends and which bounds its gas limit.

  The fixtures take 50,000,000. -/
  gasCap : Nat := 50000000

/-- A block of the request, with its number, its time and the empty blocks before it. -/
structure PlannedBlock where
  /-- The number of empty blocks that fill the gap before it. -/
  gap : Nat
  /-- The number of the block. -/
  number : Nat
  /-- The time of the block. -/
  time : Nat
  /-- The block of the request. -/
  request : BlockStateCall

/-- The blocks of the request after a block of the given number and time.

A number above the next one leaves a gap, which empty blocks fill a block time apart. -/
def planBlocks (blockTime number time : Nat) : List BlockStateCall → List PlannedBlock
  | [] => []
  | c :: cs =>
    -- The number of the overrides, else the next number.
    let n := c.blockOverrides.number.getD (number + 1)
    -- The blocks skipped before it, which empty blocks fill.
    let gap := n - (number + 1)
    -- The time of the overrides, else one block time after the last block of the gap.
    let t := c.blockOverrides.time.getD (time + blockTime * (gap + 1))
    ⟨gap, n, t, c⟩ :: planBlocks blockTime n t cs

/-- The number and the time of every block of a plan, gap blocks included. -/
def expandBlocks (blockTime number time : Nat) : List PlannedBlock → List (Nat × Nat)
  | [] => []
  | b :: bs =>
    -- The gap blocks, a block time apart, then the block itself.
    (List.range b.gap).map (fun i => (number + 1 + i, time + blockTime * (i + 1))) ++
      (b.number, b.time) :: expandBlocks blockTime b.number b.time bs

/-- The number of blocks of a plan, gap blocks included. -/
def PlannedBlock.count (bs : List PlannedBlock) : Nat :=
  (bs.map (·.gap + 1)).sum

/-- The code of block numbers that do not increase. -/
def blockNumberOrder : ErrorCode := ⟨-38020, "Block number in sequence did not increase"⟩

/-- The code of block times that do not increase. -/
def blockTimeOrder : ErrorCode := ⟨-38021, "Block timestamp in sequence did not increase"⟩

/-- The code of a precompile moved to its own address. -/
def movePrecompileToItself : ErrorCode :=
  ⟨-38022, "MovePrecompileToAddress referenced itself in replacement"⟩

/-- The code of a limit of the node that the request exceeds. -/
def clientLimitExceeded : ErrorCode := ⟨-38026, "Client adjustable limit exceeded"⟩

/-- Check that the numbers and the times of a plan strictly increase, gap blocks included.

Each number and each time must also be below `2^64`, the bound of an override.

The plan follows a block of the given number and time. -/
def checkOrder (blockTime number time : Nat) : List PlannedBlock → Except RpcError Unit
  | [] => .ok ()
  | b :: bs => do
    -- The number increases, else code -38020.
    ensure (number < b.number)
      (blockNumberOrder.toRpcError (some s!"{b.number} <= {number}"))
    -- A block number at or above `2^64` fails with code -38020 too, as the notes require.
    --
    -- An override holds 64 bits, so no number of an override follows `2^64 - 1`.
    ensure (b.number < 2 ^ 64)
      (blockNumberOrder.toRpcError (some s!"{b.number} >= {2 ^ 64}"))
    -- The time is past that of the block before, the last gap block if any, else code -38021.
    let before := time + blockTime * b.gap
    ensure (before < b.time) (blockTimeOrder.toRpcError (some s!"{b.time} <= {before}"))
    -- A time at or above `2^64`, as a default time can be, fails with -38021, as the notes require.
    --
    -- An override holds 64 bits, so no time of an override follows `2^64 - 1`.
    ensure (b.time < 2 ^ 64) (blockTimeOrder.toRpcError (some s!"{b.time} >= {2 ^ 64}"))
    checkOrder blockTime b.number b.time bs

/-! ## The overrides of the state -/

/-- Whether an account override changes the state, which a move alone does not. -/
def AccountOverride.changesState (o : AccountOverride) : Bool :=
  o.nonce.isSome || o.balance.isSome || o.code.isSome || o.storage.isSome

/-- The storage of an account after an override of its slots. -/
def StorageOverride.apply (storage : Std.ExtTreeMap Bytes32 U256) :
    StorageOverride → Std.ExtTreeMap Bytes32 U256
  -- The slots are written as a block writes them: a slot set to zero leaves the storage.
  --
  -- A full override replaces the whole storage.
  | .full slots => State.BlockState.applySlots ∅ (.ofList slots compare)
  -- A diff override sets its slots and keeps the others.
  | .diff slots => State.BlockState.applySlots storage (.ofList slots compare)

/-- The state after the override of the account at an address.

An override that changes the state creates the account when it has none. -/
def applyAccountOverride (s : State) (a : Address) (o : AccountOverride) : State :=
  -- A move of a precompile alone leaves the state as it is.
  if o.changesState then
    -- The account, or the empty account when the address has none.
    let account := (s.getAccountOptional a).getD EMPTY_ACCOUNT
    -- Each field that the override sets replaces the field of the account.
    let account := { account with
      nonce := o.nonce.getD account.nonce
      balance := o.balance.getD account.balance
      codeHash := (o.code.map keccak256).getD account.codeHash }
    { accounts := s.accounts.insert a account
      storage := match o.storage with
        | none => s.storage
        | some st => s.storage.insert a (st.apply (s.storage.getD a ∅))
      code := match o.code with
        | none => s.code
        | some c => s.code.insert (keccak256 c) c }
  else s

/-- The state after the overrides of a block. -/
def applyOverrides (s : State) (overrides : List (Address × AccountOverride)) : State :=
  overrides.foldl (fun s (a, o) => applyAccountOverride s a o) s

/-- The moves of precompiles of a block: each moved precompile with its new address. -/
def precompileMoves (overrides : List (Address × AccountOverride)) : List (Address × Address) :=
  overrides.filterMap fun (a, o) => o.movePrecompileToAddress.map (a, ·)

/-- Check the moves of precompiles of a block at a fork. -/
def checkMoves (fork : Fork) (overrides : List (Address × AccountOverride)) :
    Except RpcError Unit :=
  -- Two moves to one address give no error, as the fixtures show.
  --
  -- The method lists no code for them.
  (precompileMoves overrides).forM fun (a, b) => do
    -- Only a precompile of the fork moves, else code -32000, as the fixtures show.
    ensure (a ∈ precompileAddresses fork)
      (invalidInput.toRpcError (some s!"account {hexString a.toList} is not a precompile"))
    -- And not to its own address, else code -38022.
    ensure (a ≠ b) movePrecompileToItself.toRpcError

/-! ## The checks before the execution -/

/-- A simulation ready to run: its base block and its blocks, each with its fork. -/
structure SimulatePlan where
  /-- The block that the simulation starts after. -/
  base : BlockRecord
  /-- The blocks of the request, each with its fork. -/
  blocks : List (PlannedBlock × Fork)

/-- The plan of a simulation on top of the block that `p` names, or the error that stops it.

It checks the base block, the limit and the order, then the fork and the moves of each block. -/
def ChainView.planSimulate (v : ChainView) (payload : SimulatePayload) (p : BlockParam)
    (choices : SimulateChoices) : Except RpcError SimulatePlan := do
  -- The base block of the request, else code -32000, as the fixtures show.
  let some base ← v.resolve p | throw (invalidInput.toRpcError (some "header not found"))
  let number := base.block.header.number
  let time := base.block.header.timestamp.toNat
  let blocks := planBlocks choices.blockTime number time payload.blockStateCalls
  -- At most the blocks that the node allows, else code -38026.
  --
  -- EthLib's choice: gap blocks count, which the notes leave open.
  ensure (PlannedBlock.count blocks ≤ choices.maxBlocks)
    (clientLimitExceeded.toRpcError (some "too many blocks"))
  -- Numbers and times that strictly increase and stay below `2^64`, else code -38020 or -38021.
  checkOrder choices.blockTime number time blocks
  let blocks ← blocks.mapM fun b => do
    -- The fork of each block, at its number and its time.
    let some fork := v.config.activeFork b.number b.time
      | throw (callInternalError "no fork for the block")
    -- The moves of precompiles of the block.
    checkMoves fork b.request.stateOverrides
    return (b, fork)
  return { base, blocks }

end EthLib.Execution.Rpc
