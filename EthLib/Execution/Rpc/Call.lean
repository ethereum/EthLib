module

public import EthLib.Base.Uint64
public import EthLib.Execution.Rpc.GenericTransaction
public import EthLib.Execution.Rpc.Raw
public import EthLib.Execution.Transactions.Process

/-!
# `Execution.Rpc.Call`

The method `eth_call`: a message call on the state after a block.

The call runs the message of its transaction as the state transition runs it, but commits nothing.

Source: [`execute.yaml`][execute], at commit `074c220` of execution-apis: the method.

[execute]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/execute.yaml
-/

@[expose] public section

namespace EthLib.Execution.Rpc

open Lean (Json)
open EthLib.Base
open EthLib.Serialization.JsonRpc
open EthLib.Execution.Evm
open EthLib.Execution.Blocks (blockEnvironment)
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Transactions

/-- A fork with a block environment at that fork, in which a call runs. -/
structure CallEnvironment where
  /-- The fork of the call. -/
  fork : Fork
  /-- The block environment of the call. -/
  blockEnv : BlockEnvironment fork

/-- At most `n` hashes of ancestors, newest first, from the hash of the newest one.

Each block that the view holds names the hash of its parent.

Past the lowest block, `older` gives the hashes of the history, newest first.

The walk stops at a block that the view does not hold. -/
def ChainView.ancestorWalk (v : ChainView) (older : List Hash32) :
    Nat → Hash32 → List BlockRecord → List Hash32
  | 0, _, _ => []
  | n + 1, hash, canonical =>
    hash :: match v.side.find? (·.hash == hash) with
      -- A block off the canonical chain names its parent.
      | some b => v.ancestorWalk older n b.block.header.parentHash canonical
      | none =>
        -- The canonical ancestors come in the order of the list, newest first.
        --
        -- So each search starts where the last one stopped.
        match canonical.dropWhile (·.hash != hash) with
        | b :: rest => v.ancestorWalk older n b.block.header.parentHash rest
        -- A block of the history: the hashes before it follow it in `older`.
        | [] =>
          match older.dropWhile (· != hash) with
          | _ :: rest => rest.take n
          | [] => []

/-- The hashes of the blocks before a block of the view, oldest first.

They are those of the `count` blocks before it, by default 256, or of all of them when fewer.

BLOCKHASH reads no further: it gets "one of the 256 most recent complete blocks".

That is the bound `a = 256` of `P(h, n, a)` in Appendix H.2 of the [Yellow Paper][yp].

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex

They are fewer when the view does not hold a block of that window, other than the oldest one. -/
def ChainView.ancestorHashes (v : ChainView) (r : BlockRecord)
    -- BLOCKHASH reads at most 256 ancestors, and block zero has none.
    --
    -- A caller that needs more, such as a call with a lower block number, gives its own count.
    (count : Nat := min 256 r.block.header.number) : List Hash32 :=
  -- The last block of the history is the parent of the lowest block.
  --
  -- Each header of the history names the block before it.
  let older := v.lowest.block.header.parentHash :: v.history.reverse.map (·.header.parentHash)
  (v.ancestorWalk older count r.block.header.parentHash v.canonical.reverse).reverse

/-- The environment of the header of a block of the view, in which a call runs by default.

The hashes before it are those of its ancestors, for a block on or off the canonical chain. -/
def ChainView.headerEnvironment (v : ChainView) (r : BlockRecord) : CallEnvironment :=
  -- The fixtures `call-callenv.io` and `call-block-hash-object.io` expect the number of the block.
  --
  -- The source fixes no other field of the environment.
  ⟨r.fork, blockEnvironment v.config (v.ancestorHashes r) r.block.header
    (verifiers := v.verifiers)⟩

/-- The choices that the source leaves to the node, for a call.

The source fixes few rules of the call, and the node makes the other choices.

Every call takes them as one structure. -/
structure CallChoices where
  /-- The fork and the environment of a call on the state after a block of the view. -/
  environment : ChainView → BlockRecord → CallEnvironment := ChainView.headerEnvironment
  /-- The gas limit of a request that names none, or none for the gas limit of the environment.

  The gas limit of the environment is that of the header by default. -/
  gasLimit : Option Nat := none
  /-- The price per gas that the code sees when the request names no fee. -/
  gasPrice : Nat := 0
  /-- The sender of a request without `from`, address zero by default. -/
  sender : Address := Vector.replicate 20 0

/-- The error of a parameter of a call that does not fit its field or its kind. -/
def callParamError (reason : String) : RpcError :=
  RpcError.invalidParams s!"transaction: {reason}"

/-- The error of a request that a rule of the method rejects, code -32000 for invalid input.

The text names no code for its rejections, and the fixtures expect -32000.

That is the code of invalid input in [EIP-1474][eip-1474], which EthLib gives them.

[eip-1474]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-1474.md#error-codes -/
def callRuleError (reason : String) : RpcError :=
  invalidInput.toRpcError (some s!"transaction: {reason}")

/-- A number of the request as a 256-bit word, or the error of a number that does not fit. -/
def callWord (what : String) (n : Nat) : Except RpcError U256 :=
  match U256.ofNat? n with
  | some word => .ok word
  | none => .error (callParamError s!"{what}: too large")

/-- A number of the request as a 64-bit integer, or the error of a number that does not fit. -/
def callUint64 (what : String) (n : Nat) : Except RpcError UInt64 :=
  match Uint64.ofNat? n with
  | some value => .ok value
  | none => .error (callParamError s!"{what}: too large")

/-- The unsigned transaction of a request, with every signature field 0.

A request is an invalid parameter when a field does not fit its kind.

So is a request whose chain is not that of the node, or with a number too large for its field.

So is a request with a type above 4, or of type 3 or 4 without a recipient.

Past their reading as bytes, the blobs, their commitments and their proofs are never checked.

They leave the result unchanged.

So the kind of a request does not limit its blobs.
-/
def GenericTransaction.toTransaction (tx : GenericTransaction) (chainId : UInt64)
    (nonce gas maxFee : Nat) : Except RpcError Transaction := do
  -- The type of the request, else the kind its fields imply; a byte of no type is invalid.
  let some kind := tx.kind | throw (callParamError "type: not a transaction type")
  -- Type 6, a frame transaction, is no request type either.
  ensure (kind ≠ .frame) (callParamError "type: not a transaction type")
  -- Types 0 and 1 pay a gas price, and types 2, 3 and 4 a fee cap.
  let priced := kind == .legacy || kind == .accessList
  -- The schema of the request ties none of its fields to its kind.
  --
  -- So the checks of kind are EthLib's.
  --
  -- Each field that the kind lacks is an invalid parameter.
  --
  -- These fields are a fee, an access list, blob hashes, a blob fee cap and authorizations.
  ensure (¬(priced && (tx.maxFeePerGas.isSome || tx.maxPriorityFeePerGas.isSome)))
    (callParamError "a fee cap needs type 2, 3 or 4")
  ensure (¬(!priced && tx.gasPrice.isSome)) (callParamError "a gas price needs type 0 or 1")
  ensure (¬(kind == .legacy && tx.accessList.isSome))
    (callParamError "an access list needs type 1 or more")
  ensure (¬(kind != .blob && (tx.blobVersionedHashes.isSome || tx.maxFeePerBlobGas.isSome)))
    (callParamError "blobs need type 3")
  ensure (¬(kind != .setCode && tx.authorizationList.isSome))
    (callParamError "authorizations need type 4")
  -- The chain ID passed in is that of the node, and any other chain is an invalid parameter.
  if let some c := tx.chainId then
    ensure (c = chainId.toNat) (callParamError "chainId: not the chain of the node")
  -- Each number must fit in 256 bits, else an invalid parameter.
  --
  -- These are the value, each fee and the fee cap, and the nonce and the gas limit.
  --
  -- The nonce is that of the sender's account.
  let nonce ← callWord "nonce" nonce
  let gas ← callWord "gas" gas
  let value ← callWord "value" (tx.value.getD 0)
  let data := tx.input.getD .empty
  let accessList := tx.accessList.getD []
  -- Each fee field that the request leaves out is 0, and the fee cap is the one passed in.
  let maxPriorityFeePerGas ← callWord "maxPriorityFeePerGas" (tx.maxPriorityFeePerGas.getD 0)
  let maxFeePerGas ← callWord "maxFeePerGas" maxFee
  let gasPrice ← callWord "gasPrice" (tx.gasPrice.getD 0)
  -- The transaction of the kind, with a signature of 0.
  if kind = .legacy then
    return .legacy { nonce, gasPrice, gas, to := tx.to, value, data, v := 0, r := 0, s := 0 }
  if kind = .accessList then
    return .accessList { chainId, nonce, gasPrice, gas, to := tx.to, value, data, accessList,
                         yParity := 0, r := 0, s := 0 }
  if kind = .feeMarket then
    return .feeMarket { chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to := tx.to,
                        value, data, accessList, yParity := 0, r := 0, s := 0 }
  -- EIP-4844 and EIP-7702: types 3 and 4 have a recipient.
  let some to := tx.to | throw (callParamError "type 3 and type 4 need a recipient")
  if kind = .blob then
    return .blob { chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value, data,
                   accessList, yParity := 0, r := 0, s := 0
                   maxFeePerBlobGas := ← callWord "maxFeePerBlobGas" (tx.maxFeePerBlobGas.getD 0)
                   blobVersionedHashes := tx.blobVersionedHashes.getD [] }
  -- A set-code transaction holds its nonce in 64 bits.
  --
  -- So type 4 also fails on a nonce of `2 ^ 64` or more.
  let nonce ← callUint64 "nonce" nonce.toNat
  return .setCode { chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value, data,
                    accessList, authorizations := tx.authorizationList.getD [], yParity := 0,
                    r := 0, s := 0 }

/-- A call ready to run: its environment, its sender, its transaction, its state and its message. -/
structure CallSetup where
  /-- The fork of the call. -/
  fork : Fork
  /-- The block environment of the call. -/
  blockEnv : BlockEnvironment fork
  /-- The sender. -/
  sender : Address
  /-- The unsigned transaction of the request. -/
  transaction : Transaction
  /-- The state after the block, with the nonce and the fee of the sender taken. -/
  state : TransactionState
  /-- The message of the transaction.

  A call to an account starts with no code, which its first frame reads. -/
  message : Message fork
  /-- The substate that the message starts from. -/
  substate : Substate

/-- The first message of a transaction once it has bought its gas, and the substate it starts from.

The sender is `sender`, the target `target`, and the code sees the price per gas `gasPrice`.

The gas past the intrinsic gas `intrinsic` splits between execution gas and a reservoir.

These are the steps that a transaction takes between buying its gas and running its message. -/
def transactionStart {fork : Fork} (env : BlockEnvironment fork) (sender target : Address)
    (gasPrice intrinsic : Nat) (tx : Transaction) (precompiles : Address → Option Address := some) :
    Except EvmError (Message fork × Substate) := do
  -- The environment of the transaction: the Yellow Paper's `I_o` is the sender, `I_p` the price.
  --
  -- Each call runs the precompile that `precompiles` assigns to its code address.
  let txEnv : TransactionEnvironment fork :=
    { origin := sender, gasPrice, blobVersionedHashes := fun _ => tx.blobHashes, precompiles }
  -- The gas past the intrinsic gas: execution gas, and from Glamsterdam a reservoir, by EIP-8037.
  let gas := allocateGas fork tx intrinsic
  let message ← transactionMessage env txEnv sender target gas.execution tx
  return ({ message with reservoir := gas.reservoir },
    startSubstate fork env.coinbase sender target tx)

/-- The error of a failure of the node itself, such as missing code in its state. -/
def callInternalError (reason : String) : RpcError :=
  internalError.toRpcError (some s!"call: {reason}")

/-- The call of a request in the environment `ce` and on the state `state`, or the error.

The state is that after a block, with any overrides, and `choices` are the choices of the node.

The error is the one that stops the call before its message.

`precompiles` gives the precompile that a call to each address runs.

The call ignores the field `type`, as the [text of the method][rules] requires.

[rules]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/eth/execute.yaml#L11-L24
-/
def prepareCallIn (tx : GenericTransaction) (ce : CallEnvironment) (state : State.State)
    (choices : CallChoices) (precompiles : Address → Option Address := some) :
    Except RpcError CallSetup :=
  -- The text of the method ignores the type of the request, so the other fields decide the kind.
  --
  -- So any type gives the answer of no type.
  let tx : GenericTransaction := { tx with type := none }
  do
    let fork := ce.fork
    -- A request that names no fee falls under a rule of the source.
    --
    -- Such a request must not fail solely because the sender cannot afford the node's default fees.
    --
    -- The rule adds that this does not waive the balance requirement for a value that is not zero.
    --
    -- So a request that names no fee pays no fee, and the code sees the price of the node's choice.
    --
    -- Its environment then has a base fee of 0, so that this price need not cover a base fee.
    --
    -- The fixture `call-callenv.io` expects that base fee of 0.
    --
    -- The fixture `call-callenv-options-eip1559.io` names a fee, and expects the header's base fee.
    --
    -- A blob fee cap alone names no fee, so such a request pays neither fee.
    let env := if tx.namesFee then ce.blockEnv else { ce.blockEnv with baseFeePerGas := fun _ => 0 }
    -- The text of the method rejects empty blob hashes, or a blob fee cap without them: -32000.
    ensure (tx.blobVersionedHashes ≠ some []) (callRuleError "blobVersionedHashes: empty")
    ensure (¬(tx.maxFeePerBlobGas.isSome ∧ tx.blobVersionedHashes.isNone))
      (callRuleError "maxFeePerBlobGas: no blobVersionedHashes")
    -- The sender of the request, else the node's choice.
    let sender := tx.sender.getD choices.sender
    -- The state after the block, with no write yet.
    let state := TransactionState.ofBlock ⟨state, ∅, ∅, ∅, ∅⟩
    let account := state.getAccount sender
    -- The gas limit of the request, else the node's choice, else that of the environment.
    --
    -- It may be above the cap on the gas of a transaction of EIP-7825, which a call ignores.
    let gas := tx.gas.getD (choices.gasLimit.getD env.gasLimit)
    -- A missing fee cap is the base fee plus the priority fee, and a missing priority fee is 0.
    let baseFee := baseFeeOf env
    let priority := tx.maxPriorityFeePerGas.getD 0
    let maxFee := tx.maxFeePerGas.getD (baseFee + priority)
    -- The unsigned transaction at the sender's nonce, with a fee cap of 0 when no fee is named.
    --
    -- The nonce of the request is not checked, as the source fixes no rule for it.
    let t ← tx.toTransaction env.chainId account.nonce.toNat gas (if tx.namesFee then maxFee else 0)
    -- A priority fee above the fee cap of types 2, 3 and 4: code 804.
    if t.type ≠ .legacy && t.type ≠ .accessList && tx.namesFee then
      ensure (priority ≤ maxFee) (priorityFeeAboveCap.toRpcError)
    -- A field whose EIP is not active at the block: code -32000, even when zero or an empty list.
    --
    -- The fields are an access list before Berlin, a fee cap or a priority fee before London.
    --
    -- They also include blob hashes before Cancun, and authorizations before Prague.
    --
    -- The kind has the fork of the latest of these fields, so its fork check covers them.
    ensure (t.typeAddedAt ≤ fork) (callRuleError "a field is not active at the fork of the block")
    -- A fee cap or a gas price below the base fee: code 806.
    ensure (¬(tx.namesFee && t.maxFeePerGas < baseFee)) feeCapBelowBaseFee.toRpcError
    -- The nonce of the sender then grows by one, which would wrap to 0 at `2^64 - 1`.
    --
    -- EthLib rejects it: a transaction from this sender fails the nonce bound of EIP-2681.
    --
    -- The code -32000 is the generic code of a rejected call.
    ensure (account.nonce < State.MAX_NONCE) (callRuleError "the nonce of the sender is 2^64 - 1")
    -- The price per gas that the code sees: the effective gas price, or the node's choice.
    let price := if tx.namesFee then effectiveGasPrice baseFee t else choices.gasPrice
    -- The sender holds the value, else code 809.
    ensure (t.value.toNat ≤ account.balance.toNat) insufficientFunds.toRpcError
    let target ← (messageTarget sender account.nonce.toNat t).mapError fun _ =>
      callInternalError "no address for the creation"
    -- A request that names a fee buys its gas as a transaction does.
    --
    -- That request pays its gas limit times its effective price per gas, and the fee of its blobs.
    --
    -- A transaction must hold the fee at its caps, but a call needs only the fee that it pays.
    --
    -- The blob fee cap is not checked against the base fee per blob gas.
    --
    -- As in a transaction, the nonce of the sender grows by one and the fee leaves its balance.
    --
    -- A request that names no fee still grows the nonce of the sender by one.
    let bought :=
      if tx.namesFee then buyGas env state sender t else state.incrementNonce fork sender
    let state ← bought.mapError fun
      | .insufficientBalance _ => insufficientFunds.toRpcError
      | _ => callInternalError "the account of the sender"
    -- The sender still holds the value once it has paid the fee, else code 809.
    ensure (t.value.toNat ≤ (state.getAccount sender).balance.toNat) insufficientFunds.toRpcError
    -- A gas limit below the intrinsic gas, or from Pectra the floor of EIP-7623: code 800.
    ensure (minimumGas fork sender t ≤ gas) intrinsicGasTooLow.toRpcError
    -- The other checks of a transaction before its block do not run.
    --
    -- They are the checks of the blobs and of the authorization list, and of a sender with code.
    --
    -- The start of the message reads no state, so it does not fail here.
    --
    -- A code that the state lacks aborts the run of the call instead.
    let (message, substate) ←
      (transactionStart env sender target price (intrinsicGas fork sender t) t precompiles).mapError
        fun _ => callInternalError "the message of the call"
    return { fork, blockEnv := env, sender, transaction := t, state, message, substate }

/-- The call of a request on the state after a block, ready to run, or the error that stops it.

The block is the one that `p` names, and `choices` are the choices of the node. -/
def ChainView.prepareCall (v : ChainView) (tx : GenericTransaction) (p : BlockParam)
    (choices : CallChoices) : Except RpcError CallSetup :=
  v.ofBlock p fun r => prepareCallIn tx (choices.environment v r) r.postState choices

/-- Run the message of a call as the state transition runs the message of a transaction.

It runs in the monad `M`, and the observer sees each event of the run of its frames.

`onAuthorizationRefund` sees the refund of the authorizations before the first frame runs.

From Glamsterdam, the gas meter also meters state gas. -/
def CallSetup.runWith {M : Type → Type} [Monad M] [MonadExceptOf EvmError M] (s : CallSetup)
    (observe : TransactionObserver M s.fork)
    (onAuthorizationRefund : Nat → M Unit := fun _ => pure ()) :
    M CallOutput :=
  let paid := paidWrites s.sender s.message.currentTarget s.transaction
  -- The call runs with the gas meter of its fork.
  withForkMeter s.fork fun Meter =>
    processMessageCallWith (Meter := Meter) observe s.blockEnv.chainId.toNat s.message s.state
      s.substate s.transaction.authorizations paid onAuthorizationRefund

/-- Run the message of a call as the state transition runs the message of a transaction.

The run stops when BLOCKHASH reads a hash of its window that the environment lacks. -/
def CallSetup.run (s : CallSetup) : Except EvmError CallOutput :=
  s.runWith hashGuard

/-- The error of a call that reverts, code 3, with the output of the revert as its data. -/
def revertError (output : ByteArray) : RpcError :=
  { code := executionReverted.code, message := "execution reverted"
    data := some (dataJson output.toList) }

/-- The error of a call that halts for a reason other than a revert. -/
def haltError : EvmError → RpcError
  -- A lack of gas: code 801.
  | .outOfGas => ranOutOfGas.toRpcError
  -- An invalid opcode: code 4.
  | .invalidOpcode _ => invalidOpcode.toRpcError
  -- Any other halt, such as a creation at an address that has code: code -32000, EthLib's choice.
  | _ => { code := -32000, message := "execution failed" }

/-- The answer of a call whose message gave `o`: its return data, or the error that stopped it.

The source fixes the answer of a revert, and no answer for a halt other than a revert.

EthLib takes the codes of the other answers from `src/error-groups/` of the source. -/
def callAnswer (o : CallOutput) : Except RpcError ByteArray :=
  match o.error with
  -- The data that the message returns.
  | none => .ok o.output
  -- A revert: code 3, with the output of the revert as its data, as the source fixes.
  | some .revert => .error (revertError o.output)
  -- Another halt: the source fixes no answer.
  | some e => .error (haltError e)

/-- The error of a run that aborts.

A block hash that the node does not hold is pruned history: code 4444, EthLib's choice.

Any other abort is a failure of the node: code -32603. -/
def abortError : EvmError → RpcError
  | .unknownBlockHash n => unknownHashError n
  | _ => callInternalError "the execution aborted"

/-- The call of a request on the state after a block, and the output of its message.

It fails with the error that stops the call before its message, or that aborts the message. -/
def ChainView.runCall (v : ChainView) (tx : GenericTransaction) (p : BlockParam)
    (choices : CallChoices) : Except RpcError (CallSetup × CallOutput) := do
  let s ← v.prepareCall tx p choices
  let o ← s.run.mapError abortError
  return (s, o)

/-- The answer of `eth_call` for a request on the state after the block that `p` names.

The sender is the field `from` of the request, else a sender of the node's choice. -/
def ChainView.ethCall (v : ChainView) (tx : GenericTransaction) (p : BlockParam)
    (choices : CallChoices) : Except RpcError ByteArray := do
  let (_, o) ← v.runCall tx p choices
  callAnswer o

end EthLib.Execution.Rpc
