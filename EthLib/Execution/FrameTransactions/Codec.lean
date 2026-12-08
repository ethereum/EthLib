module

public import EthLib.Execution.FrameTransactions.Errors
public import EthLib.Execution.FrameTransactions.Types
public import EthLib.Serialization.Rlp.Codec

/-!
# `FrameTransactions.Codec`

The RLP form of a frame transaction, the payload after the type byte `0x06`.

[EIP-8141][eip-8141] gives the layout, with a list of nonce keys that it reserves.

[EIP-8250][eip-8250] gives the keys their meaning.

A mode or a flag set outside its table does not decode, so no later rule checks it.

[eip-8141]: https://github.com/ethereum/EIPs/blob/d44d2fd4d748a6b5620529e377349d865e9fc7f0/EIPS/eip-8141.md#payload-encoding
[eip-8250]: https://github.com/ethereum/EIPs/blob/75fa26cc90d42dbb34e34fa69e7363ae7cc4c7e0/EIPS/eip-8250.md#transaction-payload
-/

@[expose] public section

namespace EthLib.Execution.FrameTransactions

open EthLib.Base
open EthLib.Serialization.Rlp

/-! ## The items of each part -/

/-- The gas limits are the list `[execution, state]`. -/
instance : Codec GasLimits where
  -- EIP-8141, Payload Encoding: the execution limit, then the state limit.
  toItem l := .list [Codec.toItem l.execution, Codec.toItem l.state]
  ofItem item := do
    match ← item.fields 2 with
    | [execution, state] =>
      return { execution := ← Item.field 0 execution, state := ← Item.field 1 state }
    | items => .error (.wrongFieldCount 2 items.length)

/-- The fees are the list `[max_fee, max_priority_fee_per_gas]`. -/
instance : Codec TransactionFees where
  -- EIP-8141, Payload Encoding: the maximum fee, then the priority fee per gas.
  toItem f := .list [Codec.toItem f.maxFee, Codec.toItem f.maxPriorityFeePerGas]
  ofItem item := do
    match ← item.fields 2 with
    | [maxFee, maxPriorityFeePerGas] =>
      return {
        maxFee := ← Item.field 0 maxFee
        maxPriorityFeePerGas := ← Item.field 1 maxPriorityFeePerGas }
    | items => .error (.wrongFieldCount 2 items.length)

/-- The mode of an item: a scalar in the table of modes. -/
def FrameMode.ofItem (item : Item) : Except FrameDecodeError FrameMode := do
  let code ← item.toScalar.mapError FrameDecodeError.rlp
  match FrameMode.ofCode? code with
  | some mode => return mode
  | none => throw (.unknownMode code)

/-- The flags of an item: a scalar below 8. -/
def FrameFlags.ofItem (item : Item) : Except FrameDecodeError FrameFlags := do
  let flags ← item.toScalar.mapError FrameDecodeError.rlp
  match FrameFlags.ofNat? flags with
  | some f => return f
  | .none => throw (.reservedFlags flags)

/-- A frame is the list `[mode, flags, target, limits, value, data]`, with `data` the item given. -/
def Frame.itemWith (data : Item) (f : Frame) : Item :=
  -- EIP-8141, Payload Encoding: the mode, the flags, the target, the limits, the value, the data.
  --
  -- An empty target is the empty byte string.
  .list [.scalar f.mode.code, .scalar f.flags.toNat, Codec.toItem f.target,
    Codec.toItem f.limits, Codec.toItem f.value, data]

/-- A frame is the list `[mode, flags, target, limits, value, data]`. -/
def Frame.toItem (f : Frame) : Item :=
  f.itemWith (Codec.toItem f.data)

/-- The frame of an item, read in the order of its fields. -/
def Frame.ofItem (item : Item) : Except FrameDecodeError Frame := do
  match ← (item.fields 6).mapError FrameDecodeError.rlp with
  | [mode, flags, target, limits, value, data] =>
    return {
      mode := ← FrameMode.ofItem mode
      flags := ← FrameFlags.ofItem flags
      -- A target is the empty byte string or 20 bytes, and any other length fails.
      target := ← (Item.field 2 target).mapError FrameDecodeError.rlp
      limits := ← (Item.field 3 limits).mapError FrameDecodeError.rlp
      value := ← (Item.field 4 value).mapError FrameDecodeError.rlp
      data := ← (Item.field 5 data).mapError FrameDecodeError.rlp }
  | items => throw (.rlp (.wrongFieldCount 6 items.length))

/-! ## The transaction -/

/-- A frame transaction is the list of its seven fields, in order, each frame the item given.

The nonce keys come second, an empty list included. -/
def FrameTransaction.itemWith (frameItem : Frame → Item) (tx : FrameTransaction) : Item :=
  -- EIP-8141, Payload Encoding: chain, nonce keys, nonce, sender, frames, fees, blob hashes.
  .list [Codec.toItem tx.chainId, Codec.toItem tx.nonceKeys, Codec.toItem tx.nonceSeq,
    Codec.toItem tx.sender, .list (tx.frames.map frameItem), Codec.toItem tx.fees,
    Codec.toItem (tx.blobVersionedHashes.map (·.bytes))]

/-- A frame transaction is the list of its fields, in order. -/
def FrameTransaction.toItem (tx : FrameTransaction) : Item :=
  tx.itemWith Frame.toItem

/-- The frame transaction of an item, read in the order of its seven fields.

Every fork has this form, and the static rules decide which nonce keys a fork accepts. -/
def FrameTransaction.ofItem (item : Item) : Except FrameDecodeError FrameTransaction := do
  match ← item.toItems.mapError FrameDecodeError.rlp with
  | [chainId, nonceKeys, nonceSeq, sender, frames, fees, blobVersionedHashes] =>
    return {
      chainId := ← (Item.field 0 chainId).mapError FrameDecodeError.rlp
      -- EIP-8250: each key is a canonical scalar below `2^256`.
      nonceKeys := ← (Item.field 1 nonceKeys).mapError FrameDecodeError.rlp
      -- The nonce is a canonical scalar below `2^64`.
      --
      -- With no nonce keys, the static rules bound it below `2^64 - 1`.
      nonceSeq := ← (Item.field 2 nonceSeq).mapError FrameDecodeError.rlp
      sender := ← (Item.field 3 sender).mapError FrameDecodeError.rlp
      frames := ← (← frames.toItems.mapError FrameDecodeError.rlp).mapM Frame.ofItem
      fees := ← (Item.field 5 fees).mapError FrameDecodeError.rlp
      -- EIP-4844: each versioned hash is 32 bytes.
      blobVersionedHashes := (← (Item.field 6 blobVersionedHashes :
        Except RlpError (List Bytes32)).mapError FrameDecodeError.rlp).map
          Cryptography.Kzg.VersionedHash.mk }
  | items => throw (.rlp (.wrongFieldCount 7 items.length))

/-- The payload of a frame transaction: the RLP encoding of its item. -/
def FrameTransaction.encode (tx : FrameTransaction) : Except RlpError ByteArray :=
  EthLib.Serialization.Rlp.encode tx.toItem

/-- The frame transaction that a payload encodes: exactly one item, which holds one. -/
def FrameTransaction.decode (payload : ByteArray) : Except FrameDecodeError FrameTransaction := do
  let item ← (EthLib.Serialization.Rlp.decode payload).mapError FrameDecodeError.rlp
  FrameTransaction.ofItem item

end EthLib.Execution.FrameTransactions
