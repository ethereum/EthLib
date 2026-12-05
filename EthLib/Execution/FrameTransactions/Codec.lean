module

public import EthLib.Execution.FrameTransactions.Errors
public import EthLib.Execution.FrameTransactions.Types
public import EthLib.Serialization.Rlp.Codec

/-!
# `FrameTransactions.Codec`

The RLP form of a frame transaction, the payload after the type byte `0x06`.

[EIP-8141][eip-8141] gives the layout, with the nonce fields of [EIP-8250][eip-8250].

A mode, a flag set or a scheme outside its table does not decode, so no later rule checks it.

[eip-8141]: https://github.com/ethereum/EIPs/blob/f1bcca1b56ee91fe115d2a8d8fd731fd6ca38bb3/EIPS/eip-8141.md#payload-encoding
[eip-8250]: https://github.com/ethereum/EIPs/blob/247fb3ff622b0f7b652bdfcb8d58d20170b51e89/EIPS/eip-8250.md#transaction-payload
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

/-- The scheme of an item: a scalar in the table of schemes. -/
def SignatureScheme.ofItem (item : Item) : Except FrameDecodeError SignatureScheme := do
  let code ← item.toScalar.mapError FrameDecodeError.rlp
  match SignatureScheme.ofCode? code with
  | some scheme => return scheme
  | none => throw (.unknownScheme code)

/-- A frame is the list `[mode, flags, target, limits, value, data]`. -/
def Frame.toItem (f : Frame) : Item :=
  -- EIP-8141, Payload Encoding: the mode, the flags, the target, the limits, the value, the data.
  --
  -- An empty target is the empty byte string.
  .list [.scalar f.mode.code, .scalar f.flags.toNat, Codec.toItem f.target,
    Codec.toItem f.limits, Codec.toItem f.value, Codec.toItem f.data]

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

/-- A signature entry is the list `[scheme, signer, msg, signature]`. -/
def FrameSignature.toItem (s : FrameSignature) : Item :=
  -- EIP-8141, Payload Encoding: the scheme, the signer, the message, the signature bytes.
  .list [.scalar s.scheme.code, Codec.toItem s.signer, Codec.toItem s.message,
    Codec.toItem s.signature]

/-- The signature entry of an item, read in the order of its fields. -/
def FrameSignature.ofItem (item : Item) : Except FrameDecodeError FrameSignature := do
  match ← (item.fields 4).mapError FrameDecodeError.rlp with
  | [scheme, signer, message, signature] =>
    return {
      scheme := ← SignatureScheme.ofItem scheme
      signer := ← (Item.field 1 signer).mapError FrameDecodeError.rlp
      -- A message is the empty byte string or 32 bytes, and any other length fails.
      message := ← (Item.field 2 message).mapError FrameDecodeError.rlp
      signature := ← (Item.field 3 signature).mapError FrameDecodeError.rlp }
  | items => throw (.rlp (.wrongFieldCount 4 items.length))

/-! ## The transaction -/

/-- A frame transaction is the list of its eight fields, in order. -/
def FrameTransaction.toItem (tx : FrameTransaction) : Item :=
  -- EIP-8250 replaces the nonce of EIP-8141 by the keys, then the sequence.

  .list [Codec.toItem tx.chainId, Codec.toItem tx.nonceKeys, Codec.toItem tx.nonceSeq,
    Codec.toItem tx.sender, .list (tx.frames.map Frame.toItem),
    .list (tx.signatures.map FrameSignature.toItem), Codec.toItem tx.fees,
    Codec.toItem (tx.blobVersionedHashes.map (·.bytes))]

/-- The frame transaction of an item, read in the order of its fields. -/
def FrameTransaction.ofItem (item : Item) : Except FrameDecodeError FrameTransaction := do
  match ← (item.fields 8).mapError FrameDecodeError.rlp with
  | [chainId, nonceKeys, nonceSeq, sender, frames, signatures, fees, blobVersionedHashes] =>
    return {
      chainId := ← (Item.field 0 chainId).mapError FrameDecodeError.rlp
      -- EIP-8250: each key is a canonical scalar below `2^256`.
      nonceKeys := ← (Item.field 1 nonceKeys).mapError FrameDecodeError.rlp
      -- EIP-8250: the sequence is a canonical scalar below `2^64`.
      nonceSeq := ← (Item.field 2 nonceSeq).mapError FrameDecodeError.rlp
      sender := ← (Item.field 3 sender).mapError FrameDecodeError.rlp
      frames := ← (← frames.toItems.mapError FrameDecodeError.rlp).mapM Frame.ofItem
      signatures :=
        ← (← signatures.toItems.mapError FrameDecodeError.rlp).mapM FrameSignature.ofItem
      fees := ← (Item.field 6 fees).mapError FrameDecodeError.rlp
      -- EIP-4844: each versioned hash is 32 bytes.
      blobVersionedHashes := (← (Item.field 7 blobVersionedHashes :
        Except RlpError (List Bytes32)).mapError FrameDecodeError.rlp).map
          Cryptography.Kzg.VersionedHash.mk }
  | items => throw (.rlp (.wrongFieldCount 8 items.length))

/-- The payload of a frame transaction: the RLP encoding of its item. -/
def FrameTransaction.encode (tx : FrameTransaction) : Except RlpError ByteArray :=
  EthLib.Serialization.Rlp.encode tx.toItem

/-- The frame transaction that a payload encodes: exactly one item, which holds one. -/
def FrameTransaction.decode (payload : ByteArray) : Except FrameDecodeError FrameTransaction := do
  let item ← (EthLib.Serialization.Rlp.decode payload).mapError FrameDecodeError.rlp
  FrameTransaction.ofItem item

end EthLib.Execution.FrameTransactions
