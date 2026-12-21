module

public import EthLib.Base.Hash32
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Hash.Keccak.Shake
public import EthLib.Execution.FrameTransactions.Codec
public import EthLib.Execution.Transactions.Types
public import EthLib.Serialization.Rlp.Codec

/-!
# `Transactions.Envelope`

The bytes of a transaction, and its hash.

A legacy transaction is the RLP list of its fields, so its first byte is at least `0xc0`.

A typed transaction is its type, then the RLP list of its fields.

[EIP-2718][eip-2718] keeps each type at most `0x7f`.

So the first byte tells the two forms apart.

The hashes split the data of a proof frame at the end of its claim ([EIP-8141][claims]).

The signature hash of a frame transaction is SHAKE256 with 40 bytes of output.

[eip-2718]: https://eips.ethereum.org/EIPS/eip-2718#transactions
[claims]: https://github.com/ethereum/EIPs/blob/e20631d9bdb1971a07c4670519237f5477c8d6cf/EIPS/eip-8141.md#signature-hash
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Serialization.Rlp

/-! ## The RLP form of each kind -/

/-- An access list entry is the list of its account and its storage slots. -/
instance : Codec Access where
  -- Yellow Paper §4.2: an entry of the access list is `E = (E_a, E_s)`.
  toItem a := .list [Codec.toItem a.account, Codec.toItem a.slots]
  ofItem item := do
    -- A list of exactly two items, read in that order.
    match ← item.fields 2 with
    | [account, slots] =>
      return { account := ← Item.field 0 account, slots := ← Item.field 1 slots }
    | items => .error (.wrongFieldCount 2 items.length)

/-- An authorization is the list of its six fields, in order. -/
instance : Codec Authorization where
  -- EIP-7702: the chain ID, the address, the nonce, the parity of `y`, then `r` and `s`.
  toItem a := .list [Codec.toItem a.chainId, Codec.toItem a.address, Codec.toItem a.nonce,
    Codec.toItem a.yParity, Codec.toItem a.r, Codec.toItem a.s]
  ofItem item := do
    -- A list of exactly six items, read in that order.
    match ← item.fields 6 with
    | [chainId, address, nonce, yParity, r, s] =>
      return {
        chainId := ← Item.field 0 chainId
        address := ← Item.field 1 address
        nonce := ← Item.field 2 nonce
        yParity := ← Item.field 3 yParity
        r := ← Item.field 4 r
        s := ← Item.field 5 s }
    | items => .error (.wrongFieldCount 6 items.length)

/-- A legacy transaction is the list of its nine fields, in order. -/
instance : Codec LegacyTransaction where
  -- Yellow Paper §4.2: `L_T(T) = (T_n, T_p, T_g, T_t, T_v, p, T_w, T_r, T_s)` for `T_x = 0`.
  toItem tx := .list [Codec.toItem tx.nonce, Codec.toItem tx.gasPrice, Codec.toItem tx.gas,
    Codec.toItem tx.to, Codec.toItem tx.value, Codec.toItem tx.data, Codec.toItem tx.v,
    Codec.toItem tx.r, Codec.toItem tx.s]
  ofItem item := do
    -- A list of exactly nine items, read in the order of `L_T`.
    match ← item.fields 9 with
    | [nonce, gasPrice, gas, to, value, data, v, r, s] =>
      return {
        nonce := ← Item.field 0 nonce
        gasPrice := ← Item.field 1 gasPrice
        gas := ← Item.field 2 gas
        to := ← Item.field 3 to
        value := ← Item.field 4 value
        data := ← Item.field 5 data
        v := ← Item.field 6 v
        r := ← Item.field 7 r
        s := ← Item.field 8 s }
    | items => .error (.wrongFieldCount 9 items.length)

/-- The payload of a transaction of type 1 is the list of its eleven fields, in order. -/
instance : Codec AccessListTransaction where
  -- `L_T(T) = (T_c, T_n, T_p, T_g, T_t, T_v, p, T_A, T_y, T_r, T_s)` for `T_x = 1`.
  toItem tx := .list [Codec.toItem tx.chainId, Codec.toItem tx.nonce, Codec.toItem tx.gasPrice,
    Codec.toItem tx.gas, Codec.toItem tx.to, Codec.toItem tx.value, Codec.toItem tx.data,
    Codec.toItem tx.accessList, Codec.toItem tx.yParity, Codec.toItem tx.r, Codec.toItem tx.s]
  ofItem item := do
    -- A list of exactly eleven items, read in the order of `L_T`.
    match ← item.fields 11 with
    | [chainId, nonce, gasPrice, gas, to, value, data, accessList, yParity, r, s] =>
      return {
        chainId := ← Item.field 0 chainId
        nonce := ← Item.field 1 nonce
        gasPrice := ← Item.field 2 gasPrice
        gas := ← Item.field 3 gas
        to := ← Item.field 4 to
        value := ← Item.field 5 value
        data := ← Item.field 6 data
        accessList := ← Item.field 7 accessList
        yParity := ← Item.field 8 yParity
        r := ← Item.field 9 r
        s := ← Item.field 10 s }
    | items => .error (.wrongFieldCount 11 items.length)

/-- The payload of a transaction of type 2 is the list of its twelve fields, in order. -/
instance : Codec FeeMarketTransaction where
  -- `L_T(T) = (T_c, T_n, T_f, T_m, T_g, T_t, T_v, p, T_A, T_y, T_r, T_s)` for `T_x = 2`.
  toItem tx := .list [Codec.toItem tx.chainId, Codec.toItem tx.nonce,
    Codec.toItem tx.maxPriorityFeePerGas, Codec.toItem tx.maxFeePerGas, Codec.toItem tx.gas,
    Codec.toItem tx.to, Codec.toItem tx.value, Codec.toItem tx.data, Codec.toItem tx.accessList,
    Codec.toItem tx.yParity, Codec.toItem tx.r, Codec.toItem tx.s]
  ofItem item := do
    -- A list of exactly twelve items, read in the order of `L_T`.
    match ← item.fields 12 with
    | [chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value, data, accessList,
        yParity, r, s] =>
      return {
        chainId := ← Item.field 0 chainId
        nonce := ← Item.field 1 nonce
        maxPriorityFeePerGas := ← Item.field 2 maxPriorityFeePerGas
        maxFeePerGas := ← Item.field 3 maxFeePerGas
        gas := ← Item.field 4 gas
        to := ← Item.field 5 to
        value := ← Item.field 6 value
        data := ← Item.field 7 data
        accessList := ← Item.field 8 accessList
        yParity := ← Item.field 9 yParity
        r := ← Item.field 10 r
        s := ← Item.field 11 s }
    | items => .error (.wrongFieldCount 12 items.length)

/-- A versioned hash is the RLP string of its 32 bytes.

Source: [EIP-4844][eip-4844], "Blob transaction".

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#blob-transaction -/
instance : Codec Cryptography.Kzg.VersionedHash :=
  .wrapper Cryptography.Kzg.VersionedHash.mk Cryptography.Kzg.VersionedHash.bytes

/-- The payload of a transaction of type 3 is the list of its fourteen fields, in order. -/
instance : Codec BlobTransaction where
  -- EIP-4844: `(T_c, T_n, T_f, T_m, T_g, T_t, T_v, p, T_A)`, then the maximum fee per blob gas.
  --
  -- Then the versioned hashes, then `T_y`, `T_r` and `T_s`.
  toItem tx := .list [Codec.toItem tx.chainId, Codec.toItem tx.nonce,
    Codec.toItem tx.maxPriorityFeePerGas, Codec.toItem tx.maxFeePerGas, Codec.toItem tx.gas,
    Codec.toItem tx.to, Codec.toItem tx.value, Codec.toItem tx.data, Codec.toItem tx.accessList,
    Codec.toItem tx.maxFeePerBlobGas, Codec.toItem tx.blobVersionedHashes,
    Codec.toItem tx.yParity, Codec.toItem tx.r, Codec.toItem tx.s]
  ofItem item := do
    -- A list of exactly fourteen items, read in that order.
    match ← item.fields 14 with
    | [chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value, data, accessList,
        maxFeePerBlobGas, blobVersionedHashes, yParity, r, s] =>
      return {
        chainId := ← Item.field 0 chainId
        nonce := ← Item.field 1 nonce
        maxPriorityFeePerGas := ← Item.field 2 maxPriorityFeePerGas
        maxFeePerGas := ← Item.field 3 maxFeePerGas
        gas := ← Item.field 4 gas
        to := ← Item.field 5 to
        value := ← Item.field 6 value
        data := ← Item.field 7 data
        accessList := ← Item.field 8 accessList
        maxFeePerBlobGas := ← Item.field 9 maxFeePerBlobGas
        blobVersionedHashes := ← Item.field 10 blobVersionedHashes
        yParity := ← Item.field 11 yParity
        r := ← Item.field 12 r
        s := ← Item.field 13 s }
    | items => .error (.wrongFieldCount 14 items.length)

/-- The payload of a transaction of type 4 is the list of its thirteen fields, in order. -/
instance : Codec SetCodeTransaction where
  -- EIP-7702: `(T_c, T_n, T_f, T_m, T_g, T_t, T_v, p, T_A)`, then the authorization list.
  --
  -- Then `T_y`, `T_r` and `T_s`.
  toItem tx := .list [Codec.toItem tx.chainId, Codec.toItem tx.nonce,
    Codec.toItem tx.maxPriorityFeePerGas, Codec.toItem tx.maxFeePerGas, Codec.toItem tx.gas,
    Codec.toItem tx.to, Codec.toItem tx.value, Codec.toItem tx.data, Codec.toItem tx.accessList,
    Codec.toItem tx.authorizations, Codec.toItem tx.yParity, Codec.toItem tx.r,
    Codec.toItem tx.s]
  ofItem item := do
    -- A list of exactly thirteen items, read in that order.
    match ← item.fields 13 with
    | [chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value, data, accessList,
        authorizations, yParity, r, s] =>
      return {
        chainId := ← Item.field 0 chainId
        nonce := ← Item.field 1 nonce
        maxPriorityFeePerGas := ← Item.field 2 maxPriorityFeePerGas
        maxFeePerGas := ← Item.field 3 maxFeePerGas
        gas := ← Item.field 4 gas
        to := ← Item.field 5 to
        value := ← Item.field 6 value
        data := ← Item.field 7 data
        accessList := ← Item.field 8 accessList
        authorizations := ← Item.field 9 authorizations
        yParity := ← Item.field 10 yParity
        r := ← Item.field 11 r
        s := ← Item.field 12 s }
    | items => .error (.wrongFieldCount 13 items.length)

/-! ## The envelope -/

/-- The EIP-2718 envelope of a payload: the byte of a type, then the payload. -/
def typedBytes (type : TxType) (payload : ByteArray) : ByteArray :=
  -- EIP-2718: `TransactionType || TransactionPayload`, and the same for a receipt.
  ⟨#[type.toByte]⟩ ++ payload

/-- The bytes of a transaction: its RLP form if legacy, else its EIP-2718 envelope. -/
def encodeTransaction (t : Transaction) : Except RlpError ByteArray :=
  -- Each case fails only when its RLP payload has `2^64` bytes or more.
  match t with
  -- Yellow Paper §4.4.2, (37): `RLP(L_T(T))` for `T_x = 0`, with no type byte.
  | .legacy tx => Codec.encode tx
  -- EIP-2930: `0x01 · RLP(L_T(T))`.
  | .accessList tx => typedBytes .accessList <$> Codec.encode tx
  -- EIP-1559: `0x02 · RLP(L_T(T))`.
  | .feeMarket tx => typedBytes .feeMarket <$> Codec.encode tx
  -- EIP-4844: `0x03 · RLP(L_T(T))`, without the blobs.
  | .blob tx => typedBytes .blob <$> Codec.encode tx
  -- EIP-7702: `0x04 · RLP(L_T(T))`.
  | .setCode tx => typedBytes .setCode <$> Codec.encode tx
  -- EIP-8141: `0x06 · RLP(payload)` for a frame transaction.
  | .frame tx => typedBytes .frame <$> tx.encode

/-- The item of a transaction in the body of a block.

A legacy transaction is its RLP list, and a typed transaction the byte string of its bytes. -/
def bodyItem : Transaction → Except RlpError Item
  -- Yellow Paper §4.4.3: `~L_T(T) = L_T(T)` for `T_x = 0`.
  | .legacy tx => .ok (Codec.toItem tx)
  -- And `(T_x) · RLP(L_T(T))` otherwise, as one byte string.
  | tx => .bytes <$> encodeTransaction tx

/-- The typed transaction of type `type` that `payload` encodes.

The legacy type is an error. -/
def decodePayload (type : TxType) (payload : ByteArray) :
    Except TransactionError Transaction :=
  match type with
  -- EIP-2930: the payload of type 1 is `RLP(L_T(T))`.
  | .accessList => (.accessList <$> Codec.decode payload).mapError .decoding
  -- EIP-1559: the payload of type 2 is `RLP(L_T(T))`.
  | .feeMarket => (.feeMarket <$> Codec.decode payload).mapError .decoding
  -- EIP-4844: the payload of type 3 is `RLP(L_T(T))`.
  | .blob => (.blob <$> Codec.decode payload).mapError .decoding
  -- EIP-7702: the payload of type 4 is `RLP(L_T(T))`.
  | .setCode => (.setCode <$> Codec.decode payload).mapError .decoding
  -- EIP-8141: the payload of type 6 is the frame transaction.
  | .frame =>
    (.frame <$> FrameTransactions.FrameTransaction.decode payload).mapError .frameDecoding
  -- EIP-2718: a legacy transaction starts with an RLP list, never with the type byte 0.
  | .legacy => .error (.unsupportedType 0)

/-- The transaction that some bytes encode at a fork: legacy, or an EIP-2718 envelope.

The first byte decides, by the backwards compatibility of [EIP-2718][eip-2718].

A byte in `[0, 0x7f]` is a type, one in `[0xc0, 0xfe]` starts a legacy transaction.

The byte `0xff` is reserved.

[eip-2718]: https://eips.ethereum.org/EIPS/eip-2718#backwards-compatibility -/
def decodeTransaction (fork : Fork) (bytes : ByteArray) : Except TransactionError Transaction :=
  if h : 0 < bytes.size then
    let first := bytes[0]
    -- EIP-2718: a first byte in `[0xc0, 0xfe]` starts a legacy transaction, and `0xff` is reserved.
    if 0xc0 ≤ first then
      -- RLP rejects `0xff` too, as a list of that prefix needs `2^56` bytes or more.
      (.legacy <$> Codec.decode bytes).mapError .decoding
    else
      -- EIP-2718: any other first byte is the type, and the rest is its payload.
      match TxType.ofByte? first with
      | some type =>
        -- A fork has the types that it or an earlier fork adds, by the EIP of each type.
        if type.since ≤ fork then decodePayload type (bytes.extract 1 bytes.size)
        else .error (.unsupportedType first)
      -- EIP-2718: a byte that no type has holds no transaction.
      | none => .error (.unsupportedType first)
  -- Empty bytes hold no transaction.
  else .error .emptyTransaction

/-- The transaction that one item of the transactions of a block holds at `fork`.

A list is a legacy transaction, and a byte string a typed one: its type, then its payload.

Both hold at every fork. -/
def decodeBodyTransaction (fork : Fork) : Item → Except TransactionError Transaction
  -- `~L_T(T) = L_T(T)`, a list, for a legacy transaction.
  | .list items => (.legacy <$> Codec.ofItem (.list items)).mapError .decoding
  -- A byte string `(T_x) · RLP(L_T(T))` for a typed one.
  | .bytes bytes =>
    if h : 0 < bytes.size then
      -- A type is at most `0x7f`, so a legacy transaction is never a byte string here.
      --
      -- https://eips.ethereum.org/EIPS/eip-2718#transactiontype-only-goes-up-to-0x7f
      if bytes[0] < 0x80 then decodeTransaction fork bytes
      else .error (.unsupportedType bytes[0])
    else .error .emptyTransaction

/-! ## The hashes of a frame transaction -/

section FrameHashes

open FrameTransactions

/-- The item of a frame as the signature hash covers it.

The proof of a proof frame gives way to its length. -/
def elidedFrameItem (f : Frame) : Item :=
  if f.mode = .proof then
    -- EIP-8141, Signature Hash: the claim as encoded, both length bytes included.
    --
    -- Then the length of the proof, as an RLP integer.
    f.itemWith (.list [Codec.toItem f.claim, .scalar f.proof.size])
  else f.toItem

/-- The 40-byte signature hash of the bytes that a frame transaction signs. -/
def frameSigningHash40 (preimage : ByteArray) : Vector UInt8 40 :=
  -- EIP-8141, Signature Hash: `shake256(preimage, 40)`, as in FIPS 202.
  Cryptography.Hash.Keccak.shake256Vector preimage 40

/-- The 32-byte signature hash of the bytes that a frame transaction signs. -/
def frameSigningHash (preimage : ByteArray) : Hash32 :=
  signatureHashPrefix (frameSigningHash40 preimage)

/-- The 40-byte signature hash of a frame transaction, with the proofs elided.

It fails only when the transaction has no RLP encoding. -/
def frameSignatureHash40 (tx : FrameTransaction) : Except RlpError (Vector UInt8 40) := do
  -- EIP-8141, Signature Hash: the hash of `0x06 || RLP(tx)`, each proof frame elided.
  let payload ← EthLib.Serialization.Rlp.encode (tx.itemWith elidedFrameItem)
  return frameSigningHash40 (typedBytes .frame payload)

/-- The canonical signature hash of a frame transaction: the first 32 bytes of the 40-byte one.

It fails only when the transaction has no RLP encoding. -/
def frameSignatureHash (tx : FrameTransaction) : Except RlpError Hash32 :=
  signatureHashPrefix <$> frameSignatureHash40 tx

/-- The witness hash of a frame transaction: the hash of the digests of its proofs, in order. -/
def frameWitnessHash (tx : FrameTransaction) : Hash32 :=
  -- EIP-8141, Transaction Hash: one Keccak-256 digest per proof frame, duplicates included.
  let digests := (tx.frames.filter (·.mode = .proof)).map fun f =>
    Cryptography.Hash.Keccak.keccak256 f.proof
  Cryptography.Hash.Keccak.keccak256 (digests.foldl (fun acc d => acc ++ ⟨d.toArray⟩) .empty)

/-- The identifying hash of a frame transaction: its signature hash bound to its witnesses.

It fails only when the transaction has no RLP encoding. -/
def frameTransactionHash (tx : FrameTransaction) : Except RlpError Hash32 := do
  -- EIP-8141, Transaction Hash: Keccak-256 of the byte 0x06 followed by the RLP list of two hashes.
  --
  -- The list holds the signature hash, then the witness hash.
  let item : Item := .list [Codec.toItem (← frameSignatureHash tx),
    Codec.toItem (frameWitnessHash tx)]
  return Cryptography.Hash.Keccak.keccak256
    (typedBytes .frame (← EthLib.Serialization.Rlp.encode item))

end FrameHashes

/-- The hash of a transaction: the Keccak-256 hash of its bytes.

A frame transaction hashes its signature hash and the digests of its proofs instead. -/
def transactionHash : Transaction → Except RlpError Hash32
  -- EIP-8141, Transaction Hash: a frame transaction binds its signature hash to its proofs.
  | .frame tx => frameTransactionHash tx
  -- The Keccak-256 hash of the bytes above, type byte included.
  --
  -- Neither EIP-2718 nor the Yellow Paper defines this hash.
  | tx => Cryptography.Hash.Keccak.keccak256 <$> encodeTransaction tx

end EthLib.Execution.Transactions
