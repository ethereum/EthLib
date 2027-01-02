module

public import EthLib.Base.Hash32
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Execution.FrameTransactions.Codec
public import EthLib.Execution.Network.Protocol
public import EthLib.Execution.Transactions.Envelope
public import EthLib.Execution.Transactions.Types
public import EthLib.Serialization.Rlp.Decode
public import EthLib.Serialization.Rlp.Codec

/-!
# `Execution.Network.Transactions`

The transaction exchange of the eth capability, from Protocol Messages in [`execution/eth.md`][eth].

[eth]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#protocol-messages
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Execution.Transactions (TxType)

/-- The message ID of Transactions, which sends whole transactions.

It is the ID in the heading [§Transactions (0x02)][message].

[message]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#transactions-0x02 -/
def TRANSACTIONS_ID : Nat := 0x02

/-- The message ID of NewPooledTransactionHashes, which announces transactions.

It is the ID in the heading [§NewPooledTransactionHashes (0x08)][message].

[message]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#newpooledtransactionhashes-0x08 -/
def NEW_POOLED_TRANSACTION_HASHES_ID : Nat := 0x08

/-- The message ID of GetPooledTransactions, which asks for transactions by hash.

It is the ID in the heading [§GetPooledTransactions (0x09)][message].

[message]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#getpooledtransactions-0x09 -/
def GET_POOLED_TRANSACTIONS_ID : Nat := 0x09

/-- The message ID of PooledTransactions, which answers GetPooledTransactions.

It is the ID in the heading [§PooledTransactions (0x0a)][message].

[message]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#pooledtransactions-0x0a -/
def POOLED_TRANSACTIONS_ID : Nat := 0x0a

/-- An announcement of transactions: one type, one size and one hash for each transaction. -/
inductive Announcement where
  /-- eth/68 to eth/71: `[txtypes, [txsize, ...], [txhash, ...]]`, three lists of equal length.

  [EIP-5793](https://eips.ethereum.org/EIPS/eip-5793#specification) sets the three lists. -/
  | eth68 (types : ByteArray) (sizes : List Nat) (hashes : List Hash32)
  /-- eth/72: the three lists, then a 16-byte bitmap of the cells that the peer holds.

  The bitmap is 16 bytes even when no blob transaction is announced, by [EIP-8070][eip-8070].

  The recipient may then ignore it.

  [eip-8070]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8070.md#specification -/
  | eth72 (types : ByteArray) (sizes : List Nat) (hashes : List Hash32)
      (cells : Vector UInt8 16)
  deriving DecidableEq

namespace Announcement

/-- The announcement as an RLP list, in the field order of its version. -/
def toItem : Announcement → Item
  -- EIP-5793: `[types: B, [size_0: P, size_1: P, ...], [hash_0: B_32, hash_1: B_32, ...]]`.
  | eth68 t s h => .list [Codec.toItem t, Codec.toItem s, Codec.toItem h]
  -- EIP-8070: then `cell_mask: B_16`.
  | eth72 t s h c => .list [Codec.toItem t, Codec.toItem s, Codec.toItem h, Codec.toItem c]

/-- The types, the sizes and the hashes of an announcement. -/
def lists : Announcement → ByteArray × List Nat × List Hash32
  | eth68 t s h | eth72 t s h _ => (t, s, h)

/-- Whether an announcement has as many types and sizes as hashes. -/
def lengthsAgree (a : Announcement) : Bool :=
  -- NewPooledTransactionHashes of eth.md: the three lists have an equal number of items.
  let (t, s, h) := a.lists
  t.size == h.length && s.length == h.length

/-- The announcement of a version in an RLP list, without the check of the list lengths.

The reader of messages checks that the three lists have equal lengths. -/
def ofItem (version : EthVersion) (item : Item) : Except RlpError Announcement := do
  -- Before eth/72, the three lists of EIP-5793.
  if version < .eth72 then
    match ← item.fields 3 with
    | [t, s, h] => return eth68 (← t.field 0) (← s.field 1) (← h.field 2)
    | items => throw (.wrongFieldCount 3 items.length)
  -- From eth/72, `cell_mask: B_16` comes fourth, by EIP-8070.
  else
    match ← item.fields 4 with
    | [t, s, h, c] => return eth72 (← t.field 0) (← s.field 1) (← h.field 2) (← c.field 3)
    | items => throw (.wrongFieldCount 4 items.length)

end Announcement

/-- The byte of the type of a blob transaction, `0x03`.

[EIP-4844, §Parameters][eip4844] sets it to `Bytes1(0x03)`, under the same name.

[eip4844]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-4844.md#parameters -/
def BLOB_TX_TYPE : UInt8 := TxType.blob.toByte

/-- The transaction type of a frame transaction, `0x06`, from EIP-8141. -/
def FRAME_TX_TYPE : UInt8 := FrameTransactions.FRAME_TX_TYPE

/-- Whether a typed payload is one RLP list whose first item is a list, as a network form is.

The payload of a blob or a frame transaction in the form of a block starts with the chain ID. -/
def startsWithList (payload : ByteArray) : Bool :=
  match Serialization.Rlp.decode payload with
  | .ok (.list (.list _ :: _)) => true
  | _ => false

/-- The bytes of the body of a typed payload in the network form, or none for another payload.

In the network form, the body is the first item, and its bytes are the first encoding.

A canonical payload starts with the chain ID, a scalar.

The network form starts with the body, a list, so the first item tells the two apart. -/
def networkBody (payload : ByteArray) : Option ByteArray :=
  if startsWithList payload then
    match listEncodings payload with
    | .ok (body :: _) => some body
    | _ => none
  else none

/--
The hash of a transaction as it crosses the wire, from its item and the bytes it was read from.

A legacy transaction hashes its RLP list, and a typed one its bytes `tx-type || tx-data`.

A blob transaction in PooledTransactions can come in its network form, as [EIP-4844][eip-4844] says.

That form is the type 3 followed by `rlp([tx_payload_body, ...])`.

Its hash is the hash of `0x03 || rlp(tx_payload_body)`, the transaction without its blobs.

Each of these encodings is a slice of the bytes read, so nothing is encoded again.

A frame transaction uses its payload hash, by [EIP-8141][eip-8141].

EIP-8141 holds from Hegotá, and the frame decoder of the envelope must accept it at `fork`.

The payload hash covers the full typed transaction, including its proofs.

A frame transaction with blobs comes in the network form too, and its body is the transaction.

Only that body is read: the wrapper after it is not checked, as for the type 3.

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#networking
[eip-8141]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#networking
-/
def wireHash (fork : Fork) (tx : Encoded) : Hash32 :=
  match tx.item with
  -- EIP-2976: a legacy transaction crosses as an RLP list.
  --
  -- It hashes as `keccak256(rlp(LegacyTransaction))`.
  | .list _ => Cryptography.Hash.Keccak.keccak256 tx.bytes
  | .bytes b =>
    -- EIP-2976: a typed transaction crosses as the byte string `tx-type || tx-data`.
    --
    -- It hashes as `keccak256(TypedTransaction)`.
    --
    -- That is the bytes `TransactionType || TransactionPayload`.
    let canonical := Cryptography.Hash.Keccak.keccak256 b
    match b.data.toList with
    | type :: rest =>
      let form : ByteArray := ⟨rest.toArray⟩
      let body := networkBody form
      -- EIP-8141, Networking: announcements and requests use the payload hash.
      --
      -- That hash comes from the transaction, not from its network form or its blobs.
      --
      -- EIP-8141 holds from Hegotá, so before it the type 6 is no type and its bytes give the hash.
      --
      -- A payload that holds no frame transaction keeps the hash of its bytes too.
      if Fork.hegota ≤ fork ∧ type = FRAME_TX_TYPE then
        let payload := body.getD form
        match FrameTransactions.FrameTransaction.decode payload with
        | .ok _ => Cryptography.Hash.Keccak.keccak256 (Transactions.typedBytes .frame payload)
        | .error _ => canonical
      -- EIP-4844: in PooledTransactions, a blob transaction can come in its network form.
      --
      -- That form is the type 3, then an RLP list: payload body, blobs, commitments, proofs.
      --
      -- So the hash is over the type `0x03` and the RLP of the payload body, without the blobs.
      else if type = BLOB_TX_TYPE then
        match body with
        | some body => Cryptography.Hash.Keccak.keccak256 (⟨#[type]⟩ ++ body)
        | none => canonical
      else canonical
    | [] => canonical

/-- Whether a node may send a transaction of this type whole, in a Transactions message.

[EIP-4844][eip-4844] says that nodes must not automatically broadcast a blob transaction.

They only announce it, and a peer requests it with GetPooledTransactions.

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#networking -/
def mayBroadcastType (type : TxType) : Bool :=
  type != .blob

/-- Whether a node may send a frame transaction whole, from the payload after its type.

[EIP-8141][eip-8141] says that a frame transaction with blobs is not broadcast whole.

A payload that does not decode to a frame transaction is held back too.

So is a network form.

[eip-8141]: https://github.com/ethereum/EIPs/blob/9d3f9505124460a9c2bfe1b5e3a78b052c1b16c1/EIPS/eip-8141.md#networking -/
def mayBroadcastFrame (payload : ByteArray) : Bool :=
  match FrameTransactions.FrameTransaction.decode payload with
  | .ok tx => tx.blobVersionedHashes.isEmpty
  | .error _ => false

/-- Whether a node may send a transaction whole in a Transactions message, from its wire form.

From Hegotá, the payload of a frame transaction is read as well. -/
def mayBroadcastWire (fork : Fork) (tx : Encoded) : Bool :=
  match tx.item with
  -- EIP-2976: a typed transaction is the byte array `TransactionType || TransactionPayload`.
  --
  -- Only the type byte is read, so a malformed payload after the type 3 is also held back.
  --
  -- EIP-8141, Networking: a frame transaction with blobs is not broadcast in full.
  --
  -- EIP-8141 holds from Hegotá, and from then the payload after the type 6 is read for its blobs.
  | .bytes b =>
    match b.data[0]? with
    | some byte =>
      if Fork.hegota ≤ fork ∧ byte = FRAME_TX_TYPE then mayBroadcastFrame (b.extract 1 b.size)
      -- A byte of no type marks no blob transaction either.
      else (TxType.ofByte? byte).all mayBroadcastType
    -- An empty byte array has no type byte, so nothing marks it as a blob transaction.
    | none => true
  -- EIP-2976: a legacy transaction is an RLP list, with no type byte.
  | .list _ => true

/-- Why the transactions of a PooledTransactions do not answer a GetPooledTransactions. -/
inductive PoolError where
  /-- The hashes of the transactions are not a sublist of the requested hashes.

  A sublist keeps the order of the request, and may leave some hashes out. -/
  | notRequested
  /-- The response is not PooledTransactions with the request ID of the request. -/
  | notAnswer
  deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, for the C exports.

The codes start at 302, after the header errors at 201.

Code 301 stays unused, so that no code takes another meaning.

A new constructor takes a new code, so that each code keeps its meaning. -/
def PoolError.code : PoolError → UInt32
  | .notRequested => 302
  | .notAnswer => 303

/-- A pooled reply may omit hashes and must keep the request order. -/
def checkPooledHashes (requested hashes : List Hash32) : Except PoolError Unit :=
  if hashes.isSublist requested then pure () else throw .notRequested

/--
Whether the transactions `txs` answer a request of the hashes `requested`.

The transactions must be in the order of the request.

The peer may leave some out, as the section PooledTransactions (0x0a) says.

So their hashes, at the fork `fork` of this node, form a sublist of the requested hashes.
-/
def checkPooled (fork : Fork) (requested : List Hash32) (txs : List Encoded) :
    Except PoolError Unit :=
  -- PooledTransactions: the order of the request, with some transactions left out.
  checkPooledHashes requested (txs.map (wireHash fork))

end EthLib.Execution.Network
