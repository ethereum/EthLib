module

public import EthLib.Execution.Blocks.Roots
public import EthLib.Execution.Network.Protocol

/-!
# `Execution.Network.Receipts`

The receipt exchange of the eth capability, from two sections of [`execution/eth.md`][eth].

They are Receipt Encoding and Validity, and Protocol Messages.

[eth]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#receipt-encoding-and-validity

- GetReceipts (0x0f) asks for the receipts of blocks by hash.
- Receipts (0x10) answers with one list of receipts for each block.

From eth/70 on, a peer may send part of the receipts of a block, as [EIP-7975][eip-7975] says.

- GetReceipts gains `firstBlockReceiptIndex`, the first receipt to send of the first block.
- Receipts gains `lastBlockIncomplete`, set when the list of the last block is cut short.

[eip-7975]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7975.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Execution.Blocks
open EthLib.Execution.Transactions (TxType)

/-- The message ID of GetReceipts.

It is the ID in the heading [§GetReceipts (0x0f)][message].

[message]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#getreceipts-0x0f -/
def GET_RECEIPTS_ID : Nat := 0x0f

/-- The message ID of Receipts.

It is the ID in the heading [§Receipts (0x10)][message].

[message]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#receipts-0x10 -/
def RECEIPTS_ID : Nat := 0x10

/-- The size in bytes that a Receipts message must overflow to cut a list short: 10 MiB.

The section Receipts (0x10) and Basic Operation write 10 MiB, as does the Motivation of EIP-7975. -/
def RECEIPTS_SIZE_LIMIT : Nat := 10 * 1024 * 1024

/-- A receipt at fork `fork` as eth/69 sends it, without its Bloom filter.

From eth/69 on, it is `[tx-type, post-state-or-status, cumulative-gas, logs]`.

[EIP-7642][eip-7642] says so.

From Hegotá, the receipt of a frame transaction mirrors its consensus form instead.

It is `[tx-type, cumulative-gas, payer, frame-receipts]`, as [EIP-8141][eip-8141] says.

EIP-8141 names no protocol version, so EthLib reads that form at every version from eth/69.

[eip-7642]: https://eips.ethereum.org/EIPS/eip-7642#receipts-message-changes
[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#networking
-/
inductive WireReceipt (fork : Fork) where
  /-- The receipt of a transaction with one call: its type, its outcome, its gas and its logs.

  The gas is that of the block up to and with the transaction.

  From Hegotá, its type is not that of a frame transaction. -/
  | regular (txType : UInt8) (outcome : Outcome fork) (cumulativeGasUsed : Nat) (logs : List Log)
      (form : Fork.hegota ≤ fork → txType ≠ FrameTransactions.FRAME_TX_TYPE)
  /-- The receipt of a frame transaction: the gas so far, the payer and the receipt of each frame.
  -/
  | frame (since : Fork.hegota ≤ fork) (cumulativeGasUsed : Nat) (payer : Address)
      (frames : List Evm.FrameReceipt)

namespace WireReceipt

variable {fork : Fork}

/-- A receipt as the RLP list of its type and its three fields. -/
def toItem : WireReceipt fork → Item
  -- EIP-7642: `[tx-type, post-state-or-status, cumulative-gas, logs]`.
  | .regular t outcome gas logs _ =>
    .list [Codec.toItem t, Codec.toItem outcome, Codec.toItem gas, Codec.toItem logs]
  -- EIP-8141, Networking: `[tx-type, cumulative-gas, payer, frame-receipts]`.
  | .frame _ gas payer frames =>
    .list [Codec.toItem FrameTransactions.FRAME_TX_TYPE, Codec.toItem gas, Codec.toItem payer,
      Codec.toItem frames]

/-- The receipt in the RLP list of its type and its three fields.

The type is a scalar below 256.

From Hegotá, the type of a frame transaction reads the fields of a frame receipt. -/
def ofItem (item : Item) : Except RlpError (WireReceipt fork) := do
  match ← item.fields 4 with
  | [t, a, b, c] =>
    let t : UInt8 ← t.field 0
    -- EIP-8141, Networking: a frame receipt mirrors its consensus payload.
    if h : Fork.hegota ≤ fork ∧ t = FrameTransactions.FRAME_TX_TYPE then
      return .frame h.1 (← a.field 1) (← b.field 2) (← c.field 3)
    -- EIP-7642: `[tx-type, post-state-or-status, cumulative-gas, logs]`.
    else return .regular t (← a.field 1) (← b.field 2) (← c.field 3) fun hf ht => h ⟨hf, ht⟩
  | items => throw (.wrongFieldCount 4 items.length)

instance : Codec (WireReceipt fork) := ⟨toItem, ofItem⟩

/-- The consensus form of a receipt, or an error for a type byte that no type has.

It is its type, and the receipt with the Bloom filter of its logs. -/
def toConsensus : WireReceipt fork → Except ReceiptError (TxType × Receipt fork)
  | .regular t outcome gas logs _ =>
    match TxType.ofByte? t with
    -- The Bloom filter comes back from the logs, as eth/69 leaves it out.
    | some type => .ok (type, makeReceipt outcome gas logs)
    -- No transaction has that type, so no receipt has it.
    | none => .error (.unsupportedType t)
  -- A frame receipt has no Bloom filter of its own.
  | .frame since gas payer frames => .ok (.frame, .frame since gas payer frames)

/-- The receipt that eth/69 sends for a receipt in consensus form: the filter left out.

From Hegotá, a receipt of one call with the type of a frame transaction has no wire form.

Nor has a frame receipt with any other type. -/
def ofConsensus : TxType × Receipt fork → Option (WireReceipt fork)
  | (t, .regular outcome gas _ logs) =>
    if h : Fork.hegota ≤ fork ∧ t.toByte = FrameTransactions.FRAME_TX_TYPE then none
    else some (.regular t.toByte outcome gas logs fun hf ht => h ⟨hf, ht⟩)
  | (t, .frame since gas payer frames) =>
    if t = .frame then some (.frame since gas payer frames) else none

end WireReceipt

/--
The consensus form of a receipt as a version sends it, at fork `fork`.

On eth/68, a legacy receipt is its RLP list, and a typed one the byte string `type || rlp`.

From eth/69 on, the receipt gets the Bloom filter of its logs back.
-/
def consensusOfItem (version : EthVersion) (fork : Fork) (item : Item) :
    Except ReceiptError (TxType × Receipt fork) :=
  -- The fields of a receipt depend on the fork of its block.
  --
  -- So the messages carry each receipt as its RLP item.
  --
  -- On eth/68, a receipt has its consensus form, with its Bloom filter.
  --
  -- On eth/68, `legacy-receipt` as a list, or `typed-receipt = tx-type || rlp(legacy-receipt)`.
  if version = .eth68 then
    match item with
    | .list _ => do withType .legacy (← (Codec.ofItem item).mapError .decoding)
    | .bytes b =>
      -- A legacy receipt crosses the wire as a list, so a byte string must hold a typed one.
      if b.data.toList.head?.all (· < 0xc0) then decodeReceipt fork b
      else .error (.decoding .bytesAsList)
  -- From eth/69, the list of EIP-7642, with the Bloom filter recomputed from its logs.
  else do
    let wire : WireReceipt fork ← (Codec.ofItem item).mapError .decoding
    wire.toConsensus

/--
Whether the receipts of a block, as a version sends them, match the receipts root of its header.

The root is computed over the consensus forms, as "Receipt Encoding and Validity" says.

Receipts that do not read, or that have no root, do not match.
-/
def receiptsMatch (version : EthVersion) (fork : Fork) (receiptsRoot : Hash32)
    (receipts : List Item) : Bool :=
  -- A node checks the receipts of a whole block against the receipts root of its header.
  --
  -- To do so, it computes the Bloom filter of each receipt again.
  --
  -- It then encodes each receipt in its consensus form.
  --
  -- Receipt Encoding and Validity: the root is over the consensus forms.
  match receipts.mapM (consensusOfItem version fork) with
  | .ok rs =>
    match Blocks.receiptsRoot rs with
    | .ok root => root = receiptsRoot
    | .error _ => false
  | .error _ => false

/-! ## Partial receipt lists of eth/70 -/

/-- Why a partial list of receipts fails the checks of EIP-7975. -/
inductive PartialReceiptsError where
  /-- More receipts were delivered than the block has transactions. -/
  | tooMany (delivered transactions : Nat)
  /-- A receipt is larger than the gas limit of its transaction divided by 8. -/
  | receiptTooLarge (index size bound : Nat)
  /-- The receipts are larger in total than the gas limit of the block divided by 8. -/
  | totalTooLarge (size bound : Nat)
  deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, for the C exports.

The codes start at 501, above every code of the other eth errors.

A new constructor takes a new code, so that each code keeps its meaning. -/
def PartialReceiptsError.code : PartialReceiptsError → UInt32
  | .tooMany .. => 501
  | .receiptTooLarge .. => 502
  | .totalTooLarge .. => 503

/--
The checks that EIP-7975 asks of the receipts of a block that arrive in parts.

`gasLimits` holds the gas limit of each transaction of the block, in order.

`sizes` holds the size in bytes of each receipt delivered so far, from the first one.

- No more receipts than transactions; the list is complete when there are as many.

The EIP asks that the count of receipts "matches" the count of transactions.

A list still in parts has fewer, so EthLib reads the rule as "at most" until the list is complete.

- Each receipt is at most the gas limit of its transaction divided by 8.
- All the receipts together are at most the gas limit of the block divided by 8.

The EIP says only "allowed by the block gas limit" for the total.

So EthLib applies the bound of one transaction to the whole block.

The Rationale of the EIP derives that bound from the gas.

The source is the specification of [EIP-7975][eip-7975].

[eip-7975]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7975.md#specification
-/
def checkPartialReceipts (gasLimits : List Nat) (blockGasLimit : Nat) (sizes : List Nat) :
    Except PartialReceiptsError Unit := do
  -- EIP-7975: the count of receipts matches the count of transactions.
  --
  -- A list still in parts has fewer, so EthLib checks only that it has no more.
  if gasLimits.length < sizes.length then throw (.tooMany sizes.length gasLimits.length)
  let indexed := (List.range sizes.length).zip (sizes.zip gasLimits)
  -- EIP-7975: each receipt is at most `gaslimit / 8` bytes, with the gas limit of its transaction.
  if let some (i, size, gas) := indexed.find? (fun (_, size, gas) => gas / 8 < size) then
    throw (.receiptTooLarge i size (gas / 8))
  -- The EIP bounds the total only by the block gas limit.
  --
  -- EthLib applies the bound `gaslimit / 8` to the block, as the Rationale derives it.
  if blockGasLimit / 8 < sizes.sum then throw (.totalTooLarge sizes.sum (blockGasLimit / 8))

/-- The size in bytes of the encoding of each receipt of the list that `data` encodes, in order.

Each size is that of the slice of `data` that the receipt was read from.

So no receipt is encoded again. -/
def receiptSizes (data : ByteArray) : Except RlpError (List Nat) := do
  match ← decode data with
  | .list _ => return (← listEncodings data).map (·.size)
  | .bytes _ => throw .bytesAsList

/-! ## The receipts that a node holds in part -/

/-- What a node holds of a block after a part of its receipts arrives. -/
inductive ReceiptsProgress where
  /-- The list is complete and matches the receipts root of the header. -/
  | complete (receipts : List Item)
  /-- The list is still cut short, and the node keeps what it holds to ask for the rest.

  Each receipt comes with the size in bytes of its encoding. -/
  | held (receipts : List (Item × Nat))
  /-- The node keeps nothing of the block, not even the part it held. -/
  | dropped
  deriving DecidableEq

/-- Whether a part of the receipts of a block can continue what a node holds of it.

The request must start right after the held receipts, and before eth/70 nothing is held or cut. -/
def continuesHeld (version : EthVersion) (held : List (Item × Nat)) (firstIndex : Nat)
    (incomplete : Bool) : Bool :=
  -- GetReceipts (0x0f): the first index serves the next receipts of a list received in part.
  --
  -- Before eth/70 a list always arrives whole, with no flag and nothing held.
  firstIndex == held.length && (decide (.eth70 ≤ version) || !incomplete && held.isEmpty)

/--
What a node holds of a block after the next part of its receipts arrives.

`held` is what it held, empty before the first part, and `part` is the list of the answer.

Each receipt comes with the size of its encoding in the answer, as the reader of sizes gives it.

`firstIndex` is the first index of the request when the block is its first, and 0 otherwise.

`incomplete` is the flag of the answer when the list is its last, and false otherwise.
-/
def receiveReceiptsPart (version : EthVersion) (fork : Fork) (receiptsRoot : Hash32)
    (gasLimits : List Nat) (blockGasLimit : Nat) (held : List (Item × Nat)) (firstIndex : Nat)
    (part : List (Item × Nat)) (incomplete : Bool) : ReceiptsProgress :=
  -- EthLib's reading: a part that does not continue the held receipts leaves nothing held.
  if !continuesHeld version held firstIndex incomplete then .dropped else
  let receipts := held ++ part
  if incomplete then
    -- EIP-7975: with the flag set, the list does not hold all the receipts of the block.
    --
    -- So it holds fewer receipts than the block has transactions.
    --
    -- Such a list cannot be checked against the header.
    --
    -- So it passes the checks of the EIP on all the receipts received so far, or it is rejected.
    if receipts.length < gasLimits.length then
      match checkPartialReceipts gasLimits blockGasLimit (receipts.map (·.2)) with
      | .ok () => .held receipts
      | .error _ => .dropped
    else .dropped
  -- Receipt Encoding and Validity: a complete list must match the receipts root of the header.
  --
  -- A failed root cannot tell which part is wrong, so the node drops the part it held too.
  --
  -- That is EthLib's reading, as the sources say nothing of the part held.
  else if receiptsMatch version fork receiptsRoot (receipts.map (·.1)) then
    .complete (receipts.map (·.1))
  else .dropped

/-! ## The answer of a node -/

/--
The receipts that a node sends for a GetReceipts request, from the receipt lists it holds.

`stored` gives the receipt list of a block by its hash, or none when the node does not have it.
-/
def serveReceipts (stored : Hash32 → Option (List Item)) (firstIndex : Nat) :
    List Hash32 → List (List Item)
  | [] => []
  | hash :: hashes =>
    match stored hash with
    -- The answer ends at the first block that the node does not have.
    | none => []
    -- The list of each block it has, in the order of the request.
    --
    -- Only the first list starts at receipt `firstIndex`; the lists after it are whole.
    | some full => full.drop firstIndex :: serveReceipts stored 0 hashes

/-- Whether the lists of an eth/70 answer follow the requested blocks, from the first one. -/
def servesReceiptsFrom (stored : Hash32 → Option (List Item)) (lastIncomplete : Bool) :
    Nat → List Hash32 → List (List Item) → Bool
  -- An answer may end before the last requested block.
  --
  -- A set flag needs a last list, so an empty answer has the flag clear.
  | _, _, [] => !lastIncomplete
  | firstIndex, hash :: hashes, list :: lists =>
    match stored hash with
    -- The node does not have the receipts of the block, so the answer must have ended before it.
    | none => false
    | some full =>
      -- The first list starts at receipt `firstIndex` and omits the earlier receipts.
      --
      -- An index past the end of the list leaves the first list empty.
      let wanted := full.drop firstIndex
      -- With the flag set, the last list misses its last receipts, at least one.
      --
      -- EIP-7975: the last list then does not hold all the receipts of its block.
      --
      -- EthLib accepts an empty last list, as neither source asks for one receipt.
      if lists.isEmpty && lastIncomplete then
        list.isPrefixOf wanted && decide (list.length < wanted.length)
      -- Every other list is complete, and the lists after the first start at receipt 0.
      else decide (list = wanted) && servesReceiptsFrom stored lastIncomplete 0 hashes lists
  -- No more lists than requested blocks.
  | _, [], _ :: _ => false

/--
Whether a Receipts answer follows the section Receipts (0x10) for a GetReceipts request.

`stored` gives the receipt list of a block by its hash, as the version sends it, or none.

The rule reads the lists only, so it leaves out the size condition of the flag.

The rule on the whole Receipts message adds that condition.

The sources are the sections [GetReceipts (0x0f)][get] and [Receipts (0x10)][receipts].

[EIP-7975][eip-7975] adds the first index and the flag.

Before eth/70, the source is the section Receipts (0x10) at [`b0c213d`][receipts69].

[get]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#getreceipts-0x0f
[receipts]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#receipts-0x10
[eip-7975]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7975.md#specification
[receipts69]: https://github.com/ethereum/devp2p/blob/b0c213de97978053a0f62c3ea4d23c0a3d8784bc/caps/eth.md#receipts-0x10
-/
def servesReceipts (version : EthVersion) (stored : Hash32 → Option (List Item))
    (firstIndex : Nat) (hashes : List Hash32) (lastIncomplete : Bool) (lists : List (List Item)) :
    Bool :=
  -- Before eth/70 the messages have no first index and no flag, and the rule ignores both.
  --
  -- Before eth/70, each list answers one requested block with its complete receipt list.
  --
  -- The text sets no order, and a list cannot name its block.
  --
  -- EthLib's reading: the lists keep the order of the request, as eth/70 then states.
  --
  -- The text does not ask for a list for every block, so a node may leave a block out.
  --
  -- The rule reads the content of the lists only, as the client cannot match a list to a block.
  if version < .eth70 then lists.isSublist (hashes.filterMap stored)
  -- From eth/70, the complete list of each requested block, in the order of the request.
  --
  -- A node that does not have the receipts of a block should end the answer at that block.
  --
  -- The first list should start at the first index of the request; EIP-7975 says shall.
  --
  -- EthLib's reading: these recommendations are the rule, as a list cannot name its block.
  --
  -- Basic Operation asks for soft limits on responses, with 2 MiB recommended for Receipts.
  --
  -- EthLib's reading: such a limit cuts the answer at the end, so any prefix passes.
  --
  -- A set flag cuts the last list short, as the whole list would pass 10 MiB in the message.
  --
  -- That size depends on the encoding of the whole message, so the rule on the message checks it.
  else servesReceiptsFrom stored lastIncomplete firstIndex hashes lists

end EthLib.Execution.Network
