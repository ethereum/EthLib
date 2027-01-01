module

public import EthLib.Execution.Blocks.Header
public import EthLib.Execution.Network.Protocol
public import EthLib.Execution.State.Account
public import EthLib.Execution.Trie.HexPrefix
public import EthLib.Execution.Trie.Proof

/-!
# `Execution.Network.Snap`

The snap capability, which a node uses to download the state of a recent block.

The source is [`execution/snap.md`][snap] of the devp2p specifications.

[snap]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md

- snap/1 has the IDs 0x00 to 0x07, as `snap.md` gave them at [`a1d196b`][snap1].
- snap/2, [EIP-8189][eip-8189], status Last Call, removes GetTrieNodes (0x06) and TrieNodes (0x07).
  It keeps their IDs reserved.
  It adds GetBlockAccessLists (0x08) and BlockAccessLists (0x09).

[snap1]: https://github.com/ethereum/devp2p/blob/a1d196b39a9ed2d16e623e1d7a2ba9f3d77ae08f/caps/snap.md
[eip-8189]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8189.md
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Serialization.Rlp

/-- A version of the snap capability.

Peers negotiate the version, so the messages depend on the version, not on the fork. -/
inductive SnapVersion where
  /-- snap/1: ranges of accounts and slots, byte codes and trie nodes. -/
  | snap1
  /-- snap/2: trie nodes give way to block access lists. -/
  | snap2
  deriving DecidableEq, Repr

namespace SnapVersion

/-- The version number, as a node announces it in Hello. -/
def number : SnapVersion → Nat
  | snap1 => 1
  | snap2 => 2

/-- The version with a number, if EthLib specifies one. -/
def ofNumber? : Nat → Option SnapVersion
  | 1 => some snap1
  | 2 => some snap2
  | _ => none

/-- The number of message IDs of a version: its highest message ID plus one.

snap/2 keeps 0x06 and 0x07 reserved, so its count reaches BlockAccessLists (0x09).

The IDs are the headings of [§Protocol Messages][messages].

The reserved IDs are in the snap/2 entry of [§Change Log][log].

[messages]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#protocol-messages
[log]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#change-log -/
def messageCount : SnapVersion → Nat
  | snap1 => 0x08
  | snap2 => 0x0a

end SnapVersion

/-- The name of the capability, `snap` in ASCII, from the first paragraph of [`snap.md`][snap].

[snap]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#ethereum-snapshot-protocol-snap -/
def SNAP_NAME : ByteArray := ⟨#[0x73, 0x6e, 0x61, 0x70]⟩

/-- The capability of a version, as a node lists it in Hello. -/
def SnapVersion.capability (v : SnapVersion) : Networking.Devp2p.Capability :=
  { name := SNAP_NAME, version := v.number }

/-- The number of message IDs of a capability, for the multiplexing of RLPx.

It is the count of an eth or snap version that EthLib specifies, and 0 for any other.

The source is [RLPx][rlpx], section Message ID-based Multiplexing.

[rlpx]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/transport/rlpx.md#message-id-based-multiplexing -/
def capabilityLength (c : Networking.Devp2p.Capability) : Nat :=
  -- RLPx: each capability states how many message IDs it needs.
  --
  -- EthLib knows the counts of eth and snap only, and gives 0 to any other.
  if c.name = SNAP_NAME then ((SnapVersion.ofNumber? c.version).map (·.messageCount)).getD 0
  else ethLength c

/-! ## Accounts in slim form -/

/-- The slim form of an account: the empty root and the empty code hash as empty strings.

An account crosses the wire in this form. -/
def slimAccount (account : State.Account) (storageRoot : Hash32) : Item :=
  -- Data format: the fields of the account in their order, the nonce and the balance first.
  .list [Codec.toItem account.nonce, Codec.toItem account.balance,
    -- Data format: the root of the empty trie becomes the empty string, `0x80` in RLP.
    if storageRoot = Trie.emptyTrieRoot Cryptography.Hash.Keccak.keccak256 then .bytes .empty
    else Codec.toItem storageRoot,
    -- Data format: the hash of empty code becomes the empty string as well.
    if account.codeHash = State.EMPTY_CODE_HASH then .bytes .empty
    else Codec.toItem account.codeHash]

/-- The account and its storage root in slim form.

An empty storage root is the root of the empty trie.

An empty code hash is the hash of empty code. -/
def ofSlimAccount (item : Item) : Except RlpError (State.Account × Hash32) := do
  match ← item.fields 4 with
  | [n, b, r, c] =>
    -- Data format, read back: the empty string is the root of the empty trie.
    let root ←
      if r = .bytes .empty then pure (Trie.emptyTrieRoot Cryptography.Hash.Keccak.keccak256)
      else r.field 2
    -- The empty string also stands for the hash of empty code.
    let code ← if c = .bytes .empty then pure State.EMPTY_CODE_HASH else c.field 3
    return ({ nonce := ← n.field 0, balance := ← b.field 1, codeHash := code }, root)
  | items => throw (.wrongFieldCount 4 items.length)

/-- The value of an account in the state trie, from its body in slim form.

There is none when the body is not the slim form itself, such as another encoding of the account.

A byte string that holds the encoding of the slim form is not the slim form either. -/
def fullAccount (body : Item) : Option ByteArray := do
  let .ok (account, storageRoot) := ofSlimAccount body | none
  -- snap.md types the body of an account `B`, a byte string.
  --
  -- On the network the body is the slim form itself, an RLP list nested in the entry.
  --
  -- EthLib reads and writes that list.
  --
  -- EthLib's rule, not in snap.md: the body is the slim form itself, so an account has one body.
  --
  -- So an account with nonce 1, balance 2, no storage and no code is `c4 01 02 80 80` in its entry.
  --
  -- A byte string that holds those bytes, `85 c4 01 02 80 80`, is not an account body.
  if slimAccount account storageRoot ≠ body then none
  -- `p(a)` of Yellow Paper §4.1: `RLP((sigma[a]_n, sigma[a]_b, sigma[a]_s, sigma[a]_c))`.
  (State.encodeAccount account storageRoot).toOption

/-! ## Messages -/

/-- An entry of a range: the hash of its key, which is its path in the trie, and its data.

An account carries its body in slim form as an RLP item, and a slot carries its data as bytes. -/
structure RangeEntry (α : Type) where
  /-- The hash of the account address or of the storage slot key. -/
  hash : Hash32
  /-- The account body in slim form, or the slot data. -/
  data : α
  deriving DecidableEq

/-- An entry as the RLP list `[hash, data]`. -/
def RangeEntry.toItem {α : Type} [Codec α] (e : RangeEntry α) : Item :=
  .list [Codec.toItem e.hash, Codec.toItem e.data]

/-- The entry in the RLP list `[hash, data]`. -/
def RangeEntry.ofItem {α : Type} [Codec α] (item : Item) : Except RlpError (RangeEntry α) := do
  match ← item.fields 2 with
  | [h, d] => return { hash := ← h.field 0, data := ← d.field 1 }
  | items => throw (.wrongFieldCount 2 items.length)

instance {α : Type} [Codec α] : Codec (RangeEntry α) := ⟨RangeEntry.toItem, RangeEntry.ofItem⟩

/-- A message of the snap capability.

The Merkle proofs of a range are carried as lists of trie nodes. -/
inductive SnapMessage where
  /-- GetAccountRange (0x00): `[reqID, rootHash, startingHash, limitHash, responseBytes]`. -/
  | getAccountRange (requestId : UInt64) (root start limit : Hash32) (responseBytes : Nat)
  /-- AccountRange (0x01): `[reqID, [[accHash, accBody], ...], [node, ...]]`.

  Each body is the slim form of its account, nested as an RLP list. -/
  | accountRange (requestId : UInt64) (accounts : List (RangeEntry Item)) (proof : List ByteArray)
  /-- GetStorageRanges (0x02):
  `[reqID, rootHash, [accountHash, ...], startingHash, limitHash, responseBytes]`. -/
  | getStorageRanges (requestId : UInt64) (root : Hash32) (accounts : List Hash32)
      (start limit : ByteArray) (responseBytes : Nat)
  /-- StorageRanges (0x03): `[reqID, [[[slotHash, slotData], ...], ...], [node, ...]]`. -/
  | storageRanges (requestId : UInt64) (slots : List (List (RangeEntry ByteArray)))
      (proof : List ByteArray)
  /-- GetByteCodes (0x04): `[reqID, [hash, ...], bytes]`. -/
  | getByteCodes (requestId : UInt64) (hashes : List Hash32) (responseBytes : Nat)
  /-- ByteCodes (0x05): `[reqID, [code, ...]]`. -/
  | byteCodes (requestId : UInt64) (codes : List ByteArray)
  /-- GetTrieNodes (0x06) of snap/1: `[reqID, rootHash, [[accPath, slotPath, ...], ...], bytes]`.
  -/
  | getTrieNodes (requestId : UInt64) (root : Hash32) (paths : List (List ByteArray))
      (responseBytes : Nat)
  /-- TrieNodes (0x07) of snap/1: `[reqID, [node, ...]]`. -/
  | trieNodes (requestId : UInt64) (nodes : List ByteArray)
  /-- GetBlockAccessLists (0x08) of snap/2: `[reqID, [hash, ...], bytes]`. -/
  | getBlockAccessLists (requestId : UInt64) (hashes : List Hash32) (responseBytes : Nat)
  /-- BlockAccessLists (0x09) of snap/2: `[reqID, [bal, ...]]`.

  Each access list is its RLP item, or the empty string when the peer does not have it. -/
  | blockAccessLists (requestId : UInt64) (lists : List Encoded)
  deriving DecidableEq

/-- Every way a snap message can be rejected. -/
inductive SnapError where
  /-- The version does not use the message ID. -/
  | unknownId (id : Nat)
  /-- The data is not RLP of the shape that the message asks for. -/
  | rlp (error : RlpError)
  /-- A compact trie node path of GetTrieNodes is longer than 32 bytes. -/
  | pathLength (size : Nat)
  /-- A trie node path of GetTrieNodes is not a valid compact encoding. -/
  | compactPath (error : Trie.HexPrefixError)
  /-- A list of trie node paths of GetTrieNodes is empty, so it names no account. -/
  | emptyPathGroup
  /-- The account of a list of storage paths of GetTrieNodes does not have 32 bytes. -/
  | accountHashLength (size : Nat)
  deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, for the C exports.

A new constructor takes a new code, so that each code keeps its meaning.

The codes 3 and 4 belong to the errors of a range answer, so the path errors start at 5. -/
def SnapError.code : SnapError → UInt32
  | .unknownId _ => 1
  | .rlp _ => 2
  | .pathLength _ => 5
  | .compactPath _ => 6
  | .emptyPathGroup => 7
  | .accountHashLength _ => 8

namespace SnapMessage

/-- The message ID, from the headings of [§Protocol Messages][messages].

GetTrieNodes (0x06) and TrieNodes (0x07) are the headings of snap/1 at [`a1d196b`][snap1].

[messages]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#protocol-messages
[snap1]: https://github.com/ethereum/devp2p/blob/a1d196b39a9ed2d16e623e1d7a2ba9f3d77ae08f/caps/snap.md#gettrienodes-0x06 -/
def id : SnapMessage → Nat
  | getAccountRange .. => 0x00
  | accountRange .. => 0x01
  | getStorageRanges .. => 0x02
  | storageRanges .. => 0x03
  | getByteCodes .. => 0x04
  | byteCodes .. => 0x05
  | getTrieNodes .. => 0x06
  | trieNodes .. => 0x07
  | getBlockAccessLists .. => 0x08
  | blockAccessLists .. => 0x09

/-- The data of the message, as one RLP item. -/
def toItem : SnapMessage → Item
  | getAccountRange i r s l b =>
    .list [Codec.toItem i, Codec.toItem r, Codec.toItem s, Codec.toItem l, Codec.toItem b]
  | accountRange i as p => .list [Codec.toItem i, Codec.toItem as, Codec.toItem p]
  | getStorageRanges i r as s l b =>
    .list [Codec.toItem i, Codec.toItem r, Codec.toItem as, Codec.toItem s, Codec.toItem l,
      Codec.toItem b]
  | storageRanges i ss p => .list [Codec.toItem i, Codec.toItem ss, Codec.toItem p]
  | getByteCodes i hs b => .list [Codec.toItem i, Codec.toItem hs, Codec.toItem b]
  | byteCodes i cs => .list [Codec.toItem i, Codec.toItem cs]
  | getTrieNodes i r ps b => .list [Codec.toItem i, Codec.toItem r, Codec.toItem ps, Codec.toItem b]
  | trieNodes i ns => .list [Codec.toItem i, Codec.toItem ns]
  | getBlockAccessLists i hs b => .list [Codec.toItem i, Codec.toItem hs, Codec.toItem b]
  -- snap.md types an entry `B`, but hashes it as the Keccak-256 hash of the RLP of the list.
  --
  -- An access list is an RLP list.
  --
  -- So EthLib embeds each list as its item, as EIP-8189 describes the message.
  -- https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8189.md#specification
  | blockAccessLists i ls => .list [Codec.toItem i, .list (ls.map (·.item))]

/-- Whether a version uses a message ID: 0x06 and 0x07 on snap/1, 0x08 and 0x09 on snap/2. -/
def usesId (version : SnapVersion) (id : Nat) : Bool :=
  -- 0x00 to 0x05 on both versions; 0x06 and 0x07 on snap/1; 0x08 and 0x09 on snap/2, by EIP-8189.
  id < 0x06 || (version = .snap1 && id < 0x08) || (version = .snap2 && 0x08 ≤ id && id < 0x0a)

/-- The message with the ID `id` and the data `item`, on the version `version`.

The caller passes the encoding of `item` as `data`.

Each access list keeps its own encoding, cut from `data`. -/
def ofItem (version : SnapVersion) (id : Nat) (item : Item) (data : ByteArray) :
    Except SnapError SnapMessage := do
  if !usesId version id then throw (.unknownId id)
  Except.mapError .rlp do
    -- Each message is the list of its fields, in the order that Protocol Messages writes them.
    match id, ← item.toItems with
    | 0x00, [i, r, s, l, b] =>
      return getAccountRange (← i.field 0) (← r.field 1) (← s.field 2) (← l.field 3) (← b.field 4)
    | 0x01, [i, as, p] => return accountRange (← i.field 0) (← as.field 1) (← p.field 2)
    | 0x02, [i, r, as, s, l, b] =>
      return getStorageRanges (← i.field 0) (← r.field 1) (← as.field 2) (← s.field 3)
        (← l.field 4) (← b.field 5)
    | 0x03, [i, ss, p] => return storageRanges (← i.field 0) (← ss.field 1) (← p.field 2)
    | 0x04, [i, hs, b] => return getByteCodes (← i.field 0) (← hs.field 1) (← b.field 2)
    | 0x05, [i, cs] => return byteCodes (← i.field 0) (← cs.field 1)
    | 0x06, [i, r, ps, b] =>
      return getTrieNodes (← i.field 0) (← r.field 1) (← ps.field 2) (← b.field 3)
    | 0x07, [i, ns] => return trieNodes (← i.field 0) (← ns.field 1)
    | 0x08, [i, hs, b] => return getBlockAccessLists (← i.field 0) (← hs.field 1) (← b.field 2)
    -- BlockAccessLists: each entry keeps its bytes, as its hash must match the one of its header.
    --
    -- Each list keeps the bytes it was read from, so its hash never encodes it again.
    | 0x09, [i, ls] =>
      let requestId ← i.field 0
      let lists ← ls.toItems.mapError (.inField 1)
      return blockAccessLists requestId (← Encoded.zip lists (← payloadEncodings data))
    | _, items => throw (.wrongFieldCount (expectedFields id) items.length)
where
  /-- The number of fields of the message with an ID. -/
  expectedFields : Nat → Nat
    | 0x00 => 5
    | 0x02 => 6
    | 0x05 | 0x07 | 0x09 => 2
    | 0x06 => 4
    | _ => 3

/-- The message with the ID `id` whose data is the RLP encoding `data`. -/
def decode (version : SnapVersion) (id : Nat) (data : ByteArray) :
    Except SnapError SnapMessage := do
  ofItem version id (← (Serialization.Rlp.decode data).mapError .rlp) data

/-- The RLP encoding of the data of a message. -/
def encode (m : SnapMessage) : Except SnapError ByteArray :=
  (Serialization.Rlp.encode m.toItem).mapError .rlp

/-- The access lists of a message, each with the bytes it was read from.

Every other message has none. -/
def encodedItems : SnapMessage → List Encoded
  | blockAccessLists _ ls => ls
  | _ => []

/-- The request ID that every snap message carries first.

It is a 64-bit integer, as in the eth capability. -/
def requestId : SnapMessage → UInt64
  | getAccountRange i .. | accountRange i .. | getStorageRanges i .. | storageRanges i ..
  | getByteCodes i .. | byteCodes i .. | getTrieNodes i .. | trieNodes i ..
  | getBlockAccessLists i .. | blockAccessLists i .. => i

/-- Whether `response` answers `request`.

It is the response type of the request type, and it repeats the request ID. -/
def answers (request response : SnapMessage) : Bool :=
  -- Each response type with its request type, and the same request ID.
  match request, response with
  | getAccountRange i .., accountRange j .. => i == j
  | getStorageRanges i .., storageRanges j .. => i == j
  | getByteCodes i .., byteCodes j .. => i == j
  | getTrieNodes i .., trieNodes j .. => i == j
  | getBlockAccessLists i .., blockAccessLists j .. => i == j
  | _, _ => false

end SnapMessage

/-! ## Checks of responses -/

/--
Whether the codes of a ByteCodes answer a request of the code hashes `requested`.

The codes come in the order of the request.

The peer skips the codes it does not have, as the section GetByteCodes (0x04) says.

So the hashes of the codes form a sublist of the requested hashes.
-/
def codesAnswer (requested : List Hash32) (codes : List ByteArray) : Bool :=
  -- ByteCodes: the hash of each code, in the order of the request, with gaps and a missing tail.
  (codes.map Cryptography.Hash.Keccak.keccak256).isSublist requested

/--
Whether the access lists of a BlockAccessLists answer a request, by position.

`expected` holds the access list hash of the header of each requested block.
-/
def accessListsAnswer (expected : List Hash32) (lists : List Encoded) : Bool :=
  -- The peer may cut the list short from the tail, as the section BlockAccessLists (0x09) says.
  --
  -- So there are no more entries than requests.
  lists.length ≤ expected.length &&
    -- The peer puts the empty string for a list it does not have, as that section also says.
    --
    -- Every other entry must hash to the access list hash of its block.
    --
    -- The hash reads the bytes that the entry was read from.
    --
    -- The decoder keeps those bytes as its encoding.
    (lists.zip expected).all fun (list, hash) =>
      list.item == .bytes .empty || Cryptography.Hash.Keccak.keccak256 list.bytes == hash

/-- The block access list hashes in the Glamsterdam headers, in order.

See [EIP-7928, Block Structure Modification][bal].

[bal]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7928.md#block-structure-modification -/
def accessListHashes (headers : List (Blocks.Header .glamsterdam)) : List Hash32 :=
  headers.map fun header => header.blockAccessListHash (by decide)

/-- Whether the locally authenticated headers hash to the requested block hashes in order.

Both [eth/71][eth] and [snap/2][snap] check each list against its corresponding header.

EthLib's reading: that header is the one that hashes to the block hash requested at its position.

The caller authenticates the headers: this check does not validate them.

[eth]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8159.md#validation
[snap]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8189.md#validation -/
def accessListHeadersMatch (headers : List (Blocks.Header .glamsterdam))
    (requested : List Hash32) : Bool :=
  -- Compare the full lists, including repeated positions and any tail the peer omits.
  (headers.mapM Blocks.Header.hash).toOption == some requested

/-- Whether the snap/2 reply has the right kind and ID and the headers match the request. -/
def SnapMessage.matchesAccessListRequest (headers : List (Blocks.Header .glamsterdam))
    (request response : SnapMessage) : Bool :=
  match request with
  | .getBlockAccessLists _ hashes _ =>
    request.answers response && accessListHeadersMatch headers hashes
  | _ => false

/-- Check a snap/2 reply against one authenticated Glamsterdam header per requested block. -/
def SnapMessage.checkAccessListsResponse (headers : List (Blocks.Header .glamsterdam))
    (request response : SnapMessage) : Bool :=
  matchesAccessListRequest headers request response &&
    accessListsAnswer (accessListHashes headers) response.encodedItems

/-! ## Trie node paths -/

/-- A path in a trie, as nibbles from the root. -/
abbrev TriePath := List Trie.Nibble

/--
The trie node path that the bytes of a GetTrieNodes request name, as [snap/1][snap1] reads them.

A node path is compact encoded, so this reads every path but the account of a storage group.

[snap1]: https://github.com/ethereum/devp2p/blob/a1d196b39a9ed2d16e623e1d7a2ba9f3d77ae08f/caps/snap.md#gettrienodes-0x06
-/
def readPath (bytes : ByteArray) : Except SnapError TriePath :=
  -- The text reads a path of fewer than 32 bytes as compact, and one of 32 bytes as full.
  --
  -- A compact path of 62 or 63 nibbles also has 32 bytes, so the length cannot tell them apart.
  --
  -- So this check reads by position: only the first path of a list of storage paths is full.
  --
  -- Every other path names a node, and a node at 64 nibbles needs two hashes that share 63.
  --
  -- So every path read here is compact, and up to 63 nibbles a compact path has at most 32 bytes.
  if bytes.size ≤ 32 then
    -- It is read as `HP(x, t)` of Appendix C of the Yellow Paper, and its flag `t` is dropped.
    match Trie.compactToNibbleList bytes with
    | .ok decoded => .ok decoded.path
    | .error e => .error (.compactPath e)
  -- A path of more than 32 bytes is an error.
  else .error (.pathLength bytes.size)

/--
The account that the first path of a list of storage paths names, as [snap/1][snap1] reads it.

That path is the full path of the account: its hash, plain binary encoded.

[snap1]: https://github.com/ethereum/devp2p/blob/a1d196b39a9ed2d16e623e1d7a2ba9f3d77ae08f/caps/snap.md#gettrienodes-0x06
-/
def readAccountHash (bytes : ByteArray) : Except SnapError TriePath :=
  -- The 32 bytes read as 64 nibbles, the high one of each byte first.
  if bytes.size = 32 then .ok (Trie.bytesToNibbleList bytes)
  else .error (.accountHashLength bytes.size)

/-- One list of paths of GetTrieNodes: an account node, or storage nodes of one account. -/
inductive PathGroup where
  /-- The node at a path in the account trie. -/
  | account (path : TriePath)
  /-- The nodes at some paths in the storage trie of the account with a hash; at least one. -/
  | storage (account : TriePath) (slots : List TriePath) (nonempty : slots ≠ [])
  deriving DecidableEq

/--
The group that one list of paths names.

A list of one path names an account node.

The first path of a longer list is the hash of an account.

The others name nodes of its storage trie.
-/
def readGroup : List ByteArray → Except SnapError PathGroup
  | [] => .error .emptyPathGroup
  -- One path: a node of the account trie.
  | [path] => return .account (← readPath path)
  -- More: the first path names the account, and the others name nodes of its storage trie.
  | account :: slot :: more => do
    let account ← readAccountHash account
    let slot ← readPath slot
    let more ← more.mapM readPath
    return .storage account (slot :: more) (List.cons_ne_nil _ _)

/-- The groups that the lists of paths of a GetTrieNodes request name, in order. -/
def readGroups (paths : List (List ByteArray)) : Except SnapError (List PathGroup) :=
  paths.mapM readGroup

/-- The number of trie nodes that the groups ask for: one per account, one per storage path. -/
def nodeCount (groups : List PathGroup) : Nat :=
  (groups.map fun
    | .account _ => 1
    | .storage _ slots _ => slots.length).sum

/--
Whether the nodes of a TrieNodes answer fit a request of the groups, by count.

The nodes are requested by path, not by hash, so they are checked here by count only.
-/
def trieNodesAnswer (groups : List PathGroup) (nodes : List ByteArray) : Bool :=
  -- The nodes come in the order of the request, and the peer may cut the answer short.
  --
  -- The source asks a peer without the state for no node, and any other answer for at least one.
  --
  -- The check cannot tell the two apart, so it accepts an empty answer.
  --
  -- At most one node per path asked for; an empty answer passes.
  nodes.length ≤ nodeCount groups

/-! ## The account range that a node sends -/

/-- The accounts of the state trie under a state root, when the node has them.

Each account carries its body in slim form.

The rules below assume strictly increasing hashes, which the type does not enforce. -/
abbrev AccountsByRoot : Type := (stateRoot : Hash32) → Option (List (RangeEntry Item))

/--
The accounts that a GetAccountRange request asks for, in order.

They are those from the starting hash up to the limit hash, both included.

The first account after the limit hash, if any, follows them.
-/
def accountRangeWanted (accountsAt : AccountsByRoot) (root start limit : Hash32) :
    Option (List (RangeEntry Item)) := do
  -- None when the node does not have the state of the root.
  let stored ← accountsAt root
  -- The accounts from the starting hash on, the starting hash included.
  --
  -- The comparison of the bytes, from the first, is the order of the keys in the trie.
  let fromStart := stored.filter fun entry => !decide (entry.hash.toList < start.toList)
  -- The limit hash is the account hash after which to stop serving data.
  let inside := fromStart.filter fun entry => !decide (limit.toList < entry.hash.toList)
  -- If no accounts exist between the two hashes, the first account after the limit hash.
  --
  -- EthLib's reading: a node may send that account after others too.
  --
  -- It shows that no account lies between the last one inside and the limit hash.
  --
  -- EthLib's reading: with the start past the limit hash, it is the first one from the start.
  return inside ++ (fromStart.filter fun entry => decide (limit.toList < entry.hash.toList)).take 1

/--
Whether an AccountRange answer follows the section GetAccountRange (0x00) for its request.

`accountsAt` gives, under a state root, the accounts by increasing hash with their slim bodies.

Unlike the rule for storage, it reads the limit hash.

It leaves the proof to the range check of the requester.

The sources are the sections [GetAccountRange (0x00)][get] and [AccountRange (0x01)][range].

[get]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#getaccountrange-0x00
[range]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#accountrange-0x01
-/
def servesAccountRange (accountsAt : AccountsByRoot) (root start limit : Hash32)
    (accounts : List (RangeEntry Item)) (proof : List ByteArray) : Bool :=
  -- The rule judges one answer, so it cannot ask that the node always answers.
  --
  -- The proof must cover the starting hash and the last account sent.
  --
  -- The range check of the requester decides that, so the rule leaves the proof out.
  --
  -- The byte limit is soft, and the node may send less data, so a shorter answer passes.
  match accountRangeWanted accountsAt root start limit with
  -- Without the state of the root, the node must send the empty reply.
  --
  -- That reply holds no account and no proof.
  | none => accounts.isEmpty && proof.isEmpty
  | some wanted =>
    -- Consecutive accounts from the starting hash, so the wanted accounts up to some point.
    accounts.isPrefixOf wanted &&
      -- The node must return at least one account, unless none is wanted.
      (wanted.isEmpty || !accounts.isEmpty)

/-! ## The storage ranges that a node sends -/

/-- Whether ranges follow wanted ranges: whole ones in order, then a prefix of the next one. -/
def rangesPrefix {α : Type} [DecidableEq α] : List (List α) → List (List α) → Bool
  -- An answer may stop before the last wanted range.
  | _, [] => true
  -- The last range sent may stop before the end of its wanted range.
  | wanted :: _, [range] => range.isPrefixOf wanted
  -- Every range before the last is whole.
  | wanted :: rest, range :: ranges => decide (range = wanted) && rangesPrefix rest ranges
  -- No more ranges than wanted ones.
  | [], _ :: _ => false

/-- The slots of each account by increasing hash, under a state root, when the node has them. -/
abbrev StorageByRoot : Type :=
  (stateRoot : Hash32) → Option ((accountHash : Hash32) → Option (List (RangeEntry ByteArray)))

/--
The slots that a GetStorageRanges request asks for, one range for each requested account.

`storage` gives, under a state root, the slots of each account by increasing hash.
-/
def storageRangesWanted
    (storage : StorageByRoot)
    (root : Hash32) (accounts : List Hash32) (start : Hash32) :
    Option (List (List (RangeEntry ByteArray))) := do
  -- None when the node does not have the state of the root.
  let slotsOf ← storage root
  -- The slots of each requested account, in the order of the request.
  --
  -- None when the node does not have one of the accounts.
  --
  -- An account that does not exist counts as missing; the caller is expected to ask for none.
  let stored ← accounts.mapM slotsOf
  -- A single account is served from the starting hash on, the starting hash included.
  --
  -- The comparison of the bytes, from the first, is the order of the keys in the trie.
  if accounts.length = 1 then
    return stored.map (·.filter fun entry => !decide (entry.hash.toList < start.toList))
  -- Several accounts are served as whole ranges.
  --
  -- EthLib's reading, as in the range check: the starting hash serves one account only.
  else return stored

/--
Whether a StorageRanges answer follows the section GetStorageRanges (0x02) for its request.

`storage` gives, under a state root, the slots of each account by increasing hash.

The caller passes the starting hash on 32 bytes, and an empty one as the zero hash.

The sources are the sections [GetStorageRanges (0x02)][get] and [StorageRanges (0x03)][ranges].

[get]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#getstorageranges-0x02
[ranges]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#storageranges-0x03
-/
def servesStorageRanges
    (storage : StorageByRoot)
    (root : Hash32) (accounts : List Hash32) (start : Hash32)
    (slots : List (List (RangeEntry ByteArray))) (proof : List ByteArray) : Bool :=
  -- The rule judges one answer, so it cannot ask that the node always answers.
  --
  -- The proof must cover the starting hash and the last slot sent.
  --
  -- The range check of the requester decides that, so the rule leaves the proof out.
  --
  -- The byte limit is soft, and the node may send less data, so any shorter answer passes.
  --
  -- EthLib's reading: the limit hash binds no answer, and a slot past it counts as existing.
  match storageRangesWanted storage root accounts start with
  -- Without the state of the root or of a requested account, the node must send the empty reply.
  --
  -- That reply holds no range and no proof.
  | none => slots.isEmpty && proof.isEmpty
  | some wanted =>
    -- At most one list of slots for each account, in the order of the request.
    --
    -- Several accounts: whole ranges, up to the first one that does not fit, which may stop early.
    --
    -- One account: the slots from the starting hash, up to the last one or a full packet.
    --
    -- The section says should for both, and EthLib takes them as the rule.
    rangesPrefix wanted slots &&
      -- The node must send at least one slot, unless none exists.
      (wanted.flatten.isEmpty || !slots.flatten.isEmpty) &&
      -- StorageRanges holds one list per account, so an account with no slot gets an empty list.
      --
      -- EthLib's reading: with the state, the answer holds the list of the first account.
      --
      -- So it is never the empty reply of a node without the state.
      (accounts.isEmpty || !slots.isEmpty)

/-! ## The bytecodes that a node sends

[GetByteCodes (0x04)][get] requires a node to skip unavailable codes and keep the request order.

It must send at least one code if it has any, and [ByteCodes (0x05)][codes] may end early.

[get]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#getbytecodes-0x04
[codes]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#bytecodes-0x05
-/

/-- Whether the codes of a ByteCodes answer follow GetByteCodes, given the code at each hash. -/
def servesCodes (stored : Hash32 → Option ByteArray) (hashes : List Hash32)
    (codes : List ByteArray) : Bool :=
  -- The rule judges one answer, so it cannot ask that the node always answers.
  --
  -- Each unavailable hash drops out, with no placeholder.
  --
  -- `stored` decides whether the code of the empty code hash is available.
  --
  -- No source forbids a request that names one hash twice, and each position wants its code.
  let available := hashes.filterMap stored
  -- The section explains gaps as unavailable codes and a missing suffix as a limit of the node.
  --
  -- EthLib's reading: a shorter answer drops a suffix of the available codes.
  --
  -- The byte limit is soft, so the rule leaves it out.
  codes.isPrefixOf available &&
    -- The node must return at least one code, unless none of the requested codes is available.
    (available.isEmpty || !codes.isEmpty)

/-! ## The trie nodes that a snap/1 node sends

[GetTrieNodes (0x06)][get] requires the nodes in the order of the request.

Without the state of the root or of a requested account path, the answer must be empty.

[TrieNodes (0x07)][nodes] allows fewer nodes than requested.

[get]: https://github.com/ethereum/devp2p/blob/a1d196b39a9ed2d16e623e1d7a2ba9f3d77ae08f/caps/snap.md#gettrienodes-0x06
[nodes]: https://github.com/ethereum/devp2p/blob/a1d196b39a9ed2d16e623e1d7a2ba9f3d77ae08f/caps/snap.md#trienodes-0x07
-/

/--
The trie nodes that a peer can read at the requested state root.

Nothing ties the two lookups to each other or to a trie under the root.
-/
structure TrieNodeSource where
  /-- The node at a path in the account trie, when the peer can read it. -/
  account : TriePath → Option ByteArray
  /-- The storage nodes of an account by path, when the peer has the account. -/
  storage : TriePath → Option (TriePath → Option ByteArray)

/-- The nodes that the groups ask for, in the order of the request, or none if one is missing. -/
def trieNodesWanted (source : TrieNodeSource) : List PathGroup → Option (List ByteArray)
  | [] => some []
  | .account path :: rest => do
    let node ← source.account path
    return node :: (← trieNodesWanted source rest)
  | .storage account slots _ :: rest => do
    -- The account path selects the trie, and only the storage paths ask for nodes.
    let read ← source.storage account
    let nodes ← slots.mapM read
    return nodes ++ (← trieNodesWanted source rest)

/-- Whether a TrieNodes answer follows GetTrieNodes, given the nodes at the root, if held. -/
def servesTrieNodes (held : Option TrieNodeSource) (groups : List PathGroup)
    (nodes : List ByteArray) : Bool :=
  -- The rule judges one answer, so it cannot ask that the node always answers.
  --
  -- The source reads the first path of each group as a path in the account trie.
  --
  -- EthLib's reading: an account node path and the account of a storage group are account paths.
  --
  -- The source expects the caller to ask only for existing nodes, and says no more of the others.
  match held.bind (trieNodesWanted · groups) with
  -- Without the state or a requested account path, the node must send the empty reply.
  --
  -- EthLib's reading: one missing account path is enough, even one past the soft limit.
  --
  -- EthLib's reading: a storage node that the peer cannot read counts as missing state too.
  --
  -- That goes beyond the source, which leaves such a request open.
  | none => nodes.isEmpty
  | some wanted =>
    -- The nodes carry no paths, so a shorter answer is the wanted nodes up to some point.
    --
    -- The byte limit is soft, so the rule leaves it out.
    nodes.isPrefixOf wanted &&
      -- The node must return at least one node; only an empty request wants none.
      (wanted.isEmpty || !nodes.isEmpty)

/-- Keep the nodes through the first one that reaches the soft byte limit.

EthLib chooses to keep the node that reaches the limit. -/
def nodesUpToBytes (limit : Nat) : List ByteArray → List ByteArray
  | [] => []
  | node :: rest =>
    -- GetTrieNodes: the node must return at least one trie node, even at a limit of zero.
    --
    -- EthLib chooses to count the node bytes alone.
    node :: if limit ≤ node.size then [] else nodesUpToBytes (limit - node.size) rest

/-- The TrieNodes reply to a snap/1 GetTrieNodes request, given the source at the root, if held. -/
def trieNodesReply (held : Option TrieNodeSource) (groups : List PathGroup) (limit : Nat) :
    List ByteArray :=
  -- GetTrieNodes: a missing account path empties the reply, even one past the cut.
  --
  -- EthLib's reading: so does a storage node that the peer cannot read.
  match held.bind (trieNodesWanted · groups) with
  | none => []
  | some wanted => nodesUpToBytes limit wanted

/-! ## The block access lists that a node sends -/

/-- The entry of one block in a BlockAccessLists reply, even if the list is unavailable. -/
def accessListEntry (stored : Hash32 → Option Encoded) (hash : Hash32) : Encoded :=
  match stored hash with
  | some list => list
  -- The RLP empty string, `0x80`, stands at the position of an unavailable list.
  --
  -- Both versions count a list before EIP-7928 or beyond its retention period as unavailable.
  --
  -- The entry is not collapsed, while ByteCodes skips the position of an unavailable code.
  | none => { item := .bytes .empty, bytes := ⟨#[0x80]⟩ }

/--
The entries that a GetBlockAccessLists request asks for, one for each block hash, in order.

`stored` gives the encoded access list of a block by its hash, or none when it is unavailable.
-/
def accessListsWanted (stored : Hash32 → Option Encoded) (hashes : List Hash32) : List Encoded :=
  -- Each entry corresponds to the hash at its position, on eth/71 and on snap/2.
  --
  -- No source forbids a request that names one block twice, and each position gets its own entry.
  hashes.map (accessListEntry stored)

/-- A reply to GetBlockAccessLists on snap/2, up to a soft limit on the encoded entries.

See [GetBlockAccessLists (0x08)][get], [BlockAccessLists (0x09)][lists] and [EIP-8189][eip].

[get]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#getblockaccesslists-0x08
[lists]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#blockaccesslists-0x09
[eip]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8189.md#getblockaccesslists-0x08
-/
def accessListsUpToBytes (stored : Hash32 → Option Encoded) (limit : Nat) :
    List Hash32 → List Encoded
  | [] => []
  | hash :: rest =>
    -- Unlike GetAccountRange, no rule asks for at least one entry, so a cut can leave none.
    --
    -- EthLib chooses to read no block with a zero budget.
    if limit = 0 then [] else
      let entry := accessListEntry stored hash
      -- EIP-8189 bounds the cumulative size of the access list data.
      --
      -- EthLib's reading: that is the sum of the encoded entries, one byte for each missing list.
      --
      -- EthLib chooses to keep the entry that reaches or passes the limit, then to stop.
      entry :: accessListsUpToBytes stored (limit - entry.bytes.size) rest

/--
Whether the entries of a BlockAccessLists answer follow the rule for its request.

`stored` gives the encoded access list of a block by its hash, or none when it is unavailable.

snap/2 states the rule in [GetBlockAccessLists (0x08)][get] and [BlockAccessLists (0x09)][lists].

eth/71 states it in [BlockAccessLists (0x13)][eth] and [EIP-8159][eip], with a [soft limit][limit].

[get]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#getblockaccesslists-0x08
[lists]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/snap.md#blockaccesslists-0x09
[eth]: https://github.com/ethereum/devp2p/blob/9a2eb4d5b9f652063eb28e55753fb877a311e07d/execution/eth.md#blockaccesslists-0x13
[eip]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8159.md#blockaccesslists-0x13
[limit]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8159.md#response-size-limit
-/
def servesAccessLists (stored : Hash32 → Option Encoded) (hashes : List Hash32)
    (lists : List Encoded) : Bool :=
  -- The rule judges one answer, so it cannot ask that the node always answers.
  --
  -- On snap/2 a node may send less than requested, and it then truncates the answer from the tail.
  --
  -- On eth/71 a soft limit says when a node stops appending entries.
  --
  -- EthLib's reading: that is a cut at the tail too, at any entry, as the rule leaves sizes out.
  --
  -- So the wanted entries pass, and so does each answer that cuts them at the tail.
  --
  -- snap/2 allows any cut at the tail, so an answer without an entry passes.
  --
  -- EthLib's reading: on eth/71 too, though its soft limit only stops additional items.
  --
  -- Both EIPs ask a server to respect a limit on the size.
  --
  -- That limit is soft, so the rule leaves it out.
  lists.isPrefixOf (accessListsWanted stored hashes)

end EthLib.Execution.Network
