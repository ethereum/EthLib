module

public import EthLib.Base.Address
public import EthLib.Base.Fork
public import EthLib.Base.Hash32
public import EthLib.Base.U256
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Serialization.Rlp.Codec

/-!
# `Blocks.Header`

The header of a block, at each fork.

Sections 4.4 and 4.4.3 of the Yellow Paper, Shanghai version, define the header: [`Paper.tex`][yp].

Each later field names the EIP that adds it:

- [EIP-1559](https://eips.ethereum.org/EIPS/eip-1559#specification), the base fee at London
- [EIP-4895][eip-4895], the withdrawals root at Shapella
- [EIP-4844](https://eips.ethereum.org/EIPS/eip-4844#header-extension), the blob gas at Dencun
- [EIP-4788][eip-4788], the parent beacon block root at Dencun
- [EIP-7685](https://eips.ethereum.org/EIPS/eip-7685#block-header), the requests hash at Pectra
- [EIP-7928][eip-7928], the block access list hash at Glamsterdam
- [EIP-7843](https://eips.ethereum.org/EIPS/eip-7843#header-extension), the slot at Glamsterdam

[EIP-3675][eip-3675] fixes the ommers hash, the difficulty and the nonce from Paris.

[EIP-4399][eip-4399] puts the RANDAO mix in the mix digest from Paris.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip-3675]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-3675.md#block-structure
[eip-4399]: https://eips.ethereum.org/EIPS/eip-4399#block-structure
[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#block-structure-and-validity
[eip-4895]: https://eips.ethereum.org/EIPS/eip-4895#new-field-in-the-execution-payload-header-withdrawals-root
[eip-7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#block-structure-modification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Serialization.Rlp

/-- The header of a block at fork `fork`.

Frontier has 15 fields, and later forks append fields after them.

A field that appears at a fork holds a value only from that fork on. -/
structure Header (fork : Fork) : Type where
  /-- The hash of the parent's header. -/
  parentHash : Hash32
  /-- The hash of the list of ommer headers.

  From Paris, EIP-3675 fixes it to the hash of the RLP form of the empty list. -/
  ommersHash : Hash32
  /-- The account that the block pays its fees to, called the beneficiary.

  Before London, it receives the gas price times the gas used of each transaction.

  From London, it receives only the priority fee, since EIP-1559 burns the base fee.

  Before Paris, it also receives the block reward and a reward for each ommer it includes.

  EIP-3675 ends both rewards at Paris. -/
  coinbase : Address
  /-- The root of the state trie after the block. -/
  stateRoot : Hash32
  /-- The root of the trie of the transactions. -/
  transactionsRoot : Hash32
  /-- The root of the trie of the receipts. -/
  receiptRoot : Hash32
  /-- The Bloom filter of the logs of the block. -/
  bloom : Bytes256
  /-- The difficulty of proof of work, which EIP-3675 fixes to 0 from Paris. -/
  difficulty : Nat
  /-- The count of ancestors of the block. -/
  number : Nat
  /-- The most gas that the transactions of the block may use. -/
  gasLimit : Nat
  /-- The gas that the transactions of the block use.

  Before Glamsterdam, it is the sum of the gas that each transaction uses after its refund.

  From Glamsterdam, it is the larger of the execution gas and the state gas (EIP-8037).

  Refunds do not lower it (EIP-7778).

  So it need not equal the cumulative gas used of the last receipt. -/
  gasUsed : Nat
  /-- The time of the block, in seconds since the Unix epoch. -/
  timestamp : U256
  /-- Free bytes that the producer of the block chooses. -/
  extraData : ByteArray
  /-- The mix digest of proof of work before Paris, and the RANDAO mix from Paris. -/
  prevRandao : Bytes32
  /-- The nonce of proof of work, which EIP-3675 fixes to 8 zero bytes from Paris. -/
  nonce : Bytes8
  /-- The base fee per gas, from London. -/
  baseFeePerGas : Since .london fork Nat
  /-- The root of the trie of the withdrawals, from Shapella. -/
  withdrawalsRoot : Since .shapella fork Hash32
  /-- The blob gas that the transactions use, from Dencun. -/
  blobGasUsed : Since .dencun fork UInt64
  /-- The blob gas above the target before the block, from Dencun. -/
  excessBlobGas : Since .dencun fork UInt64
  /-- The root of the parent beacon block, from Dencun. -/
  parentBeaconBlockRoot : Since .dencun fork Hash32
  /-- The hash of the requests of the block to the consensus layer, from Pectra. -/
  requestsHash : Since .pectra fork Hash32
  /-- The hash of the block access list, from Glamsterdam. -/
  blockAccessListHash : Since .glamsterdam fork Hash32
  /-- The slot of the beacon chain for the block, from Glamsterdam.

  It follows the block access list hash. -/
  slotNumber : Since .glamsterdam fork UInt64

namespace Header

/-- The count of fields of a header at `fork`: the 15 of Frontier, and those added since. -/
def fieldCount (fork : Fork) : Nat :=
  -- The 15 fields `H_p` to `H_n` of Frontier, with the mix hash `H_m` for `H_a` before Paris.
  --
  -- Then `H_f` from London and `H_w` from Shapella.
  --
  -- Then three fields from Dencun, one from Pectra and two from Glamsterdam.
  --
  -- So a London header is a list of 16 items, and a Pectra header a list of 21.
  15 + Item.sinceCount .london fork + Item.sinceCount .shapella fork
    + 3 * Item.sinceCount .dencun fork + Item.sinceCount .pectra fork
    + 2 * Item.sinceCount .glamsterdam fork

variable {fork : Fork}

/-- The item of a header: the list of the fields that it holds, in order. -/
def toItem (h : Header fork) : Item :=
  -- Yellow Paper §4.4.3: `L_H(H)` lists `H_p, H_o, H_c, H_r, H_t, H_e, H_b, H_d`.
  --
  -- Then `H_i, H_l, H_g, H_s, H_x, H_a, H_n`, and `H_f` from London and `H_w` from Shapella.
  --
  -- Then the blob gas used and the excess blob gas of EIP-4844, from Dencun.
  --
  -- Then the parent beacon block root of EIP-4788, from Dencun.
  --
  -- Then the requests hash of EIP-7685, from Pectra.
  --
  -- Then the block access list hash of EIP-7928 and the slot of EIP-7843, from Glamsterdam.
  --
  -- EIP-8159 places the block access list hash right after the requests hash.
  --
  -- EIP-7685 and EIP-7843 do not place their fields: each is appended last, in order.
  .list ([Codec.toItem h.parentHash, Codec.toItem h.ommersHash,
    Codec.toItem h.coinbase, Codec.toItem h.stateRoot, Codec.toItem h.transactionsRoot,
    Codec.toItem h.receiptRoot, Codec.toItem h.bloom, Codec.toItem h.difficulty,
    Codec.toItem h.number, Codec.toItem h.gasLimit, Codec.toItem h.gasUsed,
    Codec.toItem h.timestamp, Codec.toItem h.extraData, Codec.toItem h.prevRandao,
    Codec.toItem h.nonce] ++ Item.ofSince h.baseFeePerGas ++ Item.ofSince h.withdrawalsRoot
    ++ Item.ofSince h.blobGasUsed ++ Item.ofSince h.excessBlobGas
    ++ Item.ofSince h.parentBeaconBlockRoot ++ Item.ofSince h.requestsHash
    ++ Item.ofSince h.blockAccessListHash ++ Item.ofSince h.slotNumber)

/-- The header that an item holds: a list of the fields of the fork, in order. -/
def ofItem (item : Item) : Except RlpError (Header fork) := do
  let n := fieldCount fork
  -- A list with exactly the fields of the fork, read in the order of `L_H`.
  let items ← item.fields n
  let (parentHash, items) ← Item.readField (α := Hash32) n items
  let (ommersHash, items) ← Item.readField (α := Hash32) n items
  let (coinbase, items) ← Item.readField (α := Address) n items
  let (stateRoot, items) ← Item.readField (α := Hash32) n items
  let (transactionsRoot, items) ← Item.readField (α := Hash32) n items
  let (receiptRoot, items) ← Item.readField (α := Hash32) n items
  let (bloom, items) ← Item.readField (α := Bytes256) n items
  let (difficulty, items) ← Item.readField (α := Nat) n items
  let (number, items) ← Item.readField (α := Nat) n items
  let (gasLimit, items) ← Item.readField (α := Nat) n items
  let (gasUsed, items) ← Item.readField (α := Nat) n items
  let (timestamp, items) ← Item.readField (α := U256) n items
  let (extraData, items) ← Item.readField (α := ByteArray) n items
  let (prevRandao, items) ← Item.readField (α := Bytes32) n items
  let (nonce, items) ← Item.readField (α := Bytes8) n items
  -- Each later field is read only from the fork that adds it.
  let (baseFeePerGas, items) ← Item.readSince (f := .london) (α := Nat) n items
  let (withdrawalsRoot, items) ← Item.readSince (f := .shapella) (α := Hash32) n items
  let (blobGasUsed, items) ← Item.readSince (f := .dencun) (α := UInt64) n items
  let (excessBlobGas, items) ← Item.readSince (f := .dencun) (α := UInt64) n items
  let (parentBeaconBlockRoot, items) ← Item.readSince (f := .dencun) (α := Hash32) n items
  let (requestsHash, items) ← Item.readSince (f := .pectra) (α := Hash32) n items
  let (blockAccessListHash, items) ← Item.readSince (f := .glamsterdam) (α := Hash32) n items
  let (slotNumber, _) ← Item.readSince (f := .glamsterdam) (α := UInt64) n items
  return ⟨parentHash, ommersHash, coinbase, stateRoot, transactionsRoot, receiptRoot, bloom,
    difficulty, number, gasLimit, gasUsed, timestamp, extraData, prevRandao, nonce,
    baseFeePerGas, withdrawalsRoot, blobGasUsed, excessBlobGas, parentBeaconBlockRoot,
    requestsHash, blockAccessListHash, slotNumber⟩

end Header

instance {fork : Fork} : Codec (Header fork) := ⟨Header.toItem, Header.ofItem⟩

namespace Header

open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- The hash of a header: the Keccak-256 hash of its RLP form.

Section 4.4.4 of the Yellow Paper finds the parent of a block by this hash.

It fails only when a field has `2^64` bytes or more, since RLP cannot encode it. -/
def hash {fork : Fork} (h : Header fork) : Except RlpError Hash32 := do
  -- Yellow Paper §4.4.4: the parent `P(H)` is the block whose header hashes to `H_p`.
  --
  -- That hash is `KEC(RLP(L_H(H)))`, of the header in its entirety.
  let bytes ← Codec.encode h
  return keccak256 bytes

/-- The index of the number among the fields of a header, at every fork. -/
def NUMBER_FIELD : Nat := 8

/-- The number that the item of a header holds, read before the header is decoded at a fork.

The number is the ninth field at every fork, and every fork has at least 15 fields. -/
def numberOfItem (item : Item) : Except RlpError Nat := do
  -- The header is a list, and its number `H_i` is at the same index of `L_H` at every fork.
  let items ← item.toItems
  match items[NUMBER_FIELD]? with
  | some field => Item.field NUMBER_FIELD field
  -- A list too short for the number is shorter than any header.
  | none => .error (.wrongFieldCount (fieldCount .frontier) items.length)

/-- The header that an item holds, with its fork: the fork of its own number on the chain.

The chain gives the fork of each block number.

An ommer decodes this way, so it can hold the header form of an earlier fork. -/
def ofItemAtNumber (forkOf : Nat → Fork) (item : Item) :
    Except RlpError ((f : Fork) × Header f) := do
  -- Read the number first, since the fork of the header decides its field count.
  let f := forkOf (← numberOfItem item)
  return ⟨f, ← Codec.ofItem item⟩

end Header

end EthLib.Execution.Blocks
