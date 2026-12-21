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
- [EIP-7843][eip-7843], the slot at Glamsterdam

[EIP-3675][eip-3675] fixes the ommers hash, the difficulty and the nonce from Paris.

[EIP-4399][eip-4399] puts the RANDAO mix in the mix digest from Paris.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip-3675]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-3675.md#block-structure
[eip-4399]: https://eips.ethereum.org/EIPS/eip-4399#block-structure
[eip-4788]: https://eips.ethereum.org/EIPS/eip-4788#block-structure-and-validity
[eip-4895]: https://eips.ethereum.org/EIPS/eip-4895#new-field-in-the-execution-payload-header-withdrawals-root
[eip-7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#block-structure-modification
[eip-7843]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7843.md#header-extension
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
  -- A London header holds 16 items, a Pectra header 21 and a Glamsterdam header 23.
  --
  -- `H_p` to `H_n` of Frontier, with the mix hash `H_m` for `H_a` before Paris.
  15
    -- `H_f`, from London.
    + Item.sinceCount .london fork
    -- `H_w`, from Shapella.
    + Item.sinceCount .shapella fork
    -- From Dencun: the two blob gas fields of EIP-4844, the parent beacon block root of EIP-4788.
    + 3 * Item.sinceCount .dencun fork
    -- The requests hash of EIP-7685, from Pectra.
    + Item.sinceCount .pectra fork
    -- The block access list hash of EIP-7928 and the slot of EIP-7843, from Glamsterdam.
    + 2 * Item.sinceCount .glamsterdam fork

variable {fork : Fork}

/-- The item of a header: the list of the fields that it holds, in order. -/
def toItem (h : Header fork) : Item :=
  -- The fields of `L_H(H)` in the Yellow Paper, §4.4.3, then each added field, in order.
  .list ([
    -- `H_p`.
    Codec.toItem h.parentHash,
    -- `H_o`.
    Codec.toItem h.ommersHash,
    -- `H_c`.
    Codec.toItem h.coinbase,
    -- `H_r`.
    Codec.toItem h.stateRoot,
    -- `H_t`.
    Codec.toItem h.transactionsRoot,
    -- `H_e`.
    Codec.toItem h.receiptRoot,
    -- `H_b`.
    Codec.toItem h.bloom,
    -- `H_d`.
    Codec.toItem h.difficulty,
    -- `H_i`.
    Codec.toItem h.number,
    -- `H_l`.
    Codec.toItem h.gasLimit,
    -- `H_g`.
    Codec.toItem h.gasUsed,
    -- `H_s`.
    Codec.toItem h.timestamp,
    -- `H_x`.
    Codec.toItem h.extraData,
    -- `H_a`, the mix hash `H_m` before Paris.
    Codec.toItem h.prevRandao,
    -- `H_n`.
    Codec.toItem h.nonce]
    -- `H_f`, from London.
    ++ Item.ofSince h.baseFeePerGas
    -- `H_w`, from Shapella.
    ++ Item.ofSince h.withdrawalsRoot
    -- The blob gas used, from Dencun (EIP-4844).
    ++ Item.ofSince h.blobGasUsed
    -- The excess blob gas, from Dencun (EIP-4844).
    ++ Item.ofSince h.excessBlobGas
    -- The parent beacon block root, from Dencun (EIP-4788).
    ++ Item.ofSince h.parentBeaconBlockRoot
    -- The requests hash, from Pectra (EIP-7685), which gives no position: appended at Pectra.
    ++ Item.ofSince h.requestsHash
    -- The block access list hash, from Glamsterdam (EIP-7928), after the requests hash (EIP-8159).
    ++ Item.ofSince h.blockAccessListHash
    -- The slot, from Glamsterdam (EIP-7843), which gives no position: appended last.
    ++ Item.ofSince h.slotNumber)

/-- The header that an item holds: a list of the fields of the fork, in order. -/
def ofItem (item : Item) : Except RlpError (Header fork) := do
  let n := fieldCount fork
  -- A list with exactly the fields of the fork, read in the order of `L_H`.
  let items ← item.fields n
  -- `H_p`.
  let (parentHash, items) ← Item.readField (α := Hash32) n items
  -- `H_o`.
  let (ommersHash, items) ← Item.readField (α := Hash32) n items
  -- `H_c`.
  let (coinbase, items) ← Item.readField (α := Address) n items
  -- `H_r`.
  let (stateRoot, items) ← Item.readField (α := Hash32) n items
  -- `H_t`.
  let (transactionsRoot, items) ← Item.readField (α := Hash32) n items
  -- `H_e`.
  let (receiptRoot, items) ← Item.readField (α := Hash32) n items
  -- `H_b`.
  let (bloom, items) ← Item.readField (α := Bytes256) n items
  -- `H_d`.
  let (difficulty, items) ← Item.readField (α := Nat) n items
  -- `H_i`.
  let (number, items) ← Item.readField (α := Nat) n items
  -- `H_l`.
  let (gasLimit, items) ← Item.readField (α := Nat) n items
  -- `H_g`.
  let (gasUsed, items) ← Item.readField (α := Nat) n items
  -- `H_s`.
  let (timestamp, items) ← Item.readField (α := U256) n items
  -- `H_x`.
  let (extraData, items) ← Item.readField (α := ByteArray) n items
  -- `H_a`, the mix hash `H_m` before Paris.
  let (prevRandao, items) ← Item.readField (α := Bytes32) n items
  -- `H_n`.
  let (nonce, items) ← Item.readField (α := Bytes8) n items
  -- Each field from here on is read only from the fork that adds it.
  --
  -- `H_f`, from London.
  let (baseFeePerGas, items) ← Item.readSince (f := .london) (α := Nat) n items
  -- `H_w`, from Shapella.
  let (withdrawalsRoot, items) ← Item.readSince (f := .shapella) (α := Hash32) n items
  -- The blob gas used, from Dencun (EIP-4844).
  let (blobGasUsed, items) ← Item.readSince (f := .dencun) (α := UInt64) n items
  -- The excess blob gas, from Dencun (EIP-4844).
  let (excessBlobGas, items) ← Item.readSince (f := .dencun) (α := UInt64) n items
  -- The parent beacon block root, from Dencun (EIP-4788).
  let (parentBeaconBlockRoot, items) ← Item.readSince (f := .dencun) (α := Hash32) n items
  -- The requests hash, from Pectra (EIP-7685).
  let (requestsHash, items) ← Item.readSince (f := .pectra) (α := Hash32) n items
  -- The block access list hash, from Glamsterdam (EIP-7928).
  let (blockAccessListHash, items) ← Item.readSince (f := .glamsterdam) (α := Hash32) n items
  -- The slot, from Glamsterdam (EIP-7843).
  let (slotNumber, _) ← Item.readSince (f := .glamsterdam) (α := UInt64) n items
  return {
    parentHash, ommersHash, coinbase, stateRoot, transactionsRoot, receiptRoot, bloom,
    difficulty, number, gasLimit, gasUsed, timestamp, extraData, prevRandao, nonce,
    baseFeePerGas, withdrawalsRoot, blobGasUsed, excessBlobGas, parentBeaconBlockRoot,
    requestsHash, blockAccessListHash, slotNumber }

end Header

instance {fork : Fork} : Codec (Header fork) := ⟨Header.toItem, Header.ofItem⟩

namespace Header

open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- The hash of a header: the Keccak-256 hash of its RLP form. -/
def hash {fork : Fork} (h : Header fork) : Except RlpError Hash32 := do
  -- Yellow Paper §4.4.4: the parent `P(H)` is the block whose header hashes to `H_p`.
  --
  -- That hash is `KEC(RLP(L_H(H)))`, of the header in its entirety.
  --
  -- RLP fails when the payload of a field, or of the whole header, has `2^64` bytes or more.
  return keccak256 (← Codec.encode h)

/-- The index of `H_i` in `L_H(H)` of §4.4.3 of the [Yellow Paper][yp], from 0, at every fork.

The eight fields `H_p` to `H_d` come before it, and each fork after Frontier appends fields.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex -/
def NUMBER_FIELD : Nat := 8

/-- The number `H_i` that the item of a header holds, read before its fork is known. -/
def numberOfItem (item : Item) : Except RlpError Nat := do
  -- `L_H(H)` is a list, so any other item holds no header.
  let items ← item.toItems
  -- `H_i` is the ninth field at every fork, since each fork only appends fields.
  match items[NUMBER_FIELD]? with
  -- The ninth item, read as a scalar.
  | some field => Item.field NUMBER_FIELD field
  -- A list too short for `H_i` is shorter than any header, which has at least 15 fields.
  | none => .error (.wrongFieldCount (fieldCount .frontier) items.length)

/-- The header that an item holds, at the fork that the chain gives to its own number. -/
def ofItemAtNumber (forkOf : Nat → Fork) (item : Item) :
    Except RlpError ((f : Fork) × Header f) := do
  -- The fork decides the field count, so the number is read first.
  let f := forkOf (← numberOfItem item)
  -- An ommer decodes this way, so it can hold the header form of an earlier fork.
  return ⟨f, ← Codec.ofItem item⟩

end Header

end EthLib.Execution.Blocks
