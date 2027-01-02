module

public import EthLib.Base.Address
public import EthLib.Base.Fork
public import EthLib.Base.Hash32
public import EthLib.Base.U256
public import EthLib.Cryptography.Kzg.Types
public import EthLib.Execution.Fees.BlobBaseFee

/-!
# `Evm.Environment`

What the EVM reads about the block and the transaction that run the code.

These values stay fixed for the whole transaction.

A value that a fork adds is a field from that fork on.

The subsection Execution Environment of the Yellow Paper, Shanghai version, lists them.

Its Appendix H.2 defines the window of BLOCKHASH, where `{I_H}_x` is the field `x` of the header.

Source: [`Paper.tex` at `efc5f9a`][yp] of the Yellow Paper.

The EIPs that add a field:

- [EIP-1559][eip1559], the base fee
- [EIP-4399][eip4399], the randomness of the beacon chain
- [EIP-4788][eip4788], the root of the parent beacon block
- [EIP-4844][eip4844], the excess blob gas and the blob hashes
- [EIP-7843][eip7843], the slot number
- [EIP-7892][eip7892], the blob schedule of the chain

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
[eip4399]: https://eips.ethereum.org/EIPS/eip-4399#specification
[eip4788]: https://eips.ethereum.org/EIPS/eip-4788#specification
[eip4844]: https://eips.ethereum.org/EIPS/eip-4844#parameters
[eip7843]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7843.md#specification
[eip7892]: https://eips.ethereum.org/EIPS/eip-7892#execution-layer-configuration
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address BlobSchedule Bytes32 Fork Hash32 Since U256)

/-- The block that runs the code, at fork `fork`. -/
structure BlockEnvironment (fork : Fork) where
  /-- The identifier of the chain, held in 64 bits.

  The width is EthLib's bound: no EIP fixes one, and a chain ID of 2^64 or more is invalid.

  [EIP-1344, §Specification][eip1344] makes the chain ID a 256-bit value.

  [eip1344]: https://eips.ethereum.org/EIPS/eip-1344#specification -/
  chainId : UInt64
  /-- The address that receives the fees of the block. -/
  coinbase : Address
  /-- The number of the block. -/
  number : Nat
  /-- The gas limit of the block. -/
  gasLimit : Nat
  /-- The time of the block, in seconds since the Unix epoch. -/
  timestamp : U256
  /-- The difficulty of the block, which EIP-3675 fixes to 0 from Paris. -/
  difficulty : Nat
  /-- The hashes of the blocks before this one, oldest first, at most 256 of them.

  The last hash is the hash of the parent.

  BLOCKHASH needs the last 256 of them, or all from genesis when there are fewer.

  BLOCKHASH reads 0 for a block of its window that the list misses, where `P` has no such case. -/
  blockHashes : List Hash32
  /-- The base fee per gas of the block, from London. -/
  baseFeePerGas : Since .london fork Nat
  /-- The randomness of the beacon chain, from Paris. -/
  prevRandao : Since .paris fork Bytes32
  /-- The blob gas above the target that the chain has accumulated, from Dencun. -/
  excessBlobGas : Since .dencun fork UInt64
  /-- The root of the parent beacon block, from Dencun. -/
  parentBeaconBlockRoot : Since .dencun fork Hash32
  /-- The slot of the block on the beacon chain, from Glamsterdam. -/
  slotNumber : Since .glamsterdam fork UInt64
  /-- The blob schedule of the block, from Dencun.

  A chain can set its own, and by default it is the blob schedule of the fork. -/
  blobSchedule : Since .dencun fork BlobSchedule := Fees.BlobBaseFee.blobSchedule fork
  /-- The base fee per blob gas that a simulation sets, if any.

  By default the excess blob gas gives it. -/
  blobGasPrice : Option Nat := none

/-- The base fee per blob gas of the block, from Dencun.

It is the one that a simulation sets, else the one that the excess blob gas gives. -/
def BlockEnvironment.blobBaseFee {fork : Fork} (env : BlockEnvironment fork)
    (h : .dencun ≤ fork) : Nat :=
  -- A simulation's own base fee first; the source has no such override.
  --
  -- Else the base fee per blob gas of EIP-4844, with the update fraction of the blob schedule.
  --
  -- EIP-7892 makes that blob schedule part of the chain configuration.
  env.blobGasPrice.getD
    (Fees.BlobBaseFee.getBaseFeePerBlobGas (env.blobSchedule h) (env.excessBlobGas h).toNat)

/-- Whether block `n` is one of the 256 blocks before block `current`: the window of BLOCKHASH.

The function `P` of BLOCKHASH in Appendix H.2 of the Yellow Paper reads at most 256 ancestors. -/
abbrev InAncestorWindow (current n : Nat) : Prop := n < current ∧ current ≤ n + 256

/-- The hash of block `n`, for `n` below `current`, in the hashes before block `current`.

It is none when the list does not reach block `n`.

The list ends with the parent, so block `current - k` has the `k`-th hash from the end. -/
def recentHash? (hashes : List Hash32) (current n : Nat) : Option Hash32 :=
  hashes.reverse[current - n - 1]?

/-- BLOCKHASH of block `n`, in the block numbered `current` with the hashes before it.

It is 0 unless block `n` is one of the 256 blocks before the current one. -/
def ancestorHash (hashes : List Hash32) (current n : Nat) : U256 :=
  -- Appendix H.2: `mu'_s[0] = P({I_H}_p, mu_s[0], 0)`, with `current = {I_H}_i`.
  if InAncestorWindow current n then
    match recentHash? hashes current n with
    -- The hash, read big-endian.
    | some hash => U256.fromBeBytes hash
    -- A list that misses the block gives 0 too: `P` walks headers and has no such case.
    | none => 0
  -- `P` gives 0 for a block at or after the current one, or more than 256 blocks before.
  else 0

/-- Whether the hashes before block `current` hold the hash that BLOCKHASH reads for block `n`.

A block outside the window of BLOCKHASH needs no hash. -/
def ancestorHashKnown (hashes : List Hash32) (current n : Nat) : Bool :=
  !(decide (InAncestorWindow current n)) || (recentHash? hashes current n).isSome

/-- The transaction that runs the code, at fork `fork`. -/
structure TransactionEnvironment (fork : Fork) where
  /-- The sender of the transaction. -/
  origin : Address
  /-- The price per gas that the sender pays. -/
  gasPrice : Nat
  /-- The versioned hashes of the blobs of the transaction, from Dencun. -/
  blobVersionedHashes : Since .dencun fork (List Cryptography.Kzg.VersionedHash)
  /-- The address of the precompile that a call to each address runs, if any.

  By default a call runs the precompile at its own address.

  A simulation can move a precompile to another address. -/
  precompiles : Address → Option Address := some
  /-- Whether a call to an address that keeps its own precompile runs it over a delegation there.

  A block always follows the delegation.

  A simulation runs the precompile after an earlier block set code at a precompile address. -/
  precompilesOverDelegations : Bool := false

end EthLib.Execution.Evm
