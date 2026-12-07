module

public import EthLib.Base.Address
public import EthLib.Base.Fork
public import EthLib.Base.Hash32
public import EthLib.Base.U256
public import EthLib.Cryptography.Kzg.Types
public import EthLib.Execution.Evm.FrameContext
public import EthLib.Execution.Fees.BlobBaseFee
public import Std.Data.ExtTreeSet

/-!
# `Evm.Environment`

What the EVM reads about the block and the transaction that run the code.

These values stay fixed for the whole transaction.

A value that a fork adds is a field from that fork on.

The subsection Execution Environment of the Yellow Paper, Shanghai version, lists them.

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
[eip7843]: https://eips.ethereum.org/EIPS/eip-7843#specification
[eip7892]: https://eips.ethereum.org/EIPS/eip-7892#execution-layer-configuration
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address BlobSchedule Bytes32 Fork Hash32 Since U256)

/-- The checks of the protocol verifiers that the specification takes from outside.

leanSPHINCS is leanVM's scheme, which the specification cannot import.

The proofs tie a check to leanVM's verification.

The bindings run the default checks, which reject every leanSPHINCS proof. -/
structure ProofVerifiers where
  /-- Whether a leanSPHINCS signature of a message verifies under a public key.

  The key and the message are 32 bytes each, and the signature 7740 bytes. -/
  leanSphincs : Base.Bytes32 → Base.Bytes32 → ByteArray → Bool

/-- The checks that reject every proof, for a chain whose bindings supply none. -/
def ProofVerifiers.rejectAll : ProofVerifiers where
  leanSphincs _ _ _ := false

/-- The block that runs the code, at fork `fork`. -/
structure BlockEnvironment (fork : Fork) where
  /-- The identifier of the chain, a 64-bit number. -/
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

  The last hash is the hash of the parent. -/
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

  A chain can set its own, and by default it is the schedule of the fork. -/
  blobSchedule : Since .dencun fork BlobSchedule := Fees.BlobBaseFee.blobSchedule fork
  /-- The base fee per blob gas that a simulation sets, if any.

  By default the excess blob gas gives it. -/
  blobGasPrice : Option Nat := none
  /-- The accounts whose nonce the block sets to 1 before its system calls.

  At the first block of the provisional fork, EIP-8253 takes the accounts that the chain lists.

  At any other block there are none. -/
  zeroNonceAccounts : List Address := []
  /-- The checks of the protocol verifiers that proof frames run, from Hegotá. -/
  verifiers : ProofVerifiers := .rejectAll

/-- The base fee per blob gas of the block, from Dencun.

It is the one that a simulation sets, else the one that the excess blob gas gives. -/
def BlockEnvironment.blobBaseFee {fork : Fork} (env : BlockEnvironment fork)
    (h : .dencun ≤ fork) : Nat :=
  -- A simulation's own base fee first; the source has no such override.
  --
  -- Else the base fee per blob gas of EIP-4844, with the update fraction of the blob schedule.
  --
  -- EIP-7892 makes that schedule part of the chain configuration.
  env.blobGasPrice.getD
    (Fees.BlobBaseFee.getBaseFeePerBlobGas (env.blobSchedule h) (env.excessBlobGas h).toNat)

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
  /-- The frame that runs, for a frame transaction of EIP-8141, or none for any other. -/
  frame : Option FrameView := none
  /-- The accounts that count as created in the transaction before its message runs.

  From Hegotá, a system call carries those that the earlier calls at its position created.

  Only the check of a source of SETCODEFROM reads them. -/
  createdEarlier : Std.ExtTreeSet Address := ∅

/-- Whether the code runs in the pure context of a proof frame, at every call depth.

Proof frames exist from Hegotá. -/
def TransactionEnvironment.pure {fork : Fork} (txEnv : TransactionEnvironment fork) : Bool :=
  fork ≥ .hegota && txEnv.frame.any fun view => view.frame?.any (·.mode = .proof)

end EthLib.Execution.Evm
