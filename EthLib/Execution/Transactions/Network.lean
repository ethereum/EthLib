module

public import EthLib.Cryptography.Kzg.Cells
public import EthLib.Cryptography.Kzg.VersionedHash
public import EthLib.Execution.Transactions.Validity

/-!
# `Transactions.Network`

The network form of a transaction that carries blobs, which peers send in answer to a request.

It carries the payload body of the transaction with its blobs, commitments and proofs.

A block holds only the payload body, so the hash of the transaction ignores the rest.

A frame transaction hashes from its signature hash and its proofs, as EIP-8141 says.

- [EIP-4844][eip4844] gives the form from Dencun, with one proof per blob.
- [EIP-7594][eip7594] gives the form from Fusaka, with one proof per cell of each extended blob.
- [EIP-8070][eip8070] elides the blobs of that form in PooledTransactions of eth/72.
- [EIP-8141][eip8141] gives a frame transaction with blobs the same form, from Hegotá.

[eip4844]: https://eips.ethereum.org/EIPS/eip-4844#networking
[eip7594]: https://eips.ethereum.org/EIPS/eip-7594#networking
[eip8070]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8070.md#specification
[eip8141]: https://github.com/ethereum/EIPs/blob/8f98797088b5383c6ed99727c44322bf453a813d/EIPS/eip-8141.md#networking
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Cryptography.Kzg
open EthLib.Cryptography.Kzg.Constants
open EthLib.Serialization.Rlp

/-- A KZG commitment is the RLP string of its 48 bytes.

Source: "Networking" of [EIP-4844](https://eips.ethereum.org/EIPS/eip-4844#networking). -/
instance : Codec KZGCommitment := .wrapper KZGCommitment.mk KZGCommitment.bytes

/-- A KZG proof is the RLP string of its 48 bytes.

Source: "Networking" of [EIP-4844](https://eips.ethereum.org/EIPS/eip-4844#networking). -/
instance : Codec KZGProof := .wrapper KZGProof.mk KZGProof.bytes

/-- The version of the network form from Fusaka on. -/
def WRAPPER_VERSION : Nat := 1

/-- A transaction that can carry blobs: a blob transaction, or a frame transaction. -/
inductive BlobCarrier where
  /-- A blob transaction, of type 3. -/
  | blob (tx : BlobTransaction)
  /-- A frame transaction, of type 6, which carries blobs when it has versioned hashes. -/
  | frame (tx : FrameTransactions.FrameTransaction)
deriving DecidableEq

namespace BlobCarrier

/-- The transaction as a block holds it. -/
def toTransaction : BlobCarrier → Transaction
  | .blob tx => .blob tx
  | .frame tx => .frame tx

/-- The type byte of the transaction: 3, or 6 for a frame transaction. -/
def type : BlobCarrier → UInt8
  | .blob _ => 3
  | .frame _ => FrameTransactions.FRAME_TX_TYPE

/-- The versioned hashes of the blobs that the transaction carries. -/
def blobVersionedHashes : BlobCarrier → List VersionedHash
  | .blob tx => tx.blobVersionedHashes
  | .frame tx => tx.blobVersionedHashes

/-- The payload body of the transaction, as an RLP list. -/
def toItem : BlobCarrier → Item
  | .blob tx => Codec.toItem tx
  | .frame tx => tx.toItem

/-- The payload body of a transaction of type `type` in the RLP list `item`, at `fork`.

A frame transaction must have a form that `fork` has, as in a block. -/
def ofItem (fork : Fork) (type : UInt8) (item : Item) : Except TransactionError BlobCarrier :=
  -- EIP-4844: the payload body of type 3 is the blob transaction.
  if type = 3 then (.blob <$> Codec.ofItem item).mapError .decoding
  -- EIP-8141: the payload body of type 6 is the frame transaction.
  else if type = FrameTransactions.FRAME_TX_TYPE then
    (BlobCarrier.frame <$> do
      let tx ← FrameTransactions.FrameTransaction.ofItem item
      -- The same form check as a block: no `ASSERT` frame before the provisional fork.
      checkFrameForm fork tx
      return tx).mapError .frameDecoding
  else .error (.unsupportedType type)

end BlobCarrier

/-- A transaction that carries blobs, with its blobs, their commitments and their proofs. -/
structure NetworkBlobTransaction where
  /-- The transaction that a block holds. -/
  tx : BlobCarrier
  /-- The blobs, one for each versioned hash. -/
  blobs : List Blob
  /-- The KZG commitment of each blob. -/
  commitments : List KZGCommitment
  /-- The KZG proofs: one per blob before Fusaka, one per cell of each extended blob from it. -/
  proofs : List KZGProof
deriving DecidableEq

/-- Every way the network form of a blob transaction can be rejected. -/
inductive NetworkError where
  /-- The bytes hold no blob transaction at the fork, or its RLP has the wrong shape. -/
  | transaction (error : TransactionError)
  /-- The wrapper version is not 1. -/
  | wrongVersion (version : Nat)
  /-- The counts of versioned hashes, blobs, commitments and proofs break the rule of the form. -/
  | countMismatch (hashes blobs commitments proofs : Nat)
  /-- The commitment at `index`, counted from 0, hashes to `expected`, not to its versioned hash.

  That versioned hash, at the same position, is `actual`. -/
  | versionedHashMismatch (index : Nat) (expected actual : VersionedHash)
  /-- A blob, a commitment or a proof is not a valid KZG input. -/
  | kzg (error : KzgError)
  /-- The proofs do not show that the commitments match the blobs. -/
  | proofRejected
  /-- The form of eth/72 holds `count` blobs, where it must elide them. -/
  | blobsNotElided (count : Nat)
  /-- A frame transaction without versioned hashes comes in a network form.

  It must come in the form of a block. -/
  | frameWithoutBlobs
  /-- A frame transaction with `count` versioned hashes comes without its network form. -/
  | frameWithoutSidecar (count : Nat)

/--
The stable code of an error, for the C exports.

A transaction error keeps its own code, and the other codes start at 101.
-/
def NetworkError.code : NetworkError → UInt32
  | .transaction e => e.code
  | .wrongVersion _ => 101
  | .countMismatch .. => 102
  | .versionedHashMismatch .. => 103
  | .kzg _ => 104
  | .proofRejected => 105
  | .blobsNotElided _ => 106
  | .frameWithoutBlobs => 107
  | .frameWithoutSidecar _ => 108

namespace NetworkBlobTransaction

/-- The RLP list of the network form at `fork`, from Fusaka with the wrapper version. -/
def toItem (fork : Fork) (w : NetworkBlobTransaction) : Item :=
  -- EIP-7594, from Fusaka: five items, with the wrapper version after the payload body.
  --
  -- The cell proofs replace the proofs of EIP-4844: one per cell of each extended blob.
  if fork ≥ .fusaka then
    .list [w.tx.toItem, Codec.toItem WRAPPER_VERSION, Codec.toItem w.blobs,
      Codec.toItem w.commitments, Codec.toItem w.proofs]
  -- EIP-4844, from Dencun: four items.
  --
  -- They are the payload body, the blobs, the commitments and the proofs.
  else
    .list [w.tx.toItem, Codec.toItem w.blobs, Codec.toItem w.commitments,
      Codec.toItem w.proofs]

/-- The blobs, the commitments and the proofs of a network form, in three RLP items. -/
def sidecarOfItems (b c p : Item) :
    Except NetworkError (List Blob × List KZGCommitment × List KZGProof) :=
  (do return (← Codec.ofItem b, ← Codec.ofItem c, ← Codec.ofItem p)
    : Except RlpError _).mapError (.transaction ∘ .decoding)

/-- The network form at `fork` of a transaction of type `type`, in the RLP list `item`.

A frame transaction must have a form that `fork` has, as in a block. -/
def ofItem (fork : Fork) (type : UInt8) (item : Item) :
    Except NetworkError NetworkBlobTransaction :=
  if fork ≥ .fusaka then
    match item with
    | .list [tx, v, b, c, p] => do
      let version ← (Codec.ofItem v : Except RlpError Nat).mapError (.transaction ∘ .decoding)
      -- EIP-7594 sets the wrapper version to 1, its only version, so any other version is rejected.
      if version ≠ WRAPPER_VERSION then throw (.wrongVersion version)
      let tx ← (BlobCarrier.ofItem fork type tx).mapError .transaction
      let (blobs, commitments, proofs) ← sidecarOfItems b c p
      return ⟨tx, blobs, commitments, proofs⟩
    | .list items => .error (.transaction (.decoding (.wrongFieldCount 5 items.length)))
    | .bytes _ => .error (.transaction (.decoding .bytesAsList))
  else
    match item with
    | .list [tx, b, c, p] => do
      let tx ← (BlobCarrier.ofItem fork type tx).mapError .transaction
      let (blobs, commitments, proofs) ← sidecarOfItems b c p
      return ⟨tx, blobs, commitments, proofs⟩
    | .list items => .error (.transaction (.decoding (.wrongFieldCount 4 items.length)))
    | .bytes _ => .error (.transaction (.decoding .bytesAsList))

end NetworkBlobTransaction

/--
The bytes of the network form at `fork`: the type 3 or 6, then the RLP list.

It fails only when an RLP payload has 2^64 bytes or more.
-/
def encodeNetwork (fork : Fork) (w : NetworkBlobTransaction) : Except RlpError ByteArray :=
  -- EIP-2718: the type byte, then the payload that EIP-4844 wraps, the RLP of the list.
  typedBytes w.tx.type <$> Serialization.Rlp.encode (w.toItem fork)

/-- Whether the type `type` has a network form at `fork`.

The type 3 of EIP-4844 and the type 6 of EIP-8141 have one from the fork that adds them. -/
def hasNetworkForm (fork : Fork) (type : UInt8) : Bool :=
  (type = 3 || type = FrameTransactions.FRAME_TX_TYPE) && (typeFork type).any (· ≤ fork)

/--
The network form of a transaction with blobs that `bytes` encodes at `fork`.

It fails on a type without a network form at that fork.

It also fails on a frame transaction in a form that the fork lacks, as a block does.
-/
def decodeNetwork (fork : Fork) (bytes : ByteArray) :
    Except NetworkError NetworkBlobTransaction :=
  match bytes.data.toList with
  | [] => .error (.transaction .emptyTransaction)
  | type :: payload =>
    -- The type 3 of EIP-4844 from Dencun, and the type 6 of EIP-8141 from Hegotá.
    if hasNetworkForm fork type then do
      let item ← (Serialization.Rlp.decode ⟨payload.toArray⟩).mapError (.transaction ∘ .decoding)
      NetworkBlobTransaction.ofItem fork type item
    else .error (.transaction (.unsupportedType type))

/-- Check that a network form holds a transaction that carries blobs.

EIP-8141: a frame transaction without versioned hashes uses the form of a block, with no wrapper.

A blob transaction without versioned hashes fails the checks of the transaction itself. -/
def checkCarriesBlobs (w : NetworkBlobTransaction) : Except NetworkError Unit :=
  match w.tx with
  | .frame tx => if tx.blobVersionedHashes.isEmpty then throw .frameWithoutBlobs else pure ()
  | .blob _ => pure ()

/--
The position of the first commitment that does not hash to its versioned hash, if any.

It gives that index, counted from 0, the hash of the commitment and the versioned hash.
-/
def firstHashMismatch : List VersionedHash → List KZGCommitment →
    Option (Nat × VersionedHash × VersionedHash)
  -- EIP-4844: the versioned hash at index `i` is the versioned hash of commitment `i`.
  | hash :: hashes, commitment :: commitments =>
    if kzgCommitmentToVersionedHash commitment = hash then
      (firstHashMismatch hashes commitments).map fun (index, expected, actual) =>
        (index + 1, expected, actual)
    else some (0, kzgCommitmentToVersionedHash commitment, hash)
  -- The pairs stop at the shorter list, and the counts are checked apart.
  | _, _ => none

/-- Whether each commitment hashes to the versioned hash at its position. -/
def hashesMatch (hashes : List VersionedHash) (commitments : List KZGCommitment) : Bool :=
  (firstHashMismatch hashes commitments).isNone

/-- The number of proofs at `fork` for `count` blobs: one per blob, or one per cell from Fusaka. -/
def proofCount (fork : Fork) (count : Nat) : Nat :=
  -- EIP-7594, from Fusaka: one proof per cell of each extended blob, so 128 per blob.
  --
  -- EIP-4844, before Fusaka: one proof per blob.
  if fork ≥ .fusaka then CELLS_PER_EXT_BLOB * count else count

/-- Whether the counts of versioned hashes, commitments and proofs match the count of blobs. -/
def blobCountsMatch (fork : Fork) (hashes : List VersionedHash) (blobs : List Blob)
    (commitments : List KZGCommitment) (proofs : List KZGProof) : Bool :=
  -- One blob and one commitment per versioned hash, and the proofs that the fork asks per blob.
  hashes.length == blobs.length && commitments.length == blobs.length &&
    proofs.length == proofCount fork blobs.length

/-- Whether the counts of the network form match the count of its blobs. -/
def countsMatch (fork : Fork) (w : NetworkBlobTransaction) : Bool :=
  blobCountsMatch fork w.tx.blobVersionedHashes w.blobs w.commitments w.proofs

/--
Whether the proofs show that the commitments match the blobs.

Before Fusaka, each blob has one proof, checked by the batch check of blobs.

From Fusaka, proof `128 i + j` is for cell `j` of the extended blob `i`.

The batch check of cells then runs on every cell of every extended blob.
-/
def verifyBlobBundle (setup : TrustedSetup) (fork : Fork) (blobs : List Blob)
    (commitments : List KZGCommitment) (proofs : List KZGProof) :
    Except KzgError Bool :=
  if fork ≥ .fusaka then do
    -- EIP-7594: the cells of each extended blob.
    let cells ← blobs.mapM computeCells
    -- EIP-7594: cell `j` of blob `i` takes commitment `i`, index `j` and proof `128 i + j`.
    --
    -- The batch check of cells verifies all of them at once.
    let indices := (List.range CELLS_PER_EXT_BLOB).toArray
    verifyCellKzgProofBatch setup
      (commitments.toArray.flatMap fun c => Array.replicate CELLS_PER_EXT_BLOB c.bytes)
      (Array.flatten (Array.replicate blobs.length indices))
      cells.toArray.flatten (proofs.toArray.map (·.bytes))
  -- EIP-4844: the batch check of blobs, one proof per blob.
  else
    verifyBlobKzgProofBatch setup blobs.toArray (commitments.toArray.map (·.bytes))
      (proofs.toArray.map (·.bytes))

/-- Whether the network form's proofs show that its commitments match its blobs. -/
def proofsVerify (setup : TrustedSetup) (fork : Fork) (w : NetworkBlobTransaction) :
    Except KzgError Bool :=
  verifyBlobBundle setup fork w.blobs w.commitments w.proofs

/--
Check blobs, commitments and proofs at `fork` against the versioned hashes they answer.

The counts match, each commitment hashes to its versioned hash, and the proofs verify.
-/
def validateBlobs (setup : TrustedSetup) (fork : Fork) (hashes : List VersionedHash)
    (blobs : List Blob) (commitments : List KZGCommitment) (proofs : List KZGProof) :
    Except NetworkError Unit := do
  -- EIP-4844 and EIP-7594: the counts of versioned hashes, blobs, commitments and proofs match.
  unless blobCountsMatch fork hashes blobs commitments proofs do
    throw (.countMismatch hashes.length blobs.length commitments.length proofs.length)
  -- Commitment `i` hashes to versioned hash `i`.
  if let some (index, expected, actual) := firstHashMismatch hashes commitments then
    throw (.versionedHashMismatch index expected actual)
  -- The commitments match the blobs and the proofs.
  unless ← (verifyBlobBundle setup fork blobs commitments proofs).mapError .kzg do
    throw .proofRejected

/--
Check the blobs of a network form at `fork`, as EIP-4844 and EIP-7594 ask.

A frame transaction in the form must have versioned hashes, as EIP-8141 asks.

The counts match, each commitment hashes to its versioned hash, and the proofs verify.

The checks of the transaction itself are separate.
-/
def validateNetwork (setup : TrustedSetup) (fork : Fork) (w : NetworkBlobTransaction) :
    Except NetworkError Unit := do
  -- EIP-8141: only a frame transaction with versioned hashes comes in a network form.
  checkCarriesBlobs w
  validateBlobs setup fork w.tx.blobVersionedHashes w.blobs w.commitments w.proofs

/--
Check a network form with its blobs elided, as eth/72 sends it.

A frame transaction in the form must have versioned hashes, as EIP-8141 asks.

The blobs are empty, and each versioned hash has 128 cell proofs and a commitment that hashes to it.

The cell proofs are verified once the cells arrive, and the transaction is checked apart.
-/
def validateElided (w : NetworkBlobTransaction) : Except NetworkError Unit := do
  -- The caller decodes the form at Fusaka or later, where the form of EIP-7594 holds.
  let hashes := w.tx.blobVersionedHashes
  -- EIP-8141: only a frame transaction with versioned hashes comes in a network form.
  --
  -- EthLib's reading: EIP-8070 names blob transactions only.
  --
  -- EIP-8141 sends a frame transaction with blobs exactly as a blob transaction.
  --
  -- So its blobs are elided too.
  checkCarriesBlobs w
  -- EIP-8070: PooledTransactions of eth/72 writes the blobs of a blob transaction as `[]`.
  unless w.blobs.isEmpty do throw (.blobsNotElided w.blobs.length)
  -- EIP-8070: the commitments and cell proofs of the EIP-7594 form, from Fusaka, are unchanged.
  --
  -- EIP-7594: one commitment per blob, and one proof per cell of each extended blob.
  --
  -- EthLib's reading: with the blobs elided, the counts are per versioned hash.
  unless w.commitments.length == hashes.length &&
      w.proofs.length == proofCount .fusaka hashes.length do
    throw (.countMismatch hashes.length w.blobs.length w.commitments.length w.proofs.length)
  -- EIP-7594: commitment `i` hashes to versioned hash `i`.
  if let some (index, expected, actual) := firstHashMismatch hashes w.commitments then
    throw (.versionedHashMismatch index expected actual)

end EthLib.Execution.Transactions
