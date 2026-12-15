module

public import EthLib.Base.Exports
public import EthLib.Base.Exports.PyValue
public import EthLib.Cryptography.Bls
public import EthLib.Cryptography.Kzg.Constants
public import EthLib.Cryptography.Kzg.Polynomials
public import EthLib.Cryptography.Kzg.Core
public import EthLib.Cryptography.Kzg.Cells
public import EthLib.Cryptography.Kzg.Recovery
public import EthLib.Cryptography.Kzg.TrustedSetup
public import EthLib.Cryptography.Kzg.Errors

/-!
# `Exports.Kzg`

C-ABI exports for the Python bindings.

Each export is a C symbol that takes and returns Lean runtime objects.

The CPython extension under `bindings/python/` calls them on converted Python values.

The loader must initialize the Lean runtime before the first call.

Each input is a `ByteArray` or an `Array`.
-/

public section

namespace EthLib.Cryptography.Kzg.Exports

open EthLib.Exports (FromPy Result ExportError ToPy fromPy toPy toResult)

open EthLib.Cryptography.Kzg
open EthLib.Base (Bytes32 bytesOfVector)
open EthLib.Cryptography.Kzg.Constants

/-- An error reaches Python with its code and its own message. -/
instance : ExportError KzgError where
  code := KzgError.code
  message := KzgError.message

/-- A KZG proof reaches Python as its 48 bytes. -/
instance : ToPy KZGProof := ⟨fun proof => toPy proof.bytes⟩

/-- A KZG proof comes from Python as 48 bytes, not yet checked as a point. -/
instance : FromPy KZGProof := ⟨fun v => KZGProof.mk <$> fromPy v⟩

/-- The embedded trusted setup, decoded on its first read.

A thunk computes its value once, when it is first read, and keeps it.

So the 8257 points are decoded once, by the first export that reads them, and never at import.

The definition below must stay its only reader, so that one cached copy holds the setup. -/
private def embeddedSetupThunk : Thunk (Except KzgError TrustedSetup) :=
  Thunk.mk fun _ => TrustedSetup.ofHex

/-- The embedded trusted setup, read from its thunk.

Every export reads the setup here, so no other code reaches the thunk. -/
-- The attributes stop each caller from caching the setup in a constant of its own.
--
-- So exactly one cached copy holds the setup, and it is persistent before any thread reads it.
--
-- A second copy would mark the setup persistent while another thread may still change its counts.
@[never_extract, noinline]
def embeddedSetup (_ : Unit) : Except KzgError TrustedSetup := embeddedSetupThunk.get

/-- Run a KZG computation that reads the embedded trusted setup. -/
def runKzgWithSetup {α : Type} (act : TrustedSetup → Except KzgError α) : Result α :=
  toResult none (embeddedSetup () >>= act)

/-! ## Parsing

Each input arrives as untyped bytes and is read once into its fixed-length type.

A wrong length is rejected here with its size error, before the operation runs. -/

/-- Read a blob. -/
def parseBlob (b : ByteArray) : Except KzgError Blob :=
  Base.exactBytes BYTES_PER_BLOB b .badBlobSize

/-- Read the bytes of a commitment, which are not yet checked as a point. -/
def parseCommitment (b : ByteArray) : Except KzgError Bytes48 :=
  Base.exactBytes BYTES_PER_COMMITMENT b .badCommitmentSize

/-- Read the bytes of a proof, which are not yet checked as a point. -/
def parseProof (b : ByteArray) : Except KzgError Bytes48 :=
  Base.exactBytes BYTES_PER_PROOF b .badProofSize

/-- Read a field element. -/
def parseFieldElement (b : ByteArray) : Except KzgError Bytes32 :=
  Base.exactBytes BYTES_PER_FIELD_ELEMENT b .badFieldElementSize

/-- Read a cell. -/
def parseCell (b : ByteArray) : Except KzgError Cell :=
  Base.exactBytes BYTES_PER_CELL b .badCellSize

/-! ## Sizes

The Python C extension reads every size through these when its module loads.

So the binding fixes no constant of its own.

Each accessor takes a unit argument and ignores it, so its C signature is fixed.
-/

@[export eth_kzg_const_bytes_per_field_element]
def constBytesPerFieldElement (_ : Unit) : UInt64 :=
  UInt64.ofNat BYTES_PER_FIELD_ELEMENT

@[export eth_kzg_const_bytes_per_commitment]
def constBytesPerCommitment (_ : Unit) : UInt64 :=
  UInt64.ofNat BYTES_PER_COMMITMENT

@[export eth_kzg_const_bytes_per_proof]
def constBytesPerProof (_ : Unit) : UInt64 :=
  UInt64.ofNat BYTES_PER_PROOF

@[export eth_kzg_const_field_elements_per_blob]
def constFieldElementsPerBlob (_ : Unit) : UInt64 :=
  UInt64.ofNat FIELD_ELEMENTS_PER_BLOB

@[export eth_kzg_const_bytes_per_blob]
def constBytesPerBlob (_ : Unit) : UInt64 :=
  UInt64.ofNat BYTES_PER_BLOB

@[export eth_kzg_const_field_elements_per_cell]
def constFieldElementsPerCell (_ : Unit) : UInt64 :=
  UInt64.ofNat FIELD_ELEMENTS_PER_CELL

@[export eth_kzg_const_bytes_per_cell]
def constBytesPerCell (_ : Unit) : UInt64 :=
  UInt64.ofNat BYTES_PER_CELL

@[export eth_kzg_const_cells_per_ext_blob]
def constCellsPerExtBlob (_ : Unit) : UInt64 :=
  UInt64.ofNat CELLS_PER_EXT_BLOB

/-! ## Operations

A single output is a `ByteArray`, and several outputs are arrays of them, or pairs.

Booleans come back as `UInt8`.

An operation that can fail returns its value, or the code and the message of its error. -/

@[export eth_kzg_blob_to_kzg_commitment]
def blobToKzgCommitmentExport (blob : ByteArray) : Result ByteArray :=
  (bytesOfVector ·.bytes) <$> runKzgWithSetup fun setup => do
    blobToKzgCommitment setup (← parseBlob blob)

@[export eth_kzg_compute_challenge]
def computeChallengeExport
    (blob : ByteArray) (commitment : ByteArray) : Result ByteArray :=
  toResult none do
    let blob ← parseBlob blob
    let commitment ← parseCommitment commitment
    let _ ← blobToPolynomial blob
    let commitment ← bytesToKzgCommitment commitment
    return bytesOfVector (blsFieldToBytes (computeChallenge blob commitment))

/-- An 80-byte buffer: the 48-byte proof, then the 32 bytes of `y`. -/
@[export eth_kzg_compute_kzg_proof]
def computeKzgProofExport
    (blob : ByteArray) (z : ByteArray) : Result ByteArray := do
  let (proof, y) ← runKzgWithSetup fun setup => do
    computeKzgProof setup (← parseBlob blob) (← parseFieldElement z)
  return bytesOfVector proof.bytes ++ bytesOfVector y

@[export eth_kzg_verify_kzg_proof]
def verifyKzgProofExport
    (commitment : ByteArray) (z : ByteArray)
    (y : ByteArray) (proof : ByteArray) : Result UInt8 := do
  let ok ← runKzgWithSetup fun setup => do
    verifyKzgProof setup (← parseCommitment commitment) (← parseFieldElement z)
      (← parseFieldElement y) (← parseProof proof)
  return if ok then 1 else 0

@[export eth_kzg_compute_blob_kzg_proof]
def computeBlobKzgProofExport
    (blob : ByteArray) (commitment : ByteArray) : Result ByteArray :=
  (bytesOfVector ·.bytes) <$> runKzgWithSetup fun setup => do
    computeBlobKzgProof setup (← parseBlob blob) (← parseCommitment commitment)

@[export eth_kzg_verify_blob_kzg_proof]
def verifyBlobKzgProofExport
    (blob : ByteArray) (commitment : ByteArray) (proof : ByteArray)
    : Result UInt8 := do
  let ok ← runKzgWithSetup fun setup => do
    verifyBlobKzgProof setup (← parseBlob blob) (← parseCommitment commitment) (← parseProof proof)
  return if ok then 1 else 0

@[export eth_kzg_verify_blob_kzg_proof_batch]
def verifyBlobKzgProofBatchExport
    (blobs : Array ByteArray)
    (commitments : Array ByteArray)
    (proofs : Array ByteArray) : Result UInt8 := do
  let ok ← runKzgWithSetup fun setup => do
    verifyBlobKzgProofBatch setup (← blobs.mapM parseBlob) (← commitments.mapM parseCommitment)
      (← proofs.mapM parseProof)
  return if ok then 1 else 0

@[export eth_kzg_compute_cells]
def computeCellsExport (blob : ByteArray) : Result ByteArray := do
  let cells ← toResult none do computeCells (← parseBlob blob)
  return cells.foldl (· ++ bytesOfVector ·) ByteArray.empty

@[export eth_kzg_compute_verify_cell_kzg_proof_batch_challenge]
def computeVerifyCellKzgProofBatchChallengeExport
    (commitments : Array ByteArray)
    (commitmentIndicesBE : ByteArray)
    (cellIndicesBE : ByteArray)
    (cosetsEvals : Array ByteArray)
    (proofs : Array ByteArray) : Result ByteArray :=
  toResult none do
    let commitmentIndices ← unpackIndicesBE commitmentIndicesBE
    let cellIndices       ← unpackIndicesBE cellIndicesBE
    if cellIndices.size ≠ commitmentIndices.size then
      throw (.inputLengthMismatch "cellIndices" commitmentIndices.size cellIndices.size)
    if cosetsEvals.size ≠ commitmentIndices.size then
      throw (.inputLengthMismatch "cosetsEvals" commitmentIndices.size cosetsEvals.size)
    if proofs.size ≠ commitmentIndices.size then
      throw (.inputLengthMismatch "proofs" commitmentIndices.size proofs.size)
    let commitments ← commitments.mapM parseCommitment
    let commitments ← commitments.zipIdx.mapM fun (commitment, i) =>
      match bytesToKzgCommitment commitment with
      | .ok c    => pure c
      | .error _ => throw (.invalidCommitment (some i))
    if commitmentIndices.any (· ≥ commitments.size) then
      let index := (commitmentIndices.find? (· ≥ commitments.size)).getD 0
      throw (.commitmentIndexOutOfBounds index commitments.size)
    if cellIndices.any (· ≥ Constants.CELLS_PER_EXT_BLOB) then
      let index := (cellIndices.find? (· ≥ Constants.CELLS_PER_EXT_BLOB)).getD 0
      throw (.cellIndexOutOfBounds index)
    let proofs ← proofs.mapM parseProof
    let proofs ← proofs.zipIdx.mapM fun (proof, i) =>
      match bytesToKzgProof proof with
      | .ok p    => pure p
      | .error _ => throw (.invalidProof (some i))
    let evals : Array CosetEvals ← cosetsEvals.mapM fun ce => do
      cellToCosetEvals (← parseCell ce)
    return bytesOfVector <| blsFieldToBytes
      (computeVerifyCellKzgProofBatchChallenge
        commitments commitmentIndices cellIndices evals proofs)

@[export eth_kzg_compute_cells_and_kzg_proofs]
def computeCellsAndKzgProofsExport (blob : ByteArray) : Result ByteArray := do
  let (cells, proofs) ← runKzgWithSetup fun setup => do
    computeCellsAndKzgProofs setup (← parseBlob blob)
  let cellsBuf  := cells.foldl  (· ++ bytesOfVector ·) ByteArray.empty
  let proofsBuf := proofs.foldl (· ++ bytesOfVector ·.bytes) ByteArray.empty
  return cellsBuf ++ proofsBuf

@[export eth_kzg_verify_cell_kzg_proof_batch]
def verifyCellKzgProofBatchExport
    (commitments : Array ByteArray)
    (cellIndicesBE : ByteArray)
    (cells : Array ByteArray)
    (proofs : Array ByteArray) : Result UInt8 := do
  let ok ← runKzgWithSetup fun setup => do
    let cellIndices ← unpackIndicesBE cellIndicesBE
    verifyCellKzgProofBatch setup (← commitments.mapM parseCommitment) cellIndices
      (← cells.mapM parseCell) (← proofs.mapM parseProof)
  return if ok then 1 else 0

@[export eth_kzg_recover_cells_and_kzg_proofs]
def recoverCellsAndKzgProofsExport
    (cellIndicesBE : ByteArray) (cells : Array ByteArray) : Result ByteArray := do
  let (cells', proofs') ← runKzgWithSetup fun setup => do
    let cellIndices ← unpackIndicesBE cellIndicesBE
    recoverCellsAndKzgProofs setup cellIndices (← cells.mapM parseCell)
  let cellsBuf  := cells'.foldl  (· ++ bytesOfVector ·) ByteArray.empty
  let proofsBuf := proofs'.foldl (· ++ bytesOfVector ·.bytes) ByteArray.empty
  return cellsBuf ++ proofsBuf

end EthLib.Cryptography.Kzg.Exports
