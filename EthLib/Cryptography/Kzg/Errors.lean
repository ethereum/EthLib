module

/-!
# `Kzg.Errors`

Typed errors for the KZG surface.

Every operation returns its result or one of these errors, so a failure names its cause.

The C exports pass the code and the message of an error to the bindings.
-/

@[expose] public section

namespace EthLib.Cryptography.Kzg

/-- Every way a KZG operation can reject its input. -/
inductive KzgError where
  /-- A blob was not 131072 bytes long. -/
  | badBlobSize (actual : Nat)
  /-- A commitment was not 48 bytes long. -/
  | badCommitmentSize (actual : Nat)
  /-- A proof was not 48 bytes long. -/
  | badProofSize (actual : Nat)
  /-- A cell was not 2048 bytes long. -/
  | badCellSize (actual : Nat)
  /-- A field element, `z` or `y`, was not 32 bytes long. -/
  | badFieldElementSize (actual : Nat)
  /-- Commitment bytes failed group validation. -/
  | invalidCommitment (index : Option Nat)
  /-- Proof bytes failed group validation. -/
  | invalidProof (index : Option Nat)
  /-- A field element was not canonical. -/
  | invalidFieldElement (index : Option Nat)
  /-- An input array, named by its parameter, did not have the length of the array it must match. -/
  | inputLengthMismatch (input : String) (expected actual : Nat)
  /-- A G1 linear combination got different point and scalar counts. -/
  | lincombLengthMismatch (points scalars : Nat)
  /-- A commitment index, `index`, named no commitment among the `count` given.

  It is the first such index of the list. -/
  | commitmentIndexOutOfBounds (index count : Nat)
  /-- A cell index, `index`, was 128 or more.

  When a list of indices is checked, it is the first such index of the list. -/
  | cellIndexOutOfBounds (index : Nat)
  /-- Cell indices were not strictly ascending.

  The index `next` came right after `previous`, and is not larger.

  It is the first such pair of the list. -/
  | indicesNotAscending (previous next : Nat)
  /-- Fewer than 50% of a blob's cells were provided: `count` of them. -/
  | notEnoughCells (count : Nat)
  /-- More cells than exist in an extended blob were provided: `count` of them. -/
  | tooManyCells (count : Nat)
  /-- Polynomial division by an empty polynomial, or by one with a zero leading coefficient.

  Division in `Fr` alone would give a wrong polynomial, with no error. -/
  | zeroDivisorPolynomial
  /-- A coefficient-form product would have more than 8192 coefficients. -/
  | polynomialProductTooLong (lenA lenB : Nat)
  /-- An evaluation-form polynomial did not have 4096 elements. -/
  | badPolynomialSize (actual : Nat)
  /-- The list of commitments of the core cell check contained a repeated commitment.

  The commitment at position `index`, counted from 0, is the first to repeat an earlier one. -/
  | duplicateCommitments (index : Nat)
  /-- 48-byte input failed to decompress to a G1 point. -/
  | invalidG1Point
  /-- Every cell of the extended blob was missing.

  The vanishing polynomial of that case does not fit, and recovery needs half the cells anyway. -/
  | tooManyMissingCells
  /-- A buffer of packed 8-byte indices has a length that is not a multiple of 8. -/
  | badIndicesBytesSize (actual : Nat)
  /-- A list of the trusted setup had the wrong length, or one of its points did not decode. -/
  | invalidTrustedSetup
  deriving DecidableEq, Repr

/-- Human-readable description, used at the C-ABI boundary. -/
def KzgError.message : KzgError → String
  | .badBlobSize actual         => s!"bad blob size: {actual}"
  | .badCommitmentSize actual   => s!"bad commitment size: {actual}"
  | .badProofSize actual        => s!"bad proof size: {actual}"
  | .badCellSize actual         => s!"bad cell size: {actual}"
  | .badFieldElementSize actual => s!"bad field element size: {actual}"
  | .invalidCommitment (some index) => s!"invalid commitment at index {index}"
  | .invalidCommitment none         => "invalid commitment"
  | .invalidProof (some index)      => s!"invalid proof at index {index}"
  | .invalidProof none              => "invalid proof"
  | .invalidFieldElement (some index) => s!"invalid field element at index {index}"
  | .invalidFieldElement none         => "invalid field element"
  | .inputLengthMismatch input expected actual =>
      s!"input length mismatch: {input} has length {actual}, expected {expected}"
  | .lincombLengthMismatch points scalars =>
      s!"linear combination length mismatch: {points} points, {scalars} scalars"
  | .commitmentIndexOutOfBounds index count =>
      s!"out-of-bounds commitment index: {index}, expected below {count}"
  | .cellIndexOutOfBounds index => s!"cell index out of bounds: {index}"
  | .indicesNotAscending previous next =>
      s!"indices not strictly ascending: {next} after {previous}"
  | .notEnoughCells count       => s!"not enough cells provided: {count}"
  | .tooManyCells count         => s!"too many cells provided: {count}"
  | .zeroDivisorPolynomial      => "division by zero polynomial"
  | .polynomialProductTooLong lenA lenB =>
      s!"polynomial product too long: {lenA} + {lenB} coefficients"
  | .badPolynomialSize actual   => s!"bad polynomial size: {actual}"
  | .duplicateCommitments index =>
      s!"duplicate commitments: commitment {index} repeats an earlier one"
  | .invalidG1Point             => "invalid G1 point"
  | .tooManyMissingCells        => "too many missing cells"
  | .badIndicesBytesSize actual =>
      s!"bad indices byte buffer size: {actual} (must be a multiple of 8)"
  | .invalidTrustedSetup        => "invalid trusted setup"

/-- The stable code of an error, one per constructor, for the C exports.

The code ignores the arguments of the constructor, which the message carries.

A new constructor takes a new code, so that each code keeps its meaning. -/
def KzgError.code : KzgError → UInt32
  | .badBlobSize _             => 1
  | .badCommitmentSize _       => 2
  | .badProofSize _            => 3
  | .badCellSize _             => 4
  | .badFieldElementSize _     => 5
  | .invalidCommitment _       => 6
  | .invalidProof _            => 7
  | .invalidFieldElement _     => 8
  | .inputLengthMismatch ..    => 9
  | .lincombLengthMismatch ..  => 10
  | .commitmentIndexOutOfBounds .. => 11
  | .cellIndexOutOfBounds _    => 12
  | .indicesNotAscending ..    => 13
  | .notEnoughCells _          => 14
  | .tooManyCells _            => 15
  | .zeroDivisorPolynomial     => 16
  | .polynomialProductTooLong .. => 17
  | .badPolynomialSize _       => 18
  | .duplicateCommitments _    => 19
  | .invalidG1Point            => 20
  | .tooManyMissingCells       => 21
  | .badIndicesBytesSize _     => 22
  | .invalidTrustedSetup       => 23

end EthLib.Cryptography.Kzg
