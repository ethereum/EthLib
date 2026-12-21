module

public import EthLib.Cryptography.Bls.Fr

/-!
# `Kzg.Constants`

The constants of the KZG commitments of EIP-4844 and of the cells of EIP-7594.

Each doc cites the EIP that states the value, or the text that the EIP links, at its section.

- [EIP-4844][eip4844] states some in §Parameters and §Type aliases.
- Its §Cryptographic Helpers links the text of the commitments.
- [EIP-7594][eip7594] §Specification links the text of the cells.

[eip4844]: https://eips.ethereum.org/EIPS/eip-4844
[eip7594]: https://eips.ethereum.org/EIPS/eip-7594#specification
-/

@[expose] public section

namespace EthLib.Cryptography.Kzg.Constants

/-- Primitive root of unity for the BLS12-381 scalar field.

It is in §Constants of the commitments that the text linked from EIP-7594 §Specification extends. -/
def PRIMITIVE_ROOT_OF_UNITY : Nat := 7

/-- Scalar field modulus of BLS12-381, EIP-4844 §Parameters. -/
@[inline] def BLS_MODULUS : Nat := EthLib.Cryptography.Bls.Fr.modulus

/-- Number of bytes in a serialized KZG commitment: `KZGCommitment` is `Bytes48`.

It is in EIP-4844 §Type aliases. -/
def BYTES_PER_COMMITMENT : Nat := 48

/-- Number of bytes in a serialized KZG proof: `KZGProof` is `Bytes48`, EIP-4844 §Type aliases. -/
def BYTES_PER_PROOF : Nat := 48

/-- Number of bytes in a serialized field element, EIP-4844 §Parameters. -/
def BYTES_PER_FIELD_ELEMENT : Nat := 32

/-- Number of field elements in a blob, EIP-4844 §Parameters. -/
def FIELD_ELEMENTS_PER_BLOB : Nat := 4096

/-- Number of bytes in a blob, the length of the `Blob` of EIP-4844 §Type aliases. -/
def BYTES_PER_BLOB : Nat := BYTES_PER_FIELD_ELEMENT * FIELD_ELEMENTS_PER_BLOB

/-- Number of field elements in an extended blob.

It is in §Preset, Cells, of the text that EIP-7594 §Specification links. -/
def FIELD_ELEMENTS_PER_EXT_BLOB : Nat := 2 * FIELD_ELEMENTS_PER_BLOB

/-- Number of field elements in a cell.

It is in §Preset, Cells, of the text that EIP-7594 §Specification links. -/
def FIELD_ELEMENTS_PER_CELL : Nat := 64

/-- Number of bytes in a cell.

It is in §Preset, Cells, of the text that EIP-7594 §Specification links. -/
def BYTES_PER_CELL : Nat := FIELD_ELEMENTS_PER_CELL * BYTES_PER_FIELD_ELEMENT

/-- Number of cells in an extended blob.

It is in §Preset, Cells, of the text that EIP-7594 §Specification links. -/
def CELLS_PER_EXT_BLOB : Nat := FIELD_ELEMENTS_PER_EXT_BLOB / FIELD_ELEMENTS_PER_CELL

/-- Serialized form of the point at infinity on the G1 group.

It is in §Constants of the text that EIP-4844 §Cryptographic Helpers links.

It is the output of Appendix C.1 of the pairing-friendly curves draft at infinity on `E`. -/
def G1_POINT_AT_INFINITY : Vector UInt8 48 :=
  (Vector.replicate 48 0).set 0 0xc0

/-- Number of G2 points in the trusted setup.

It is in §Preset, Trusted setup, of the text that EIP-4844 §Cryptographic Helpers links. -/
def KZG_SETUP_G2_LENGTH : Nat := 65

/-- Length of a compressed G2 point in bytes.

The pairing-friendly curves draft, Appendix C, serializes compressed points of `E'` in 96 bytes. -/
def BYTES_PER_G2_POINT : Nat := 96

/-!
## Domain separators

Each domain separator starts the hash input of one Fiat-Shamir challenge.

Each is 16 ASCII bytes.

Neither EIP-4844 nor EIP-7594 states these bytes in its own text.

The texts that EIP-4844 §Cryptographic Helpers and EIP-7594 §Specification link state them.
-/

/-- Domain separator for the Fiat-Shamir challenge of a blob and its commitment.

It is in §Preset, Blob, of the text that EIP-4844 §Cryptographic Helpers links. -/
def FIAT_SHAMIR_PROTOCOL_DOMAIN : ByteArray := String.toUTF8 "FSBLOBVERIFY_V1_"

/-- Domain separator for the Fiat-Shamir challenge of the batch check of blob proofs.

It is in §Preset, Blob, of the text that EIP-4844 §Cryptographic Helpers links. -/
def RANDOM_CHALLENGE_KZG_BATCH_DOMAIN : ByteArray := String.toUTF8 "RCKZGBATCH___V1_"

/-- Domain separator for the Fiat-Shamir challenge of the batch check of cell proofs.

It is in §Preset, Cells, of the text that EIP-7594 §Specification links. -/
def RANDOM_CHALLENGE_KZG_CELL_BATCH_DOMAIN : ByteArray := String.toUTF8 "RCKZGCBATCH__V1_"

end EthLib.Cryptography.Kzg.Constants
