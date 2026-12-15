module

public import EthLib.Cryptography.Proofs.Hash.Sha256
public import EthLib.Cryptography.Proofs.Hash.Sha512
public import EthLib.Cryptography.Hash.Hmac

/-!
# Proofs: HMAC

Every HMAC-SHA-256 tag is 32 bytes long, and the types fix the sizes of the other tags.

The key block follows step (1) of [RFC 2104 §2][rfc2104], for every hash.

The pads act byte by byte, as steps (2) and (5) of the RFC XOR the key block with `ipad` and `opad`.

[rfc2104]: https://www.rfc-editor.org/rfc/rfc2104#section-2
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Hmac

/-- Every tag is 32 bytes long, whatever the key and the message. -/
@[simp] theorem hmacSha256Bytes_size (key message : ByteArray) :
    (hmacSha256Bytes key message).size = 32 :=
  (hmacSha256 key message).size_toArray

/-- The SHA-256 hash of HMAC is SHA-256. -/
@[simp] theorem SHA256_hash (message : ByteArray) :
    ⟨(SHA256.hash message).toArray⟩ = Sha256.hash message := rfl

/-- The SHA-512 hash of HMAC is SHA-512. -/
@[simp] theorem SHA512_hash (message : ByteArray) :
    ⟨(SHA512.hash message).toArray⟩ = Sha512.hash message := rfl

/-! ## The key block -/

/-- A key of at most `B` bytes is padded with zero bytes to `B` bytes. -/
theorem blockKey_of_le {H : HashFunction} {key : ByteArray} (h : key.size ≤ H.blockSize) :
    blockKey H key = key ++ ⟨Array.replicate (H.blockSize - key.size) 0⟩ := by
  rw [blockKey, ite_eq_right (Nat.not_lt.mpr h)]

/-- A key longer than `B` bytes is hashed first.

Its `L`-byte hash is padded with zero bytes to `B` bytes. -/
theorem blockKey_of_lt {H : HashFunction} {key : ByteArray} (h : H.blockSize < key.size) :
    blockKey H key =
      ⟨(H.hash key).toArray⟩ ++ ⟨Array.replicate (H.blockSize - H.digestSize) 0⟩ := by
  rw [blockKey, ite_eq_left h]
  simp only [ByteArray.size, Vector.size_toArray]

/-- The key block has `B` bytes. -/
theorem blockKey_size (H : HashFunction) (key : ByteArray) :
    (blockKey H key).size = H.blockSize := by
  by_cases h : H.blockSize < key.size
  · rw [blockKey_of_lt h, ByteArray.size_append]
    simp only [ByteArray.size, Vector.size_toArray, Array.size_replicate]
    have := H.fits
    omega
  · have h := Nat.not_lt.mp h
    rw [blockKey_of_le h, ByteArray.size_append]
    simp only [ByteArray.size, Array.size_replicate] at h ⊢
    omega

/-- Zero bytes appended to a key of at most `B` bytes leave the key block unchanged. -/
theorem blockKey_append_zeros {H : HashFunction} {key : ByteArray} {n : Nat}
    (h : key.size + n ≤ H.blockSize) :
    blockKey H (key ++ ⟨Array.replicate n 0⟩) = blockKey H key := by
  have h' : (key ++ ⟨Array.replicate n 0⟩).size ≤ H.blockSize := by
    rw [ByteArray.size_append]
    simp only [ByteArray.size, Array.size_replicate] at h ⊢
    omega
  rw [blockKey_of_le h', blockKey_of_le (by omega), ByteArray.append_assoc]
  congr 1
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.size_append]
  simp only [ByteArray.size, Array.size_replicate] at h ⊢
  rw [Array.replicate_append_replicate]
  congr 1
  omega

/-- Zero bytes appended to a key of at most `B` bytes leave the tag unchanged. -/
theorem mac_append_zeros {H : HashFunction} {key : ByteArray} {n : Nat}
    (h : key.size + n ≤ H.blockSize) (message : ByteArray) :
    mac H (key ++ ⟨Array.replicate n 0⟩) message = mac H key message := by
  unfold mac
  rw [blockKey_append_zeros h]

/-- Zero bytes appended to a key of at most `B` bytes leave the HMAC-SHA-256 tag unchanged. -/
theorem hmacSha256Bytes_append_zeros {key : ByteArray} {n : Nat}
    (h : key.size + n ≤ Sha256.BLOCK_SIZE_BYTES) (message : ByteArray) :
    hmacSha256Bytes (key ++ ⟨Array.replicate n 0⟩) message = hmacSha256Bytes key message := by
  unfold hmacSha256Bytes hmacSha256
  rw [mac_append_zeros (H := SHA256) h]

/-! ## The pads -/

/-- XOR with a pad keeps the length. -/
theorem xorPad_size (block : ByteArray) (pad : UInt8) : (xorPad block pad).size = block.size :=
  Array.size_map ..

/-- XOR with a pad acts byte by byte. -/
theorem xorPad_getElem {block : ByteArray} {pad : UInt8} {i : Nat} (h : i < block.size) :
    (xorPad block pad)[i]'(by rw [xorPad_size]; exact h) = block[i] ^^^ pad :=
  Array.getElem_map ..

end EthLib.Cryptography.Hash.Hmac
