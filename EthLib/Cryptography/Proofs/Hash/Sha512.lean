module

public import EthLib.Cryptography.Hash.Sha512
public import EthLib.Cryptography.Proofs.Hash.Padding
public import EthLib.Cryptography.Proofs.Hash.PrimeRoots

/-!
# Proofs: SHA-512

The constants are the ones that FIPS 180-4 derives from the roots of the first primes.

The padded message is whole 128-byte blocks, and every digest is 64 bytes long.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Sha512

/-! ## The constants -/

/--
The initial hash value is the one that FIPS 180-4 §5.3.5 derives.

It comes from the square roots of the first 8 primes.

So no initial word is taken on trust.
-/
theorem IV_from_primes :
    (PrimeRoots.smallPrimes 20).length = 8 ∧ IV.toList.length = 8 ∧
      ((PrimeRoots.smallPrimes 20).zip (IV.toList.map UInt64.toNat)).all
        (fun pair => PrimeRoots.squareRootFraction 64 pair.1 pair.2) = true := by
  decide +kernel

/--
The round constants are the ones that FIPS 180-4 §4.2.3 derives.

They come from the cube roots of the first 80 primes.

So no round constant is taken on trust.
-/
theorem K_from_primes :
    (PrimeRoots.smallPrimes 410).length = 80 ∧ K.toList.length = 80 ∧
      ((PrimeRoots.smallPrimes 410).zip (K.toList.map UInt64.toNat)).all
        (fun pair => PrimeRoots.cubeRootFraction 64 pair.1 pair.2) = true := by
  decide +kernel

/-! ## The padding -/

/-- The length field has sixteen bytes. -/
@[simp] theorem lengthBytes_size (size : Nat) : (lengthBytes size).size = LENGTH_SIZE_BYTES := by
  simp [lengthBytes, ByteArray.size]

/-- A padded message is whole blocks of 128 bytes, FIPS 180-4 §5.1.2. -/
theorem pad_size_mod (message : ByteArray) : (pad message).size % BLOCK_SIZE_BYTES = 0 :=
  Padding.pad_size_mod (by decide) lengthBytes_size message

/-- The padded message holds the message, the `0x80` byte, the zeros and sixteen length bytes. -/
theorem pad_size (message : ByteArray) :
    (pad message).size = message.size + 1 +
      Padding.paddingZeros BLOCK_SIZE_BYTES LENGTH_SIZE_BYTES message.size + LENGTH_SIZE_BYTES :=
  Padding.pad_size lengthBytes_size message

/-! ## The digest -/

/-- Writing a word appends eight bytes. -/
@[simp] theorem pushWord_size (out : ByteArray) (w : UInt64) :
    (pushWord out w).size = out.size + 8 := by
  simp [pushWord]

/-- The digest has 64 bytes. -/
@[simp] theorem digest_size (H : State) : (digest H).size = DIGEST_SIZE_BYTES := by
  simp only [digest, pushWord_size]
  rfl

/-- Every SHA-512 digest has 64 bytes, whatever the message. -/
@[simp] theorem hash_size (message : ByteArray) : (hash message).size = DIGEST_SIZE_BYTES :=
  digest_size _

/-- The digest as a vector holds the bytes of the digest. -/
@[simp] theorem hash64_toArray (message : ByteArray) :
    (hash64 message).toArray = (hash message).data := rfl

end EthLib.Cryptography.Hash.Sha512
