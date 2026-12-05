module

public import Statement.LeanXmss
public import Statement.LeanSphincs

/-!
# leanXMSS and leanSPHINCS

Two post-quantum hash-based signature schemes, as leanVM's statement package defines them.

EthLib defines neither scheme: each name below stands for leanVM's definition at the pinned commit.

Signature verification as deployed hashes with Keccak-256 over leanVM's Keccak-f[1600].

The module sits among the properties, since leanVM's definitions import Mathlib and VCVio.

The types the two schemes share are in [`formal/Statement/HashSignatures.lean`][shared].

[shared]: https://github.com/leanEthereum/leanVM/blob/a40855fdad6122155d200b776e59119016c0d8a8/formal/Statement/HashSignatures.lean
-/

@[expose] public section

namespace EthLib.Cryptography.HashSignatures

/-- The message to sign: a 256-bit vector, hashed as its 32 bytes in little-endian order. -/
abbrev Message := HashSig.Message

end EthLib.Cryptography.HashSignatures

/-!
## leanXMSS

One Merkle tree of height 32 over `2^32` WOTS+C one-time keys.

leanVM defines it in [`formal/Statement/LeanXmss.lean`][xmss].

[xmss]: https://github.com/leanEthereum/leanVM/blob/a40855fdad6122155d200b776e59119016c0d8a8/formal/Statement/LeanXmss.lean
-/

namespace EthLib.Cryptography.HashSignatures.Xmss

/-- A public key: the Merkle root and the 16-byte public parameter. -/
abbrev PublicKey := HashSig.PublicKey

/-- A signature: the leaf index, the randomizer, the chain values and the authentication path. -/
abbrev Signature := LeanXmss.Signature

/-- Whether the signature verifies the message under the public key, as deployed. -/
abbrev verify : PublicKey → Message → Signature → Bool := LeanXmss.verifyWithKeccak

end EthLib.Cryptography.HashSignatures.Xmss

/-!
## leanSPHINCS

A variant of SLH-DSA (FIPS 205) on Keccak-256, with WOTS+C one-time keys.

Its hypertree has 3 layers, of heights 8, 8 and 10 from the bottom.

leanVM defines it in [`formal/Statement/LeanSphincs.lean`][sphincs].

[sphincs]: https://github.com/leanEthereum/leanVM/blob/a40855fdad6122155d200b776e59119016c0d8a8/formal/Statement/LeanSphincs.lean
-/

namespace EthLib.Cryptography.HashSignatures.Sphincs

/-- A public key: the public seed, then the root of the top tree. -/
abbrev PublicKey := _root_.Sphincs.PublicKey

/-- A signature: the randomizer, the FORS openings, then each layer's signature and path. -/
abbrev Signature := _root_.Sphincs.Signature

/-- Whether the signature verifies the message under the public key, as deployed. -/
abbrev verify : PublicKey → Message → Signature → Bool := _root_.Sphincs.verifyWithKeccak

end EthLib.Cryptography.HashSignatures.Sphincs

end
