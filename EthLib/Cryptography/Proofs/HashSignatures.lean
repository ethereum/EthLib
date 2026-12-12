module

public import Statement.LeanXmss
public import Statement.LeanSphincs

/-!
# leanXMSS and leanSPHINCS

Two post-quantum hash-based signature schemes, as leanVM's statement package defines them.

EthLib defines neither scheme: each name below stands for leanVM's definition at the pinned commit.

Keys, messages and signatures are their bytes, and leanVM's scheme reads the fields from them.

Signature verification as deployed hashes with Keccak-256 over leanVM's Keccak-f[1600].

The module sits among the properties, as leanVM's statement package is a dependency of them only.

The types the two schemes share are in [`formal/Statement/HashSignatures.lean`][shared].

[shared]: https://github.com/leanEthereum/leanVM/blob/ae8153db6b1d4e1baa47e4921bbf64352d99e7f0/formal/Statement/HashSignatures.lean
-/

@[expose] public section

namespace EthLib.Cryptography.HashSignatures

/-- The message to sign: its 36 bytes. -/
abbrev Message := HashSig.Message

end EthLib.Cryptography.HashSignatures

/-!
## leanXMSS

One Merkle tree of height 32 over `2^32` WOTS+C one-time keys.

leanVM defines it in [`formal/Statement/LeanXmss.lean`][xmss].

[xmss]: https://github.com/leanEthereum/leanVM/blob/ae8153db6b1d4e1baa47e4921bbf64352d99e7f0/formal/Statement/LeanXmss.lean
-/

namespace EthLib.Cryptography.HashSignatures.Xmss

/-- A public key: 36 bytes, the 18-byte Merkle root then the 18-byte public parameter. -/
abbrev PublicKey := LeanXmss.PublicKey

/-- A signature: 1894 bytes, the leaf index, randomizer, chain values, then the path. -/
abbrev Signature := LeanXmss.Signature

/-- Whether the signature verifies the message under the public key, as deployed. -/
abbrev verify : PublicKey → Message → Signature → Bool := LeanXmss.verifyWithKeccak

end EthLib.Cryptography.HashSignatures.Xmss

/-!
## leanSPHINCS

A variant of SLH-DSA (FIPS 205) on Keccak-256, with WOTS+C one-time keys.

Its hypertree has 3 layers, of heights 5, 5 and 18 from the bottom.

leanVM defines it in [`formal/Statement/LeanSphincs.lean`][sphincs].

[sphincs]: https://github.com/leanEthereum/leanVM/blob/ae8153db6b1d4e1baa47e4921bbf64352d99e7f0/formal/Statement/LeanSphincs.lean
-/

namespace EthLib.Cryptography.HashSignatures.Sphincs

/-- A public key: 36 bytes, the public parameter then the root of the top tree. -/
abbrev PublicKey := _root_.Sphincs.PublicKey

/-- A signature: 5646 bytes, the randomizer, the FORS openings, then the layers from the bottom. -/
abbrev Signature := _root_.Sphincs.Signature

/-- Whether the signature verifies the message under the public key, as deployed. -/
abbrev verify : PublicKey → Message → Signature → Bool := _root_.Sphincs.verifyWithKeccak

end EthLib.Cryptography.HashSignatures.Sphincs

end
