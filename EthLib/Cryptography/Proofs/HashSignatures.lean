module

public import Spec.Schemes.LeanXmss
public import Spec.Schemes.LeanSphincs

/-!
# leanXMSS and leanSPHINCS

Two post-quantum hash-based signature schemes, as leanVM's Spec package defines them.

EthLib defines neither scheme: each name below stands for leanVM's definition at the pinned commit.

Keys, messages and signatures are their bytes, and leanVM's scheme reads the fields from them.

Signature verification as deployed hashes with Keccak-256 over leanVM's Keccak-f[1600].

The specification imports only the leanXMSS module of this package and the modules it needs.

The types the two schemes share are in [`formal/Spec/Schemes/HashSignatures.lean`][shared].

[shared]: https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/HashSignatures.lean
-/

@[expose] public section

namespace EthLib.Cryptography.HashSignatures

/-- The message to sign: its 40 bytes. -/
abbrev Message := HashSig.Message

end EthLib.Cryptography.HashSignatures

/-!
## leanXMSS

One Merkle tree of height 32 over `2^32` WOTS+C one-time keys.

leanVM defines it in [`formal/Spec/Schemes/LeanXmss.lean`][xmss].

[xmss]: https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/LeanXmss.lean
-/

namespace EthLib.Cryptography.HashSignatures.Xmss

/-- A public key: 40 bytes, the 20-byte public parameter then the 20-byte Merkle root. -/
abbrev PublicKey := LeanXmss.PublicKey

/-- A signature: 2264 bytes, the leaf index, randomizer, chain values, then the path. -/
abbrev Signature := LeanXmss.Signature

/-- Whether the signature verifies the message under the public key, as deployed. -/
abbrev verify : PublicKey → Message → Signature → Bool := LeanXmss.verify

end EthLib.Cryptography.HashSignatures.Xmss

/-!
## leanSPHINCS

A variant of SLH-DSA (FIPS 205) on Keccak-256, with WOTS+C one-time keys.

Its hypertree has 3 layers, of heights 5, 5 and 20 from the bottom.

leanVM defines it in [`formal/Spec/Schemes/LeanSphincs.lean`][sphincs].

[sphincs]: https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/LeanSphincs.lean
-/

namespace EthLib.Cryptography.HashSignatures.Sphincs

/-- A public key: 40 bytes, the public parameter then the root of the top tree. -/
abbrev PublicKey := _root_.Sphincs.PublicKey

/-- A signature: 6772 bytes, the randomizer, the FORS openings, then the layers from the bottom. -/
abbrev Signature := _root_.Sphincs.Signature

/-- Whether the signature verifies the message under the public key, as deployed. -/
abbrev verify : PublicKey → Message → Signature → Bool := _root_.Sphincs.verify

end EthLib.Cryptography.HashSignatures.Sphincs

end
