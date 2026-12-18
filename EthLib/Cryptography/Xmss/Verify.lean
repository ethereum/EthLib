module

public import Spec.Schemes.LeanXmss
public import EthLib.Base.Bytes
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Xmss.Types

/-!
# `Xmss.Verify`

Verify one [leanXMSS signature][xmss] with [leanVM's fields and path fold][vm].

Use EthLib's Keccak-256 for the digest, chains and tree.

[xmss]: https://github.com/ethereum/lean-xmss/blob/627950c605b243fa4abbf5942ec8037e30951586/formal/Scheme/Spec.lean#L198-L207
[vm]: https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/LeanXmss.lean
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base

/-- Pass all 40 bytes of the message to leanVM. -/
def xmssMessageOf (message : Bytes40) : HashSig.Message :=
  ⟨message⟩

/-- Pass all 40 bytes of the key to leanVM. -/
def XMSSPubkey.toLeanVM (key : XMSSPubkey) : LeanXmss.PublicKey :=
  ⟨key.bytes⟩

/-- The signature size agrees with leanVM. -/
theorem XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount :
    XMSS_SIGNATURE_SIZE.toNat = LeanXmss.signatureByteCount := by
  decide

/-- Pass all 2,264 bytes of the signature to leanVM. -/
def XMSSSignature.toLeanVM (signature : XMSSSignature) : LeanXmss.Signature :=
  ⟨signature.cast XMSS_SIGNATURE_SIZE_toNat_eq_signatureByteCount⟩

namespace Internal

open HashSig

/-- Keccak-256 on leanVM's byte strings, with EthLib's unrolled round. -/
def hash (input : Bytes) : Bytes :=
  (Hash.Keccak.keccak256 ⟨input.toArray⟩).toList

/-- The first 20 bytes of Keccak-256 of the parameter, compressed address and value. -/
def th (parameter addr value : Bytes) : Bytes :=
  (hash (parameter ++ addr ++ value)).take valueBytes

/-- The WOTS+C leaf for the 80 digits and chain values at the signature's index. -/
def leaf (parameter : Bytes) (signature : LeanXmss.Signature) (digits : List Nat)
    (_size : digits.length = LeanXmss.chainCount) : Bytes :=
  let e := signature.leafIndex
  -- Pair each chain value with its starting digit. Both lists have 80 entries.
  let ends := signature.chainValues.zipIdx.zipWith (fun (value, i) start =>
    -- Chain i takes steps j from the digit up to, but excluding, w - 1.
    (List.range' start (LeanXmss.chainLength - 1 - start)).foldl
      (fun x j => th parameter (address 0 0 0 e i j) x) value) digits
  -- Hash the chain ends in order at the WOTS public key address.
  th parameter (address 0 0 1 e) ends.flatten

end Internal

/-- Whether the signature verifies at its encoded leaf index.

A rule that restricts the leaf checks it separately. -/
def verify (key : XMSSPubkey) (message : Bytes40) (signature : XMSSSignature) : Bool :=
  let pk := key.toLeanVM
  let sig := signature.toLeanVM
  -- The digest covers the randomizer, key, framed message and big-endian index.
  let input := LeanXmss.digestInput sig.randomizer pk.parameter pk.root (xmssMessageOf message)
    sig.leafIndex
  -- The first 80 two-bit digits, most significant first, must sum to 160.
  let digits := HashSig.base2b (Internal.hash input) 2 LeanXmss.chainCount
  if digits.sum ≠ LeanXmss.targetSum then false
  else
    -- At height z and index i, hash the two children at the tree address.
    let node := fun z i => Internal.th pk.parameter (HashSig.address 0 0 2 0 z i)
    let leaf := Internal.leaf pk.parameter sig digits (by simp [digits, HashSig.base2b])
    -- Fold the leaf with the path in leanVM's order and compare all 20 bytes of the root.
    HashSig.climb node leaf sig.leafIndex sig.path == pk.root

end EthLib.Cryptography.Xmss
