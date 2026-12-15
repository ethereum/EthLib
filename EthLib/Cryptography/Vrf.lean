module

public import EthLib.Base.ByteOrder
public import EthLib.Base.Bytes
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Hash.Keccak.Shake
public import EthLib.Cryptography.Merkle.Tree

/-!
# `Cryptography.Vrf`

A Merkle tree of secrets, one leaf per slot, commits to its secrets by its root, a VRF root.

A reveal is the secret of a slot with the branch of its leaf.

Every value of the tree is 36 bytes, every hash is the first 36 bytes of SHAKE256.

Every index is 8 bytes, little-endian.

[EIP-8530][eip-8530] specifies the tree, whose reveals replace the BLS reveals of the beacon chain.

leanVM's [leanVRF][leanvrf] fixes its depth, its hash and the size of its values.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#randao-reveals
[leanvrf]: https://github.com/leanEthereum/leanVM/blob/ae8153db6b1d4e1baa47e4921bbf64352d99e7f0/doc/lean_vrf/main.tex
-/

@[expose] public section

namespace EthLib.Cryptography.Vrf

open Base

/-- The depth of the tree of a VRF root: `2^32` leaves. -/
def VRF_TREE_DEPTH : UInt64 := 32

/-- The bytes `VRF_LEAF` in ASCII, hashed before the secret of a leaf. -/
def VRF_LEAF_DOMAIN : ByteArray := "VRF_LEAF".toUTF8

/-- The root of a tree of secrets, which a validator commits to. -/
abbrev VRFRoot := Bytes36

/-- A reveal: the secret of a slot, then the branch of its leaf, from the leaf up. -/
abbrev VRFProof := Vector Bytes36 (VRF_TREE_DEPTH.toNat + 1)

/-- The leaf at an index of a tree of secrets, which commits to the secret and to the index.

So two leaves of one tree hash different bytes, even when their secrets are equal. -/
def computeVrfLeaf (secret : Bytes36) (index : UInt64) : Bytes36 :=
  -- `H("VRF_LEAF" || secret || LE_8(index))`, with `H` the first 36 bytes of SHAKE256.
  Cryptography.Hash.Keccak.shake256To36
    (VRF_LEAF_DOMAIN ++ ⟨secret.toArray⟩ ++ ⟨(ByteOrder.toLE 8 index.toNat).toArray⟩)

/-- The node of a tree of secrets above two children: the hash of the left one, then the right. -/
def hashVrfChildren (left right : Bytes36) : Bytes36 :=
  -- `H(left || right)`, with `H` the first 36 bytes of SHAKE256.
  Cryptography.Hash.Keccak.shake256To36 ⟨left.toArray ++ right.toArray⟩

/-- Whether a reveal opens, under a VRF root, the leaf at the index of a slot.

The leaf commits to the whole slot, and the low 32 bits of the slot choose the path. -/
def isValidVrfProof (vrfRoot : VRFRoot) (slot : UInt64) (proof : VRFProof) : Bool :=
  -- The leaf of the secret `proof_0` at index `slot`.
  let leaf := computeVrfLeaf proof[0] slot
  -- For each height `h < 32`, with `H` the first 36 bytes of SHAKE256:
  --
  -- `v = H(proof_(h+1) || v)` if bit `h` of the slot is 1, else `v = H(v || proof_(h+1))`.
  let rebuilt := (Cryptography.Merkle.climb (m := Id)
    (fun _ left right => hashVrfChildren left right) ⟨0, slot.toNat⟩ leaf (proof.toList.drop 1)).run
  -- The reveal is valid when the climb ends at the VRF root.
  rebuilt == vrfRoot

end EthLib.Cryptography.Vrf
