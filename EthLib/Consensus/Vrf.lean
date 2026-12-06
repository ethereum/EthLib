module

public import EthLib.Base.ByteOrder
public import EthLib.Base.Bytes
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Merkle.Tree

/-!
# `Consensus.Vrf`

From PQ, each validator commits to a Merkle tree of secrets, one leaf per slot, by its VRF root.

A proposer reveals the secret of its slot with the branch of its leaf, in place of a BLS reveal.

Every hash of the tree is Keccak-256, and every index is 8 bytes, little-endian.

[EIP-8530][eip-8530] specifies the change, and these definitions state the tree.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#randao-reveals
-/

@[expose] public section

namespace EthLib.Consensus

open Base

/-- The depth of the tree of a VRF root: `2^31` leaves. -/
def VRF_TREE_DEPTH : UInt64 := 31

/-- The bytes `VRF_LEAF` in ASCII, hashed before the secret of a leaf. -/
def VRF_LEAF_DOMAIN : ByteArray := "VRF_LEAF".toUTF8

/-- A reveal: the secret of a slot, then the branch of its leaf, from the leaf up. -/
abbrev VRFProof := Vector Bytes32 (VRF_TREE_DEPTH.toNat + 1)

/-- The leaf at an index of a tree of secrets, which commits to the secret and to the index.

So two leaves of one tree hash different bytes, even when their secrets are equal. -/
def computeVrfLeaf (secret : Bytes32) (index : UInt64) : Bytes32 :=
  -- `H("VRF_LEAF" || secret || LE_8(index))`, with `H` Keccak-256.
  Cryptography.Hash.Keccak.keccak256
    (VRF_LEAF_DOMAIN ++ ⟨secret.toArray⟩ ++ ⟨(ByteOrder.toLE 8 index.toNat).toArray⟩)

/-- The node of a tree of secrets above two children: the hash of the left one, then the right. -/
def hashVrfChildren (left right : Bytes32) : Bytes32 :=
  -- `H(left || right)`, with `H` Keccak-256.
  Cryptography.Hash.Keccak.keccak256 ⟨left.toArray ++ right.toArray⟩

/-- Whether a reveal opens, under a VRF root, the leaf at the index of a slot.

The leaf commits to the whole slot, and the low 31 bits of the slot choose the path. -/
def isValidVrfProof (vrfRoot : Bytes32) (slot : UInt64) (proof : VRFProof) : Bool :=
  -- The leaf of the secret `proof_0` at index `slot`.
  let leaf := computeVrfLeaf proof[0] slot
  -- For each height `h < 31`, with `H` Keccak-256:
  --
  -- `v = H(proof_(h+1) || v)` if bit `h` of the slot is 1, else `v = H(v || proof_(h+1))`.
  let rebuilt := (Cryptography.Merkle.climb (m := Id)
    (fun _ left right => hashVrfChildren left right) ⟨0, slot.toNat⟩ leaf (proof.toList.drop 1)).run
  -- The reveal is valid when the climb ends at the VRF root.
  rebuilt == vrfRoot

end EthLib.Consensus
