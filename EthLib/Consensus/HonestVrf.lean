module

public import EthLib.Base.Uint64
public import EthLib.Consensus.Types
public import EthLib.Cryptography.Vrf

/-!
# `Consensus.HonestVrf`

From PQ, the tree of secrets that an honest validator derives from a secret 32-byte seed.

The secret of leaf `j` hashes the bytes `VRF_SECRET`, the seed and `j` in 8 bytes, little-endian.

The VRF root is the root of that tree, and the reveal of a slot is its secret with its branch.

[EIP-8530][eip-8530] adds the VRF root and the reveals.

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#randao-reveals
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Vrf

/-- The bytes `VRF_SECRET` in ASCII, hashed before the seed of a secret. -/
def VRF_SECRET_DOMAIN : ByteArray := "VRF_SECRET".toUTF8

/-- The secret at an index of the tree of a seed. -/
def computeVrfSecret (vrfSeed : Bytes32) (index : UInt64) : Bytes32 :=
  -- `H("VRF_SECRET" || seed || LE_8(index))`, with `H` Keccak-256.
  Cryptography.Hash.Keccak.keccak256
    (VRF_SECRET_DOMAIN ++ ⟨vrfSeed.toArray⟩ ++ ⟨(ByteOrder.toLE 8 index.toNat).toArray⟩)

/-- The leaves of the tree of a seed: leaf `j` commits to the secret at `j`.

An index from `2^64` wraps; the root and the reveals read no such leaf. -/
def vrfLeaves (vrfSeed : Bytes32) (j : Nat) : Id Bytes32 :=
  computeVrfLeaf (computeVrfSecret vrfSeed (UInt64.ofNat j)) (UInt64.ofNat j)

/-- The hash of a node of the tree of a seed, the same at every position. -/
def vrfNodeHash (_ : Cryptography.Merkle.Position) (left right : Bytes32) : Id Bytes32 :=
  hashVrfChildren left right

/-- The node at an index, some levels above the leaves of the tree of a seed.

It fails when a leaf below the node has an index of `2^64` or more. -/
def computeVrfNode (vrfSeed : Bytes32) (height index : UInt64) : Except ArithError Bytes32 :=
  -- The leaves below node `i` at height `h` run from `i * 2^h` to `(i + 1) * 2^h - 1`.
  --
  -- A height above 64 fails before its power is computed.
  if height.toNat ≤ 64 ∧ (index.toNat + 1) * 2 ^ height.toNat ≤ 2 ^ 64 then
    -- `X_{0,j} = leaf(secret(j), j)` and `X_{h+1,i} = H(X_{h,2i} || X_{h,2i+1})`.
    .ok (Cryptography.Merkle.node vrfNodeHash (vrfLeaves vrfSeed)
      ⟨height.toNat, index.toNat⟩).run
  else .error .overflow

/-- The VRF root of a seed: the root of its tree, `VRF_TREE_DEPTH` levels above the leaves. -/
def computeVrfRoot (vrfSeed : Bytes32) : Root :=
  (Cryptography.Merkle.root vrfNodeHash (vrfLeaves vrfSeed) VRF_TREE_DEPTH.toNat).run

/-- The reveal of a slot: its secret, then the branch of its leaf in the tree of a seed.

The branch holds the sibling of each ancestor of the leaf, from the leaf up.

The leaf is at the index of the slot. -/
def computeVrfProof (vrfSeed : Bytes32) (slot : Slot) : VRFProof :=
  -- At height `h < 31`, the sibling is node `floor(slot / 2^h) XOR 1`.
  let branch := (Cryptography.Merkle.path vrfNodeHash (vrfLeaves vrfSeed) VRF_TREE_DEPTH.toNat
    slot.toNat).run
  -- The secret of the slot, then the branch.
  (#v[computeVrfSecret vrfSeed slot] ++ branch).cast (Nat.add_comm 1 _)

end EthLib.Consensus
