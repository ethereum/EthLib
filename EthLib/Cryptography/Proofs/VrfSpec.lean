module

public import EthLib.Cryptography.Vrf

/-!
# Proofs: the check of a VRF reveal as the loop of the specification

From PQ, the specification checks a reveal with a loop over the heights of the tree.

`is_valid_vrf_proof` states that loop, and `compute_vrf_leaf` its leaf.
-/

@[expose] public section

namespace EthLib.Cryptography.Vrf

open Base Cryptography.Hash.Keccak Cryptography.Merkle

/-- A climb from index `n / 2^k` hashes each sibling at height `k + j` by bit `k + j` of `n`. -/
private theorem climb_vrf (n : Nat) :
    ∀ (siblings : List Bytes40) (level k : Nat) (current : Bytes40),
    (climb (m := Id) (fun _ left right => hashVrfChildren left right)
      { level := level, index := n / 2 ^ k } current siblings).run =
    (siblings.zipIdx k).foldl (fun value entry =>
      if n / 2 ^ entry.2 % 2 = 1 then shake256To40 ⟨entry.1.toArray ++ value.toArray⟩
      else shake256To40 ⟨value.toArray ++ entry.1.toArray⟩) current
  | [], _, _, _ => rfl
  | sibling :: rest, level, k, current => by
    -- The parent of the node at index `n / 2^k` is at index `n / 2^(k + 1)`.
    have up : n / 2 ^ k / 2 = n / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have step := climb_vrf n rest (level + 1) (k + 1)
    rw [← up] at step
    simp only [List.zipIdx_cons]
    refine Eq.trans ?_ (step _)
    -- The node is the right child exactly when bit `k` of `n` is 1.
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with bit | bit <;>
      simp [climb, ordered, Position.isLeft, Position.parent, bit, hashVrfChildren] <;> rfl

/-- The check of a reveal reads it as the loop of the specification does, byte for byte.

It starts from the leaf `H("VRF_LEAF" || proof_0 || LE_8(slot))`, `H` being SHAKE256 to 40 bytes.

At height `h` it hashes `proof_(h+1) || v` when bit `h` of the slot is 1, else `v || proof_(h+1)`.

The reveal passes when the loop ends at the VRF root. -/
theorem isValidVrfProof_eq (vrfRoot : Bytes40) (slot : UInt64) (proof : VRFProof) :
    isValidVrfProof vrfRoot slot proof =
      (((proof.toList.drop 1).zipIdx.foldl (fun value entry =>
          if slot.toNat / 2 ^ entry.2 % 2 = 1 then shake256To40 ⟨entry.1.toArray ++ value.toArray⟩
          else shake256To40 ⟨value.toArray ++ entry.1.toArray⟩)
        (shake256To40 ("VRF_LEAF".toUTF8 ++ ⟨proof[0].toArray⟩ ++
          ⟨(ByteOrder.toLE 8 slot.toNat).toArray⟩))) == vrfRoot) := by
  have climbed := climb_vrf slot.toNat (proof.toList.drop 1) 0 0
  simp only [Nat.pow_zero, Nat.div_one] at climbed
  unfold isValidVrfProof computeVrfLeaf VRF_LEAF_DOMAIN
  exact congrArg (· == vrfRoot) (climbed _)

end EthLib.Cryptography.Vrf
