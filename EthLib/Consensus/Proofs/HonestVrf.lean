module

public import EthLib.Consensus.HonestVrf
public import EthLib.Cryptography.Proofs.Merkle.Completeness

/-!
# Proofs: the reveals of an honest validator

From PQ, the reveal of a slot by an honest validator opens the leaf of the slot under its VRF root.

This needs the slot in the tree, below `2^31`.

A later slot has a leaf that commits to the whole slot, which no leaf of the tree does.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Merkle Cryptography.Vrf

/-- The leaf at the index of a slot is the leaf of the secret of the slot, at the slot. -/
private theorem vrfLeaves_toNat (vrfSeed : Bytes32) (slot : Slot) :
    (vrfLeaves vrfSeed slot.toNat).run = computeVrfLeaf (computeVrfSecret vrfSeed slot) slot := by
  simp only [vrfLeaves, UInt64.ofNat_toNat]
  rfl

/-- The node below the bound has a value: the node of the tree at its position. -/
theorem computeVrfNode_of_le {vrfSeed : Bytes32} {height index : UInt64}
    (fits : (index.toNat + 1) * 2 ^ height.toNat ≤ 2 ^ 64) :
    computeVrfNode vrfSeed height index =
      .ok (node vrfNodeHash (vrfLeaves vrfSeed) ⟨height.toNat, index.toNat⟩).run := by
  -- The bound keeps the height at most 64.
  have low : height.toNat ≤ 64 := by
    have power : 2 ^ height.toNat ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) fits
    exact (Nat.pow_le_pow_iff_right (by decide)).mp power
  simp [computeVrfNode, low, fits]

/-- The root of a seed is its node at the top height and index zero. -/
theorem computeVrfNode_root (vrfSeed : Bytes32) :
    computeVrfNode vrfSeed VRF_TREE_DEPTH 0 = .ok (computeVrfRoot vrfSeed) :=
  computeVrfNode_of_le (by decide)

/-- Entry 0 of the reveal of a slot is the secret of the slot. -/
theorem computeVrfProof_zero (vrfSeed : Bytes32) (slot : Slot) :
    (computeVrfProof vrfSeed slot)[0] = computeVrfSecret vrfSeed slot := by
  simp [computeVrfProof]

/-- An honest reveal of a slot in the tree is valid under the VRF root of its seed. -/
theorem isValidVrfProof_computeVrfProof (vrfSeed : Bytes32) {slot : Slot}
    (inTree : slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat) :
    isValidVrfProof (computeVrfRoot vrfSeed) slot (computeVrfProof vrfSeed slot) = true := by
  -- The reveal holds the secret of the slot, then the path of its leaf.
  have secret := computeVrfProof_zero vrfSeed slot
  have branch : (computeVrfProof vrfSeed slot).toList.drop 1 =
      (path vrfNodeHash (vrfLeaves vrfSeed) VRF_TREE_DEPTH.toNat slot.toNat).run.toList := by
    simp [computeVrfProof, Vector.toList_cast, Vector.toList_append]
  -- Climbing from the leaf with its path reaches its ancestor at the top, the root.
  have climbed := climb_path vrfNodeHash (vrfLeaves vrfSeed) VRF_TREE_DEPTH.toNat slot.toNat
  rw [vrfLeaves_toNat, Nat.div_eq_of_lt inTree] at climbed
  unfold isValidVrfProof
  rw [secret, branch]
  exact beq_iff_eq.mpr climbed

/-- A node at height 0 is the leaf of the secret at its index. -/
theorem computeVrfNode_zero (vrfSeed : Bytes32) (index : UInt64) :
    computeVrfNode vrfSeed 0 index =
      .ok (computeVrfLeaf (computeVrfSecret vrfSeed index) index) := by
  rw [computeVrfNode_of_le (by have := index.toNat_lt; simp only [UInt64.toNat_zero]; omega)]
  simp only [UInt64.toNat_zero, node_zero, vrfLeaves, UInt64.ofNat_toNat]
  rfl

/-- A node above height 0 hashes its children at twice its index and the next index.

This needs every leaf below the node under `2^64`. -/
theorem computeVrfNode_succ {vrfSeed : Bytes32} {height index : UInt64} {left right : Bytes32}
    (fits : (index.toNat + 1) * 2 ^ (height.toNat + 1) ≤ 2 ^ 64)
    (leftOk : computeVrfNode vrfSeed height (2 * index) = .ok left)
    (rightOk : computeVrfNode vrfSeed height (2 * index + 1) = .ok right) :
    computeVrfNode vrfSeed (height + 1) index = .ok (hashVrfChildren left right) := by
  -- Every index and height stays below `2^64`, so none wraps.
  have power : 2 ≤ 2 ^ (height.toNat + 1) := Nat.le_self_pow (by omega) 2
  have small : 2 * index.toNat + 1 < 2 ^ 64 := by
    have := Nat.mul_le_mul_left (index.toNat + 1) power
    omega
  have heightSmall : height.toNat + 1 < 2 ^ 64 := by
    have grows : height.toNat + 1 < 2 ^ (height.toNat + 1) := Nat.lt_two_pow_self
    have scaled : 2 ^ (height.toNat + 1) ≤ (index.toNat + 1) * 2 ^ (height.toNat + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have double : (2 * index).toNat = 2 * index.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by simp; omega)]
    rfl
  have doubleNext : (2 * index + 1).toNat = 2 * index.toNat + 1 := by
    rw [UInt64.toNat_add, double, Nat.mod_eq_of_lt (by simp; omega)]
    rfl
  have next : (height + 1).toNat = height.toNat + 1 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]
    rfl
  have childFits : ∀ child, child ≤ 2 * index.toNat + 1 →
      (child + 1) * 2 ^ height.toNat ≤ 2 ^ 64 := fun child le => by
    rw [Nat.pow_succ] at fits
    calc (child + 1) * 2 ^ height.toNat ≤ (2 * index.toNat + 2) * 2 ^ height.toNat :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (index.toNat + 1) * (2 ^ height.toNat * 2) := by
          rw [Nat.mul_comm (2 ^ height.toNat) 2, ← Nat.mul_assoc]
          congr 1
          omega
      _ ≤ 2 ^ 64 := fits
  rw [computeVrfNode_of_le (by rw [double]; exact childFits _ (by omega)), double,
    Except.ok.injEq] at leftOk
  rw [computeVrfNode_of_le (by rw [doubleNext]; exact childFits _ (Nat.le_refl _)), doubleNext,
    Except.ok.injEq] at rightOk
  rw [computeVrfNode_of_le (by rw [next]; exact fits), next, node_succ_run, leftOk, rightOk]
  rfl

/-- Entry `h + 1` of the reveal of a slot is the sibling of the ancestor of its leaf at height `h`.

That node has index `floor(slot / 2^h) XOR 1`, and it has a value, for every slot. -/
theorem computeVrfNode_branch (vrfSeed : Bytes32) (slot : Slot) (h : Fin VRF_TREE_DEPTH.toNat) :
    computeVrfNode vrfSeed (UInt64.ofNat h) (UInt64.ofNat ((slot.toNat / 2 ^ h.val) ^^^ 1)) =
      .ok (computeVrfProof vrfSeed slot)[h.val + 1] := by
  have depth : VRF_TREE_DEPTH.toNat = 31 := rfl
  obtain ⟨h, below⟩ := h
  rw [depth] at below
  -- The quotient of the slot by `2^h` is below `2^(64 - h)`, an even number.
  have quotient : slot.toNat / 2 ^ h < 2 ^ (64 - h) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h), ← Nat.pow_add, show 64 - h + h = 64 by omega]
    exact slot.toNat_lt
  have even : 2 ^ (64 - h) = 2 * 2 ^ (63 - h) := by
    rw [← Nat.pow_succ']
    congr 1
    omega
  -- So its sibling and the next index stay at most `2^(64 - h)`, and the leaves below `2^64`.
  have flipped : ((slot.toNat / 2 ^ h) ^^^ 1) + 1 ≤ 2 ^ (64 - h) := by
    rcases Nat.mod_two_eq_zero_or_one (slot.toNat / 2 ^ h) with parity | parity
    · rw [xor_one_of_even parity]
      omega
    · have positive : 1 ≤ slot.toNat / 2 ^ h :=
        Nat.pos_of_ne_zero fun zero => by rw [zero] at parity; simp at parity
      rw [xor_one_of_odd parity, Nat.sub_add_cancel positive]
      exact Nat.le_of_lt quotient
  have heightNat : (UInt64.ofNat h).toNat = h :=
    UInt64.toNat_ofNat_of_lt (by show h < 2 ^ 64; omega)
  have indexNat : (UInt64.ofNat ((slot.toNat / 2 ^ h) ^^^ 1)).toNat = (slot.toNat / 2 ^ h) ^^^ 1 :=
    UInt64.toNat_ofNat_of_lt (by
      have : 2 ^ (64 - h) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      show _ < 2 ^ 64
      omega)
  have fits : ((UInt64.ofNat ((slot.toNat / 2 ^ h) ^^^ 1)).toNat + 1) *
      2 ^ (UInt64.ofNat h).toNat ≤ 2 ^ 64 := by
    rw [heightNat, indexNat]
    calc (((slot.toNat / 2 ^ h) ^^^ 1) + 1) * 2 ^ h ≤ 2 ^ (64 - h) * 2 ^ h :=
          Nat.mul_le_mul_right _ flipped
      _ = 2 ^ 64 := by rw [← Nat.pow_add, show 64 - h + h = 64 by omega]
  rw [computeVrfNode_of_le fits, heightNat, indexNat]
  -- The branch lists the sibling of each ancestor of the leaf, one per height.
  have listed :=
    ofFn_take_siblings vrfNodeHash (vrfLeaves vrfSeed) ⟨0, slot.toNat⟩ 31 31 (Nat.le_refl 31)
  rw [List.take_of_length_le (by simp)] at listed
  have entry : (computeVrfProof vrfSeed slot)[h + 1] =
      (path vrfNodeHash (vrfLeaves vrfSeed) 31 slot.toNat).run[h] := by
    simp [computeVrfProof, Vector.getElem_cast]
    rfl
  rw [entry, ← Vector.getElem_toList (by simpa using below)]
  simp only [path, ← listed, List.getElem_ofFn, Position.ancestor_mk_zero, Position.sibling_mk]

end EthLib.Consensus
