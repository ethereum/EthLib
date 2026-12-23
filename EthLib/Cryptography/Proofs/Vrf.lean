module

public import EthLib.Cryptography.Proofs.Merkle.Binding.Collision
public import EthLib.Cryptography.Vrf
import EthLib.Base.Proofs.ByteOrder
import EthLib.Base.Proofs.Bytes

/-!
# Proofs: leaf and reveal binding for the post-quantum RANDAO VRF

Each leaf hashes an 8-byte ASCII prefix, a 40-byte secret and an 8-byte little-endian slot index.

Distinct secret-and-index pairs give distinct 56-byte inputs, so equal leaves expose a collision.

Distinct child pairs give distinct 80-byte inputs, so equal parent nodes expose a collision.

Two reveals valid under one root and slot are equal, or expose a leaf or node collision.

The check of a reveal is the loop of the [PQ beacon chain][pq-check], byte for byte.

Source: [EIP-8530][eip-8530].

[eip-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#randao-reveals
[pq-check]: https://github.com/ethereum/consensus-specs/blob/4aa9b2e5dcb4062f6314ec48a780c80ff5673287/specs/_features/pq/beacon-chain.md#new-is_valid_vrf_proof
-/

@[expose] public section

namespace EthLib.Cryptography.Vrf

open Base
open Cryptography.Hash

/-! ## Leaf and node preimage injectivity -/

/-- The 56-byte leaf input determines both the 40-byte secret and the 64-bit index. -/
private theorem leaf_input_injective {s1 s2 : Bytes40} {i1 i2 : UInt64}
    (h : VRF_LEAF_DOMAIN ++ ⟨s1.toArray⟩ ++ ⟨(ByteOrder.toLE 8 i1.toNat).toArray⟩ =
      VRF_LEAF_DOMAIN ++ ⟨s2.toArray⟩ ++ ⟨(ByteOrder.toLE 8 i2.toNat).toArray⟩) :
    s1 = s2 ∧ i1 = i2 := by
  have hsizePrefix :
      (VRF_LEAF_DOMAIN ++ ⟨s1.toArray⟩).size = (VRF_LEAF_DOMAIN ++ ⟨s2.toArray⟩).size := by
    simp [ByteArray.size_append]
  have hprefix := ByteArray.append_inj_left h hsizePrefix
  rw [hprefix, ByteArray.append_right_inj] at h
  rw [ByteArray.append_right_inj] at hprefix
  have hs : s1 = s2 := Vector.toArray_inj.mp (congrArg ByteArray.data hprefix)
  have hleVec : ByteOrder.toLE 8 i1.toNat = ByteOrder.toLE 8 i2.toNat :=
    Vector.toArray_inj.mp (congrArg ByteArray.data h)
  have hi1 : i1.toNat < 256 ^ 8 := by
    simpa using i1.toNat_lt
  have hi2 : i2.toNat < 256 ^ 8 := by
    simpa using i2.toNat_lt
  have hiNat : i1.toNat = i2.toNat := ByteOrder.toLE_inj hi1 hi2 hleVec
  exact ⟨hs, UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hiNat)⟩

/-- Equal VRF leaves come from one secret and one index, or collide in SHAKE256. -/
theorem computeVrfLeaf_eq_or_collision {s1 s2 : Bytes40} {i1 i2 : UInt64}
    -- The two leaves are equal.
    (h : computeVrfLeaf s1 i1 = computeVrfLeaf s2 i2) :
    -- The secrets and the indices are equal.
    (s1 = s2 ∧ i1 = i2) ∨
      -- Or the two leaf inputs differ, and SHAKE256 at 40 bytes maps them to one output.
      (VRF_LEAF_DOMAIN ++ ⟨s1.toArray⟩ ++ ⟨(ByteOrder.toLE 8 i1.toNat).toArray⟩ ≠
          VRF_LEAF_DOMAIN ++ ⟨s2.toArray⟩ ++ ⟨(ByteOrder.toLE 8 i2.toNat).toArray⟩ ∧
        Keccak.shake256To40
            (VRF_LEAF_DOMAIN ++ ⟨s1.toArray⟩ ++ ⟨(ByteOrder.toLE 8 i1.toNat).toArray⟩) =
          Keccak.shake256To40
            (VRF_LEAF_DOMAIN ++ ⟨s2.toArray⟩ ++ ⟨(ByteOrder.toLE 8 i2.toNat).toArray⟩)) := by
  by_cases hin :
      VRF_LEAF_DOMAIN ++ ⟨s1.toArray⟩ ++ ⟨(ByteOrder.toLE 8 i1.toNat).toArray⟩ =
        VRF_LEAF_DOMAIN ++ ⟨s2.toArray⟩ ++ ⟨(ByteOrder.toLE 8 i2.toNat).toArray⟩
  · exact .inl (leaf_input_injective hin)
  · exact .inr ⟨hin, h⟩

/-- Equal VRF parent nodes come from one pair of children, or collide in SHAKE256. -/
theorem hashVrfChildren_eq_or_collision {l1 r1 l2 r2 : Bytes40}
    (h : hashVrfChildren l1 r1 = hashVrfChildren l2 r2) :
    (l1 = l2 ∧ r1 = r2) ∨
      ((⟨l1.toArray ++ r1.toArray⟩ : ByteArray) ≠ ⟨l2.toArray ++ r2.toArray⟩ ∧
        Keccak.shake256To40 ⟨l1.toArray ++ r1.toArray⟩ =
          Keccak.shake256To40 ⟨l2.toArray ++ r2.toArray⟩) := by
  by_cases hin : (⟨l1.toArray ++ r1.toArray⟩ : ByteArray) = ⟨l2.toArray ++ r2.toArray⟩
  · have happ : (⟨l1.toArray⟩ : ByteArray) ++ ⟨r1.toArray⟩ = ⟨l2.toArray⟩ ++ ⟨r2.toArray⟩ := by
      apply ByteArray.ext
      simpa only [ByteArray.data_append] using congrArg ByteArray.data hin
    have hl := ByteArray.append_inj_left happ (by simp)
    rw [hl, ByteArray.append_right_inj] at happ
    exact .inl ⟨Vector.toArray_inj.mp (congrArg ByteArray.data hl),
      Vector.toArray_inj.mp (congrArg ByteArray.data happ)⟩
  · exact .inr ⟨hin, h⟩

/-! ## Reveal binding -/

/-- A VRF reveal is determined by its revealed secret and its 32 sibling entries. -/
private theorem vrfProof_ext {p q : VRFProof} (h0 : p[0] = q[0])
    (htail : p.toList.drop 1 = q.toList.drop 1) : p = q := by
  apply Vector.toList_inj.mp
  have hcons : ∀ r : VRFProof, r.toList = r[0] :: r.toList.drop 1 := fun r => by
    cases hl : r.toList with
    | nil =>
      have hlen : r.toList.length = 0 := by
        rw [hl]
        rfl
      rw [r.length_toList] at hlen
      cases hlen
    | cons x xs =>
      have hfirst : r.toList[0]? = some x := by
        rw [hl]
        rfl
      simp only [Vector.getElem?_toList, show (0 : Nat) < VRF_TREE_DEPTH.toNat + 1 by decide,
        getElem?_pos, Option.some.injEq] at hfirst
      simp [hfirst]
  rw [hcons p, hcons q, h0, htail]

/-- Two VRF reveals valid under one root and one slot are equal, or expose a collision.

The collision is on two 56-byte leaf inputs, or on two 80-byte node inputs on the path to the root.

The search over the two branches finds the node collision. -/
theorem isValidVrfProof_eq_or_collision {vrfRoot : Bytes40} {slot : UInt64} {p q : VRFProof}
    -- The reveal `p` is valid under the root at the slot.
    (hp : isValidVrfProof vrfRoot slot p = true)
    -- The reveal `q` is valid under the same root at the same slot.
    (hq : isValidVrfProof vrfRoot slot q = true) :
    -- The two reveals are equal.
    p = q ∨
      -- Or their secrets differ and their leaf inputs collide in SHAKE256 at 40 bytes.
      (p[0] ≠ q[0] ∧
        VRF_LEAF_DOMAIN ++ ⟨p[0].toArray⟩ ++ ⟨(ByteOrder.toLE 8 slot.toNat).toArray⟩ ≠
          VRF_LEAF_DOMAIN ++ ⟨q[0].toArray⟩ ++ ⟨(ByteOrder.toLE 8 slot.toNat).toArray⟩ ∧
        Keccak.shake256To40
            (VRF_LEAF_DOMAIN ++ ⟨p[0].toArray⟩ ++ ⟨(ByteOrder.toLE 8 slot.toNat).toArray⟩) =
          Keccak.shake256To40
            (VRF_LEAF_DOMAIN ++ ⟨q[0].toArray⟩ ++ ⟨(ByteOrder.toLE 8 slot.toNat).toArray⟩)) ∨
      -- Or the search finds two different node inputs on the paths with one output.
      ∃ c, Merkle.findCollision (m := Id) (fun _ left right => hashVrfChildren left right)
          ⟨0, slot.toNat⟩ (computeVrfLeaf p[0] slot) (computeVrfLeaf q[0] slot)
          (p.toList.drop 1) (q.toList.drop 1) = some c ∧
        (⟨c.x.1.toArray ++ c.x.2.toArray⟩ : ByteArray) ≠ ⟨c.y.1.toArray ++ c.y.2.toArray⟩ ∧
        Keccak.shake256To40 ⟨c.x.1.toArray ++ c.x.2.toArray⟩ =
          Keccak.shake256To40 ⟨c.y.1.toArray ++ c.y.2.toArray⟩ := by
  unfold isValidVrfProof at hp hq
  have hclimb := (beq_iff_eq.mp hp).trans (beq_iff_eq.mp hq).symm
  have hbind := Merkle.climb_binding (fun _ left right => (hashVrfChildren left right : Id Bytes40))
    (p.toList.drop 1) (q.toList.drop 1) ⟨0, slot.toNat⟩
    (computeVrfLeaf p[0] slot) (computeVrfLeaf q[0] slot) (by simp) hclimb
  rcases hbind with ⟨hleaf, hsib⟩ | hsome
  · by_cases h0 : p[0] = q[0]
    · exact .inl (vrfProof_ext h0 hsib)
    · rcases computeVrfLeaf_eq_or_collision hleaf with ⟨heq, -⟩ | hcol
      · exact absurd heq h0
      · exact .inr (.inl ⟨h0, hcol⟩)
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hne, hhash⟩ := (Merkle.findCollision_valid _ _ _ _ _ _ c hc).1
    -- Distinct child pairs with one parent are distinct 80-byte inputs with one SHAKE256 hash.
    rcases hashVrfChildren_eq_or_collision hhash with ⟨h1, h2⟩ | hcol
    · exact absurd (Prod.ext h1 h2) hne
    · exact .inr (.inr ⟨c, hc, hcol⟩)

/-! ## The check as the loop of the specification -/

/-- A climb from index `n / 2^k` puts its `j`-th sibling on the left exactly when bit `k + j`
of `n` is 1. -/
private theorem climb_hashVrfChildren_eq_foldl (n : Nat) :
    ∀ (siblings : List Bytes40) (level k : Nat) (current : Bytes40),
    (Merkle.climb (m := Id) (fun _ left right => hashVrfChildren left right)
      { level := level, index := n / 2 ^ k } current siblings).run =
    (siblings.zipIdx k).foldl (fun value entry =>
      if n / 2 ^ entry.2 % 2 = 1 then Keccak.shake256To40 ⟨entry.1.toArray ++ value.toArray⟩
      else Keccak.shake256To40 ⟨value.toArray ++ entry.1.toArray⟩) current
  | [], _, _, _ => rfl
  | sibling :: rest, level, k, current => by
    -- The parent of the node at index `n / 2^k` is at index `n / 2^(k + 1)`.
    have up : n / 2 ^ k / 2 = n / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have step := climb_hashVrfChildren_eq_foldl n rest (level + 1) (k + 1)
    rw [← up] at step
    simp only [List.zipIdx_cons]
    refine Eq.trans ?_ (step _)
    -- The node is the right child exactly when bit `k` of `n` is 1.
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with bit | bit <;>
      simp [Merkle.climb, Merkle.ordered, Merkle.Position.isLeft, Merkle.Position.parent, bit,
        hashVrfChildren] <;> rfl

/-- The check of a reveal is the loop of the specification, byte for byte.

It starts from the leaf `H("VRF_LEAF" || proof_0 || LE_8(slot))`, `H` being SHAKE256 to 40 bytes.

At height `h`, with `v` the running value, it hashes `proof_(h+1) || v` when bit `h` of the slot
is 1.

Otherwise it hashes `v || proof_(h+1)`.

The reveal passes when the loop ends at the VRF root.

The specification reads that root from the validator; here it is an argument. -/
theorem isValidVrfProof_eq_foldl (vrfRoot : Bytes40) (slot : UInt64) (proof : VRFProof) :
    isValidVrfProof vrfRoot slot proof =
      (((proof.toList.drop 1).zipIdx.foldl (fun value entry =>
          if slot.toNat / 2 ^ entry.2 % 2 = 1 then
            Keccak.shake256To40 ⟨entry.1.toArray ++ value.toArray⟩
          else Keccak.shake256To40 ⟨value.toArray ++ entry.1.toArray⟩)
        (Keccak.shake256To40 ("VRF_LEAF".toUTF8 ++ ⟨proof[0].toArray⟩ ++
          ⟨(ByteOrder.toLE 8 slot.toNat).toArray⟩))) == vrfRoot) := by
  have climbed := climb_hashVrfChildren_eq_foldl slot.toNat (proof.toList.drop 1) 0 0
  simp only [Nat.pow_zero, Nat.div_one] at climbed
  unfold isValidVrfProof computeVrfLeaf VRF_LEAF_DOMAIN
  exact congrArg (· == vrfRoot) (climbed _)

end EthLib.Cryptography.Vrf
