module

public import EthLib.Cryptography.Proofs.Vrf.SeedRootRandomOracle
public import EthLib.Cryptography.Proofs.Vrf.SeedOutputPermutation

/-!
# Proofs: the root and the outputs of the tree of a seed over a uniform permutation

Each hash is Keccak-256 with a uniform permutation in place of Keccak-f[1600].

With Keccak-f[1600] itself, the root and the outputs are those of key generation.

An event on the root and one on the outputs at distinct indices hold with nearly a product chance.

The seed, the indices and the events are fixed before the permutation is drawn.
-/

@[expose] public section

namespace EthLib.Cryptography.Vrf

open EthLib.Cryptography.Vrf.Constants
open OracleComp ENNReal
open PFunctor.FreeM (isChargeBound_iff_isRollBound_nat)
open EthLib.Cryptography.Indifferentiability (Indifferentiable)
open EthLib.Cryptography.Sponge (spongeIndiffBound)
open EthLib.Cryptography.Hash.Keccak (State RATE_256 blockCount keccakF keccak256With
  keccak256With_keccakF keccak256Cost keccak256_indifferentiable)

-- With the height unfolded, checking a type that holds the root would compute its `2^32` leaves.
attribute [local irreducible] VRF_TREE_HEIGHT

/-- **The root and the outputs of the tree of a seed, over a uniform permutation.**

An event on the root and one on `n` outputs at distinct indices hold with nearly a product chance.

The first factor is the chance of the root event over the permutation.

The second is the chance of the output event for independent uniform values. -/
theorem prEvent_rootOf_seedOutputs_keccak256With_le_add (seed : Seed) (indices : List UInt32)
    (distinct : indices.Nodup) (E : Digest → Prop) (F : List Digest → Prop) :
    Pr{let π ← $ᵗ (Equiv.Perm State)}[E (rootOf (m := Id) (keccak256With fun S => pure (π S))
          fun i => keccak256With (fun S => pure (π S)) (secretInput seed i)).run ∧
        F (indices.map fun i => Id.run (keccak256With (fun S => pure (π S)) (outputInput i
          (Id.run (keccak256With (fun S => pure (π S)) (secretInput seed i))))))] ≤
        Pr{let π ← $ᵗ (Equiv.Perm State)}[E (rootOf (m := Id) (keccak256With fun S => pure (π S))
            fun i => keccak256With (fun S => pure (π S)) (secretInput seed i)).run] *
          Pr{let ys ← indices.mapM fun _ => ($ᵗ Digest)}[F ys] +
        (spongeIndiffBound (2 ^ 1600) (2 ^ 512) (3 * 2 ^ 32 - 1) +
          spongeIndiffBound (2 ^ 1600) (2 ^ 512) (3 * 2 ^ 32 - 1 + 2 * indices.length)) ∧
      Pr{let π ← $ᵗ (Equiv.Perm State)}[E (rootOf (m := Id) (keccak256With fun S => pure (π S))
          fun i => keccak256With (fun S => pure (π S)) (secretInput seed i)).run] *
          Pr{let ys ← indices.mapM fun _ => ($ᵗ Digest)}[F ys] ≤
        Pr{let π ← $ᵗ (Equiv.Perm State)}[E (rootOf (m := Id) (keccak256With fun S => pure (π S))
            fun i => keccak256With (fun S => pure (π S)) (secretInput seed i)).run ∧
          F (indices.map fun i => Id.run (keccak256With (fun S => pure (π S)) (outputInput i
            (Id.run (keccak256With (fun S => pure (π S)) (secretInput seed i))))))] +
        (spongeIndiffBound (2 ^ 1600) (2 ^ 512) (3 * 2 ^ 32 - 1) +
          spongeIndiffBound (2 ^ 1600) (2 ^ 512) (3 * 2 ^ 32 - 1 + 2 * indices.length)) := by
  -- The digests of Keccak-256 are those of the VRF.
  have hind : Indifferentiable (Dg := Digest)
      (fun π msg => Id.run (keccak256With (fun S => pure (π S)) msg)) keccak256Cost
      (spongeIndiffBound (2 ^ 1600) (2 ^ 512)) :=
    keccak256_indifferentiable
  -- A leaf hashes a secret input and a leaf input, and a node a node input, one block each.
  have hleaf : ∀ j, IsQueryBound (leafOf oracleHash (fun i => oracleHash (secretInput seed i)) j)
      2 (fun m n => keccak256Cost m ≤ n) fun m n => n - keccak256Cost m := fun _ => by
    simp [leafOf, oracleHash, keccak256Cost, blockCount, RATE_256]
  have hnode : ∀ q a b, IsQueryBound (nodeWith oracleHash q a b)
      1 (fun m n => keccak256Cost m ≤ n) fun m n => n - keccak256Cost m := fun _ _ _ => by
    simp [nodeWith, oracleHash, keccak256Cost, blockCount, RATE_256]
  -- Such a cost is a charge, so a node at level `l` costs `2^l` leaves and `2^l - 1` nodes.
  have hnodes : ∀ q, IsQueryBound (Merkle.node (nodeWith oracleHash)
      (leafOf oracleHash fun i => oracleHash (secretInput seed i)) q)
      (2 ^ q.level * 2 + (2 ^ q.level - 1) * 1) (fun m n => keccak256Cost m ≤ n)
      fun m n => n - keccak256Cost m := fun q =>
    (isChargeBound_iff_isRollBound_nat _ _ _).1 (Merkle.isChargeBound_node
      (leaves := leafOf oracleHash fun i => oracleHash (secretInput seed i))
      (hash := nodeWith oracleHash) (c := keccak256Cost) (L := 2) (h := 1)
      (fun j => (isChargeBound_iff_isRollBound_nat _ _ _).2 (hleaf j))
      (fun q a b => (isChargeBound_iff_isRollBound_nat _ _ _).2 (hnode q a b)) q)
  -- The root is the node at level 32.
  have hroot : IsQueryBound (rootOf oracleHash fun i => oracleHash (secretInput seed i))
      (3 * 2 ^ 32 - 1) (fun m n => keccak256Cost m ≤ n) fun m n => n - keccak256Cost m := by
    rw [rootOf, Merkle.root, show 3 * 2 ^ 32 - 1 =
      2 ^ (⟨VRF_TREE_HEIGHT, 0⟩ : Merkle.Position).level * 2 +
        (2 ^ (⟨VRF_TREE_HEIGHT, 0⟩ : Merkle.Position).level - 1) * 1 by simp [VRF_TREE_HEIGHT]]
    exact hnodes ⟨VRF_TREE_HEIGHT, 0⟩
  -- A computation of the oracle, then the outputs, costs two more blocks per index.
  have hthen : ∀ (oa : OracleComp HashSpec Digest) (N : ℕ),
      IsQueryBound oa N (fun m n => keccak256Cost m ≤ n) (fun m n => n - keccak256Cost m) →
      IsQueryBound (do
        let r ← oa
        let ys ← indices.mapM fun i => do
          let s ← oracleHash (secretInput seed i)
          oracleHash (outputInput i s)
        return (r, ys)) (N + 2 * indices.length)
        (fun m n => keccak256Cost m ≤ n) fun m n => n - keccak256Cost m := fun _ _ h =>
    isQueryBound_bind (fun m n : ℕ => m + n) (fun _ _ _ _ _ => ⟨by omega, by omega⟩)
      (fun _ _ _ _ _ => ⟨by omega, by omega⟩) h fun _ => by
        simpa only [bind_pure_comp, isQueryBound_map_iff] using
          isQueryBound_seedOutputs seed indices
  -- With each hash answered by `H`, a node of the tree is the node over `H`.
  have hnodeH : ∀ (H : ByteArray → Id Digest) q,
      simulateQ (fun m => pure (H m).run : QueryImpl HashSpec ProbComp) (Merkle.node
        (nodeWith oracleHash) (leafOf oracleHash fun i => oracleHash (secretInput seed i)) q) =
      pure (Merkle.node (nodeWith H) (leafOf H fun i => H (secretInput seed i)) q).run :=
    fun H q => by
      rw [Merkle.simulateQ_node_of_pure (fun m => pure (H m).run : QueryImpl HashSpec ProbComp)
        (nodeWith oracleHash) (leafOf oracleHash fun i => oracleHash (secretInput seed i))
        (fun _ left right => (H (nodeInput left right)).run)
        (fun j => (H (leafInput (H (secretInput seed (UInt32.ofNat j))).run)).run)
        (fun _ _ _ => by simp only [nodeWith, oracleHash, simulateQ_spec_query])
        fun _ => by simp only [leafOf, oracleHash, simulateQ_bind, simulateQ_spec_query, pure_bind]]
      rfl
  -- So the root is the root over `H`, and the outputs after it are the outputs over `H`.
  have hRH : ∀ H : ByteArray → Id Digest,
      simulateQ (fun m => pure (H m).run : QueryImpl HashSpec ProbComp)
        (rootOf oracleHash fun i => oracleHash (secretInput seed i)) =
      pure (rootOf (m := Id) H fun i => H (secretInput seed i)).run := fun H => by
    rw [rootOf, rootOf, Merkle.root, Merkle.root]
    exact hnodeH H ⟨VRF_TREE_HEIGHT, 0⟩
  have hRYH : ∀ H : ByteArray → Id Digest,
      simulateQ (fun m => pure (H m).run : QueryImpl HashSpec ProbComp) (do
        let r ← rootOf oracleHash fun i => oracleHash (secretInput seed i)
        let ys ← indices.mapM fun i => do
          let s ← oracleHash (secretInput seed i)
          oracleHash (outputInput i s)
        return (r, ys)) =
      pure ((rootOf (m := Id) H fun i => H (secretInput seed i)).run,
        indices.map fun i => (H (outputInput i (H (secretInput seed i)).run)).run) := fun H => by
    rw [simulateQ_bind, hRH, pure_bind]
    simp only [simulateQ_map, simulateQ_bind, simulateQ_list_mapM, oracleHash, simulateQ_spec_query,
      List.mapM_pure, map_pure, bind_pure_comp]
  -- Over a fixed permutation, `H` is Keccak-256 with that permutation.
  have hR : ∀ π : Equiv.Perm State,
      simulateQ (fun m => pure (Id.run (keccak256With (fun S => pure (π S)) m)) :
        QueryImpl HashSpec ProbComp) (rootOf oracleHash fun i => oracleHash (secretInput seed i)) =
      pure (rootOf (m := Id) (keccak256With fun S => pure (π S))
        fun i => keccak256With (fun S => pure (π S)) (secretInput seed i)).run :=
    fun π => hRH (keccak256With fun S => pure (π S))
  have hRY : ∀ π : Equiv.Perm State,
      simulateQ (fun m => pure (Id.run (keccak256With (fun S => pure (π S)) m)) :
        QueryImpl HashSpec ProbComp) (do
          let r ← rootOf oracleHash fun i => oracleHash (secretInput seed i)
          let ys ← indices.mapM fun i => do
            let s ← oracleHash (secretInput seed i)
            oracleHash (outputInput i s)
          return (r, ys)) =
      pure (((rootOf (m := Id) (keccak256With fun S => pure (π S))
          fun i => keccak256With (fun S => pure (π S)) (secretInput seed i)).run,
        indices.map fun i => Id.run (keccak256With (fun S => pure (π S)) (outputInput i
          (Id.run (keccak256With (fun S => pure (π S)) (secretInput seed i)))))) :
            Digest × List Digest) :=
    fun π => hRYH (keccak256With fun S => pure (π S))
  obtain ⟨hle, hge⟩ := hind.prEvent_le_add (hthen _ _ hroot) fun z => E z.1 ∧ F z.2
  obtain ⟨hleR, hgeR⟩ := hind.prEvent_le_add hroot E
  -- With a random oracle from the empty cache, the outputs are independent of the root.
  rw [prEvent_rootOf_seedOutputs_and seed indices distinct E F] at hle hge
  simp only [hR, hRY] at hle hge hleR hgeR
  simp only [map_pure, bind_pure_comp] at hle hge hleR hgeR
  -- The chance for uniform values is at most 1, so the bound on the root passes through it.
  have chain : ∀ {a b c d e f : ℝ≥0∞}, d ≤ 1 → a ≤ c * d + e → c ≤ b + f →
      a ≤ b * d + (f + e) := by
    intro a b c d e f hd h1 h2
    calc a ≤ c * d + e := h1
      _ ≤ (b + f) * d + e := add_le_add (mul_le_mul_of_nonneg_right h2 zero_le) le_rfl
      _ = b * d + f * d + e := by rw [add_mul]
      _ ≤ b * d + f + e := add_le_add (add_le_add le_rfl (mul_le_of_le_one_right' hd)) le_rfl
      _ = b * d + (f + e) := add_assoc _ _ _
  have chain' : ∀ {a b c d e f : ℝ≥0∞}, d ≤ 1 → c * d ≤ a + e → b ≤ c + f →
      b * d ≤ a + (f + e) := by
    intro a b c d e f hd h1 h2
    calc b * d ≤ (c + f) * d := mul_le_mul_of_nonneg_right h2 zero_le
      _ = c * d + f * d := add_mul _ _ _
      _ ≤ a + e + f := add_le_add h1 (mul_le_of_le_one_right' hd)
      _ = a + (f + e) := by rw [add_assoc, add_comm e f]
  exact ⟨chain (prEvent_le_one _) hle hgeR, chain' (prEvent_le_one _) hge hleR⟩

/-- Over Keccak-f[1600] itself, the root over the permutation is the root of key generation. -/
theorem rootOf_keccak256With_keccakF (seed : Seed) :
    (rootOf (m := Id) (keccak256With fun S => pure (keccakF S))
      fun i => keccak256With (fun S => pure (keccakF S)) (secretInput seed i)).run =
      keyGen seed := by
  -- Over Keccak-f[1600], the sponge is Keccak-256, the hash of the specification.
  have hhash : (keccak256With (m := Id) fun S => pure (keccakF S)) =
      fun x => (pure (hash x) : Id Digest) :=
    funext keccak256With_keccakF
  rw [hhash]
  exact rootOf_secret seed

end EthLib.Cryptography.Vrf
