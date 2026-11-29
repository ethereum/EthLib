module

public import EthLib.Cryptography.Proofs.Vrf.SeedOutputRandomOracle
public import EthLib.Cryptography.Proofs.Hash.Keccak.Sponge

/-!
# Proofs: the outputs of the tree of a seed over a uniform permutation

Each hash is Keccak-256 with a uniform permutation in place of Keccak-f[1600].

Each secret is hashed from the seed with the same permutation as the outputs.

With Keccak-f[1600] itself, the hashes are the secrets and the outputs of key generation.

An event on the outputs at distinct indices has nearly its chance for independent uniform values.

The seed, the indices and the event are fixed before the permutation is drawn.
-/

@[expose] public section

namespace EthLib.Cryptography.Vrf

open OracleComp
open EthLib.Cryptography.Indifferentiability (Indifferentiable isQueryBound_listMapM)
open EthLib.Cryptography.Sponge (spongeIndiffBound)
open EthLib.Cryptography.Hash.Keccak (State RATE_256 blockCount keccak256With keccak256Cost
  keccak256_indifferentiable)

/-- Computing the outputs of the tree of a seed costs two blocks of Keccak-256 per index. -/
theorem isQueryBound_seedOutputs (seed : Seed) (indices : List UInt32) :
    IsQueryBound (indices.mapM fun i => do
        let s ← oracleHash (secretInput seed i)
        oracleHash (outputInput i s))
      (2 * indices.length) (fun m n => keccak256Cost m ≤ n) fun m n => n - keccak256Cost m := by
  -- A secret input and an output input have 49 bytes each, so each index costs two blocks.
  have hcost := isQueryBound_listMapM (hashCost := keccak256Cost) indices
    (fun i => do
      let s ← oracleHash (secretInput seed i)
      oracleHash (outputInput i s)) (fun _ => 2) fun _ _ => by
      simp [oracleHash, keccak256Cost, blockCount, RATE_256]
  rwa [show (indices.map fun _ => 2).sum = 2 * indices.length by simp [Nat.mul_comm]] at hcost

/-- **The outputs of the tree of a seed at `n` distinct indices, over a uniform permutation.**

An event on them holds with its chance for `n` independent uniform values, up to `ε`.

Here `ε = 2 n (2 n - 1) / 2^1601 + (4 n^2 + 2 n) / 2^512`, the bound for two blocks per index.

There are at most `2^32` distinct indices, so `ε` is below `2^-445`. -/
theorem prEvent_seedOutputs_keccak256With_le_add (seed : Seed) (indices : List UInt32)
    (distinct : indices.Nodup) (P : List Digest → Prop) :
    Pr{let π ← $ᵗ (Equiv.Perm State)}[P (indices.map fun i =>
        Id.run (keccak256With (fun S => pure (π S)) (outputInput i
          (Id.run (keccak256With (fun S => pure (π S)) (secretInput seed i))))))] ≤
        Pr{let ys ← indices.mapM fun _ => ($ᵗ Digest)}[P ys] +
          spongeIndiffBound (2 ^ 1600) (2 ^ 512) (2 * indices.length) ∧
      Pr{let ys ← indices.mapM fun _ => ($ᵗ Digest)}[P ys] ≤
        Pr{let π ← $ᵗ (Equiv.Perm State)}[P (indices.map fun i =>
          Id.run (keccak256With (fun S => pure (π S)) (outputInput i
            (Id.run (keccak256With (fun S => pure (π S)) (secretInput seed i))))))] +
          spongeIndiffBound (2 ^ 1600) (2 ^ 512) (2 * indices.length) := by
  -- The digests of Keccak-256 are those of the VRF.
  have hind : Indifferentiable (Dg := Digest)
      (fun π msg => Id.run (keccak256With (fun S => pure (π S)) msg)) keccak256Cost
      (spongeIndiffBound (2 ^ 1600) (2 ^ 512)) :=
    keccak256_indifferentiable
  obtain ⟨hle, hge⟩ := hind.prEvent_le_add (isQueryBound_seedOutputs seed indices) P
  -- With a random oracle from an empty cache, the outputs are independent uniform values.
  rw [(run_seedOutputs_evalDistEq seed indices ∅ distinct fun _ _ _ _ => rfl).prEvent_eq] at hle hge
  -- Over a fixed permutation, each hash call returns Keccak-256 over that permutation.
  simp only [simulateQ_list_mapM, simulateQ_bind, oracleHash, simulateQ_spec_query,
    List.mapM_pure, map_pure, bind_pure_comp] at hle hge
  exact ⟨hle, hge⟩

end EthLib.Cryptography.Vrf
