module

public import EthLib.Cryptography.Proofs.Vrf.Oracle
public import EthLib.Cryptography.Proofs.Hash.Keccak.Sponge

/-!
# Proofs: hash computations of the VRF over a uniform permutation

Each hash is Keccak-256 with a uniform permutation in place of Keccak-f[1600].

A computation of the hash alone then runs nearly as it does with a random oracle.
-/

@[expose] public section

namespace EthLib.Cryptography.Vrf

open OracleComp
open EthLib.Cryptography.Indifferentiability (Indifferentiable)
open EthLib.Cryptography.Sponge (spongeIndiffBound)
open EthLib.Cryptography.Hash.Keccak (State keccak256With keccak256Cost
  keccak256_indifferentiable)

/-- **A computation of the hash alone, over a uniform permutation.**

The computation costs at most `N` blocks, and its value under each hash `H` is `f H`.

An event on its value over the permutation and with a random oracle has chances at most `ε N` apart.

Here `ε N = N (N - 1) / 2^1601 + (N^2 + N) / 2^512`. -/
theorem prEvent_keccak256With_le_add {α : Type} {oa : OracleComp HashSpec α} {N : ℕ}
    (hN : IsQueryBound oa N (fun m n => keccak256Cost m ≤ n) fun m n => n - keccak256Cost m)
    (f : (ByteArray → Id Digest) → α)
    (hf : ∀ H : ByteArray → Id Digest,
      simulateQ (⟨fun m => pure (H m).run⟩ : QueryImpl HashSpec ProbComp) oa = pure (f H))
    (p : α → Prop) :
    Pr{let π ← $ᵗ (Equiv.Perm State)}[p (f (keccak256With fun S => pure (π S)))] ≤
        Pr{let a ← (simulateQ HashSpec.randomOracle oa).run' ∅}[p a] +
          spongeIndiffBound (2 ^ 1600) (2 ^ 512) N ∧
      Pr{let a ← (simulateQ HashSpec.randomOracle oa).run' ∅}[p a] ≤
        Pr{let π ← $ᵗ (Equiv.Perm State)}[p (f (keccak256With fun S => pure (π S)))] +
          spongeIndiffBound (2 ^ 1600) (2 ^ 512) N := by
  -- The digests of Keccak-256 are those of the VRF.
  have hind : Indifferentiable (Dg := Digest)
      (fun π msg => Id.run (keccak256With (fun S => pure (π S)) msg)) keccak256Cost
      (spongeIndiffBound (2 ^ 1600) (2 ^ 512)) :=
    keccak256_indifferentiable
  obtain ⟨hle, hge⟩ := hind.prEvent_le_add hN p
  -- Over a fixed permutation, the computation returns its value under Keccak-256 with it.
  have hπ : ∀ π : Equiv.Perm State,
      simulateQ (⟨fun m => pure (Id.run (keccak256With (fun S => pure (π S)) m))⟩ :
        QueryImpl HashSpec ProbComp) oa = pure (f (keccak256With fun S => pure (π S))) :=
    fun π => hf (keccak256With fun S => pure (π S))
  simp only [hπ, map_pure, bind_pure_comp] at hle hge
  exact ⟨hle, hge⟩

end EthLib.Cryptography.Vrf
