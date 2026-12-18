module

public import EthLib.Cryptography.Proofs.Hash.Keccak.OneBlock
public import EthLib.Cryptography.Proofs.Indifferentiability

/-!
# Proofs: Keccak-256 as a random oracle

Many security bounds of EthLib model Keccak-256 as a random oracle on byte strings.

This file states the property that carries such a bound to the sponge over a random permutation.

The bound is the one of [Bertoni, Daemen, Peeters, Van Assche, Eurocrypt 2008][sponge], §4.3.

[sponge]: https://keccak.team/files/SpongeIndifferentiability.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open OracleComp OracleSpec ENNReal EthLib.Cryptography.LazyPermutation
  EthLib.Cryptography.Indifferentiability

/-- The cost of a Keccak-256 call: one permutation call for each block of the padded message. -/
def keccak256Cost (msg : ByteArray) : ℕ :=
  -- A hash call on `len` bytes costs `len / 136 + 1` permutation calls.
  --
  -- These are the blocks of its padded input.
  --
  -- That is the cost of §3.5 of Bertoni et al. for an output of 256 bits, which fits in one block.
  --
  -- The messages here are byte strings, so the cost above is also the one of pad10*1.
  blockCount RATE_256 msg.size

/-- Every Keccak-256 call costs at least one permutation call. -/
theorem one_le_keccak256Cost (msg : ByteArray) : 1 ≤ keccak256Cost msg :=
  Nat.le_add_left 1 _

/-- **Keccak-256 behaves as a random oracle.**

The padded sponge over a uniform permutation is indifferentiable from a random oracle.

Its bound is the closed form of Bertoni et al., equation (6), with `r = 1088` and `c = 512`.

For a cost `N`, that closed form is `((1 - 2^-r) N^2 + (1 + 2^-r) N) / 2^(c + 1)`.

The proof of Bertoni et al. is written for the padding of their §3.3.

Keccak pads with pad10*1 instead.

Their §3.3 asks only for an injective padding whose last block is not zero, which pad10*1 meets.

Their distinguisher may ask for outputs of any length, and the one here only for 256 bits.

EthLib proves it over a uniform permutation, for pad10*1 itself. -/
def Keccak256Indifferentiable : Prop :=
  Indifferentiable (fun π msg => Id.run (keccak256With (fun S => pure (π S)) msg)) keccak256Cost
    (spongeBound 1088 512)

/-- **The statement from the exact term of Bertoni et al.**

It needs indifferentiability with the exact term of their Lemma 5, for `r = 1088` and `c = 512`.

Their Theorem 2 allows every bound above that term, for a cost below `2^c`.

The closed form bounds the exact term, so the statement follows.

The statement is also proved outright, with no hypothesis. -/
theorem keccak256Indifferentiable_of_spongeExact
    (h : Indifferentiable (fun π msg => Id.run (keccak256With (fun S => pure (π S)) msg))
      keccak256Cost (spongeExact 1088 512)) :
    Keccak256Indifferentiable :=
  indifferentiable_spongeBound h

/-- **A random-oracle bound on Keccak-256, carried to the sponge.** -/
theorem keccak256_realProb_le
    -- Keccak-256 is indifferentiable from a random oracle, with the closed form as its bound.
    (h : Keccak256Indifferentiable)
    -- A game against the permutation and the hash, and a cost `N`.
    {game : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) Bool} {N : ℕ}
    -- The game costs at most `N`.
    (hN : WithinCost keccak256Cost game N)
    -- The value `δ` is a bound on a chance.
    {δ : ℝ≥0∞}
    -- With each simulator that asks once per call, its random-oracle image wins at most `δ`.
    (hδ : ∀ (σ : Type) (s₀ : σ) (S : QueryImpl (PermSpec State)
      (StateT σ (OracleComp (RomSpec ByteArray (Vector UInt8 DIGEST_LEN_256))))),
      AsksOnce S → romProb (romGame S s₀ game) ≤ δ) :
    -- Over a uniform permutation, the game wins with chance at most `δ` plus a bound.
    realProb (fun π msg => Id.run (keccak256With (fun S => pure (π S)) msg)) game ≤
      -- The bound is `((1 - 2^-1088) N^2 + (1 + 2^-1088) N) / 2^513`.
      δ + spongeBound 1088 512 N :=
  -- The simulator of §4.3, Algorithm 3, of Bertoni et al. asks its oracle at most once per call.
  --
  -- The image then asks the random oracle at most `N` times, by the theorem on its calls.
  realProb_le_of_romProb_le h hN hδ

end EthLib.Cryptography.Hash.Keccak
