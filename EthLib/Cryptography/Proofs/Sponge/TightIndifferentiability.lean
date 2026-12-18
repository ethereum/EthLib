module

public import EthLib.Cryptography.Proofs.Sponge.Indifferentiability
public import EthLib.Cryptography.Proofs.Sponge.TightBound

/-!
# Proofs: the sponge is indifferentiable from a random oracle, with the tight bound

A game of cost `N` has advantage at most `C(N, 2) / |S| + G + C(N, 2) / |E x C|`.

Here `G = 1 - prod_{j = 1}^{N} (1 - j / |C|)`.

It is the bound of Lemma 4 of [Bertoni et al.][sponge], §4.2.

The simulator is the one of the weaker bound.

Only the collision event is finer.

[sponge]: https://keccak.team/files/SpongeIndifferentiability.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability Indiff

/-- The product advantage bound for a cost `N`, which replaces the union bound by a product.

On paper it is at least the exact term of Lemma 5 of Bertoni et al., which no theorem here states.

At rate 1088 and capacity 512, as for Keccak-256 and SHAKE256/320, it is at most their equation (6).

There are `cardS` states, `cardC` capacities, and `cardEC` pairs of a rate rest and a capacity. -/
noncomputable def spongeTightBound (cardS cardC cardEC N : ℕ) : ℝ≥0∞ :=
  -- The switch from the uniform permutation to independent answers.
  (N.choose 2 : ℝ≥0∞) / cardS +
    -- The capacities that a new state hits, then the states that it hits.
    (capPot cardC 1 N + ((N.choose 2 : ℕ) : ℝ≥0∞) / cardEC)

variable {Dg E C Msg : Type} [XorOp Dg] [XorOp E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] [Fintype E] [Fintype C]
  (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

/-- **On the ideal side, a game that costs at most `N` rarely gets a differing answer.**

Its chance is at most `G + C(N, 2) / |E x C|`, with `G` the potential of `N` draws from 1 on. -/
theorem prEvent_foldIdeal_diff_le_tight {α : Type}
    {oa : OracleComp (GameSpec (SpongeState Dg E C) Msg Dg) α} {N : ℕ}
    (hN : WithinCost (fun m => (P.pad m).length) oa N) :
    Pr{let z ← (simulateQ (foldIdeal P iv) oa).run ((CState.init iv : CState Dg E C Msg), ∅)}[
      z.2.1.diff = true] ≤
      capPot (Fintype.card C) 1 N +
        ((N.choose 2 : ℕ) : ℝ≥0∞) / (Fintype.card (E × C) : ℝ≥0∞) :=
  -- A differing answer means an inconsistent simulator or a hidden collision at a used capacity.
  (prEvent_foldIdeal_diff_le_visRun P iv oa (fun vs c => ¬ VisCons vs.1 ∨ UsedCollision P vs c)
    (fun _ hz h => not_visCons_or_usedCollision_of_diff (fun _ p => p.2) oa hz h)
    (fun _ _ _ hle hw => hw.imp_right (UsedCollision.mono hle))).trans
    (prEvent_visRun_le_tight P iv oa hN)

variable [FinEnum (SpongeState Dg E C)]

/-- **The sponge is indifferentiable from a random oracle with the tight bound.**

The simulator runs from `iv`, and it is the one of the weaker bound. -/
theorem indifferentiable_spongeHash_tight :
    Indifferentiable (spongeHash P iv) (fun m => (P.pad m).length)
      (spongeTightBound (Fintype.card (SpongeState Dg E C)) (Fintype.card C)
        (Fintype.card (E × C))) :=
  indifferentiable_spongeHash_of_diff_le P iv
    (fun N => capPot (Fintype.card C) 1 N +
      ((N.choose 2 : ℕ) : ℝ≥0∞) / (Fintype.card (E × C) : ℝ≥0∞))
    fun hN => prEvent_foldIdeal_diff_le_tight P iv hN

end EthLib.Cryptography.Sponge
