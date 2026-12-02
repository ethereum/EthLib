module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Disagree

/-!
# Proofs: the sponge with duplexing calls is indifferentiable from two random oracles

It holds only for games that ask no permutation query after a duplexing call.

Each duplexing call absorbs a block that no padding ends with, which separates it from the hash.

Multi-rate padding separates sponges the same way ([Bertoni et al., SAC 2011][duplex], §7).

The bound adds `N^2 / |C|`, for capacity collisions, to the bound proved here for the sponge.

[duplex]: https://keccak.team/files/SpongeDuplex.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec ENNReal LazyPermutation Indifferentiability Duplex

/-- The advantage bound with duplexing calls, for a cost `N`.

It adds `N^2 / |C|` to the bound of the sponge, for the capacity collisions of the calls.

The total is about `2 N^2 / |C|`, to leading order four times `N^2 / (2 |C|)`.

That is how equation (6) of [Bertoni et al.][sponge], §4.3, approximates their Lemma 5.

[sponge]: https://keccak.team/files/SpongeIndifferentiability.pdf -/
noncomputable def duplexIndiffBound (cardS cardC N : ℕ) : ℝ≥0∞ :=
  spongeIndiffBound cardS cardC N + ((N * N : ℕ) : ℝ≥0∞) / cardC

variable {Dg E C Msg : Type} [XorOp Dg] [XorOp E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  [Zero Dg] [Zero E] [LawfulXor Dg] [LawfulXor E] [Fintype C] [FinEnum (SpongeState Dg E C)]
  (P : Padding Msg (Dg × E)) (iv : SpongeState Dg E C)

/-- **An event is at most the bound more likely in the real world than in the ideal world.**

The game costs at most `N`, and its duplexing calls keep the discipline.

No padding ends with a block that a duplexing call absorbs. -/
theorem prEvent_duplexRealRun_le {blocks : Dg × E → Prop}
    (hblocks : P.LastBlockNotIn blocks) {α : Type}
    {game : OracleComp (DuplexGameSpec (SpongeState Dg E C) Msg Dg) α} {N : ℕ}
    (hN : WithinDuplexCost (fun m => (P.pad m).length) game N)
    (hD : DuplexCalls (IsDuplexCall iv blocks) game []) (p : α → Prop) :
    Pr{let a ← duplexRealRun (spongeHash P iv) game}[p a] ≤
      Pr{let a ← duplexIdealRun (duplexSimulator P) (SimState.init iv) game}[p a] +
        duplexIndiffBound (Fintype.card (SpongeState Dg E C)) (Fintype.card C) N := by
  -- The sponge with duplexing calls as forward queries: its ideal world draws from both oracles.
  have h1 := prEvent_real_le_ideal P iv (withinCost_toOne _ hN) p
  rw [← prEvent_duplexRealRun_eq, ← prEvent_augSim_eq P iv (IsDuplexCall iv blocks)] at h1
  -- That world and the shadow world are identical until they disagree on a duplexing call.
  have hagree := agreeUntilBad_augSim_augShadow P (IsDuplexCall iv blocks)
  have h2 := hagree.prEvent_simulateQ_run_le_add_bad_right (preservesInv_aug_flag P _ _) game
    ((SimState.init iv, ∅), Book.init) fun z => p z.1
  rw [prEvent_augShadow_eq P iv hD] at h2
  have h3 := prEvent_flag_le P iv _ hblocks hN hD
  rw [duplexIndiffBound, Nat.cast_mul, mul_div_assoc]
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add (h2.trans (add_le_add le_rfl h3)) le_rfl
    _ = _ := by rw [add_assoc, add_comm (N * _ : ℝ≥0∞)]

/-- **An event is at most the bound more likely in the ideal world than in the real world.**

The game costs at most `N`, and its duplexing calls keep the discipline.

No padding ends with a block that a duplexing call absorbs. -/
theorem prEvent_duplexIdealRun_le {blocks : Dg × E → Prop}
    (hblocks : P.LastBlockNotIn blocks) {α : Type}
    {game : OracleComp (DuplexGameSpec (SpongeState Dg E C) Msg Dg) α} {N : ℕ}
    (hN : WithinDuplexCost (fun m => (P.pad m).length) game N)
    (hD : DuplexCalls (IsDuplexCall iv blocks) game []) (p : α → Prop) :
    Pr{let a ← duplexIdealRun (duplexSimulator P) (SimState.init iv) game}[p a] ≤
      Pr{let a ← duplexRealRun (spongeHash P iv) game}[p a] +
        duplexIndiffBound (Fintype.card (SpongeState Dg E C)) (Fintype.card C) N := by
  have hagree := agreeUntilBad_augSim_augShadow P (IsDuplexCall iv blocks)
  -- The shadow world and the world of the simulator are identical until they disagree.
  have h1 := hagree.symm.prEvent_simulateQ_run_le_add_bad_right (preservesInv_aug_flag P _ _) game
    ((SimState.init iv, ∅), Book.init) fun z => p z.1
  -- A disagreement has one chance in both worlds.
  rw [prEvent_augShadow_eq P iv hD, prEvent_augSim_eq P iv,
    hagree.prEvent_simulateQ_run_bad_eq (preservesInv_aug_flag P _ _)
      (preservesInv_aug_flag P _ _)] at h1
  have h2 := prEvent_ideal_le_real P iv (withinCost_toOne _ hN) p
  rw [← prEvent_duplexRealRun_eq] at h2
  have h3 := prEvent_flag_le P iv _ hblocks hN hD
  rw [duplexIndiffBound, Nat.cast_mul, mul_div_assoc]
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add h2 h3
    _ = _ := by rw [add_assoc]

end EthLib.Cryptography.Sponge
