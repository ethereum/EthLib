module

public import EthLib.Cryptography.Proofs.Hash.Keccak.Overwrite
public import EthLib.Cryptography.Proofs.Sponge.Duplex.RelabelGame

/-!
# Proofs: Keccak-256 with duplexing calls, over a random permutation

A game asks Keccak-256, a uniform permutation in place of Keccak-f[1600], and duplexing calls.

A call overwrites up to 16 lanes of the zero state or an earlier answer, and no query follows it.

Overwriting is absorbing, as in the mode Overwrite of [Bertoni et al., SAC 2011][duplex], §6.2.

Then, up to `N^2 / 2^510`, the game cannot tell this from two random oracles and a simulator.

[duplex]: https://keccak.team/files/SpongeDuplex.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open OracleComp OracleSpec ENNReal EthLib.Cryptography.LazyPermutation
  EthLib.Cryptography.Indifferentiability EthLib.Cryptography.Sponge

/-! ## The duplexing calls -/

/-- A duplexing call of Keccak-256 at `x`, after the answers `hist` of the earlier calls.

It is the zero state or an earlier answer, with at most its first 16 lanes overwritten. -/
def IsDuplexCall256 (hist : List State) (x : State) : Prop :=
  ∃ y ∈ State.zero :: hist, ∃ k ≤ 16, ∃ M : Fin k → UInt64, x = y.overwrite k M

/-- A duplexing call of Keccak-256 allowed by some answers stays allowed when more answers come. -/
theorem IsDuplexCall256.of_subset {hist hist' : List State} {x : State}
    (hx : IsDuplexCall256 hist x) (hs : hist ⊆ hist') : IsDuplexCall256 hist' x := by
  obtain ⟨y, hy, k, hk, M, rfl⟩ := hx
  exact ⟨y, List.cons_subset_cons _ hs hy, k, hk, M, rfl⟩

/-- **A duplexing call of Keccak-256 keeps lanes 16 to 24 of the zero state or an earlier answer.**

Lanes are numbered from 0, so a call may change only lanes 0 to 15.

Keeping lane 16 keeps the last bit of the rate, so no call absorbs the last block of a padding. -/
theorem isDuplexCall256_iff {hist : List State} {x : State} :
    IsDuplexCall256 hist x ↔
      ∃ y ∈ State.zero :: hist, ∀ i : Fin 25, 16 ≤ i.val → x.get i = y.get i := by
  constructor
  -- Overwriting at most 16 lanes keeps the others.
  · rintro ⟨y, hy, k, hk, M, rfl⟩
    refine ⟨y, hy, fun i hi => ?_⟩
    simp only [State.overwrite, State.get_ofFn, dite_eq_right_iff]
    omega
  -- Overwriting the first 16 lanes reaches every state that keeps lanes 16 to 24.
  · rintro ⟨y, hy, h⟩
    refine ⟨y, hy, 16, le_rfl, fun j => x.get ⟨j.val, by omega⟩, State.ext_get fun i => ?_⟩
    simp only [State.overwrite, State.get_ofFn]
    split
    · rfl
    · exact h i (by omega)

/-- Whether a state is a duplexing call of Keccak-256 after some answers can be decided. -/
instance (hist : List State) (x : State) : Decidable (IsDuplexCall256 hist x) :=
  decidable_of_iff _ isDuplexCall256_iff.symm

/-- A duplexing call of Keccak-256 is a duplexing call of the sponge, on sponge states. -/
theorem isDuplexCall_of_isDuplexCall256 {hist : List State} {x : State}
    (h : IsDuplexCall256 hist x) :
    IsDuplexCall ((0, 0), 0) (fun B => rateLastBit B = false) (hist.map spongeEquiv)
      (spongeEquiv x) := by
  obtain ⟨y, hy, k, hk, M, rfl⟩ := h
  refine ⟨spongeEquiv y, ?_, overwriteBlock y k M, rateLastBit_overwriteBlock y hk M,
    spongeEquiv_overwrite y (by omega) M⟩
  rw [← spongeEquiv_zero, ← List.map_cons]
  exact List.mem_map_of_mem hy

/-! ## The two worlds -/

/-- The simulator of the sponge with duplexing calls, relabelled to states and bytes. -/
noncomputable def duplexSimulator256 :
    QueryImpl (PermSpec State) (StateT (SimState (BitVec 256) (BitVec 832) (BitVec 512))
      (OracleComp (DuplexRomSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State))) :=
  duplexRelabelSim spongeEquiv.symm digestEquiv (duplexSimulator keccakPadding)

/-- The first state of the simulator: the zero state, rooted with the empty path. -/
abbrev duplexSimInit256 : SimState (BitVec 256) (BitVec 832) (BitVec 512) :=
  SimState.init ((0, 0), 0)

/-- The bound with duplexing calls is at most `N^2 / 2^510` for Keccak-256.

Its sponge part is at most `2 N^2 / 2^512`, and the calls add `N^2 / 2^512`. -/
theorem duplexIndiffBound_keccak256_le (N : ℕ) :
    duplexIndiffBound (2 ^ 1600) (2 ^ 512) N ≤ (N ^ 2 : ℝ≥0∞) / 2 ^ 510 := by
  -- The first term is below `N^2 / 2^512`, since the state space is larger than the capacity.
  have h1 : (N.choose 2 : ℝ≥0∞) / ((2 ^ 1600 : ℕ) : ℝ≥0∞) ≤
      ((N ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) :=
    ENNReal.div_le_div (by exact_mod_cast Nat.choose_le_pow N 2)
      (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by norm_num))
  -- The three terms add to at most `4 N^2` over the capacity.
  have h2 : N ^ 2 + (N * N + N) + N * N ≤ 4 * N ^ 2 := by
    have := Nat.le_mul_self N
    rw [sq]
    omega
  have h4 : ((4 * N ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) = (N ^ 2 : ℝ≥0∞) / 2 ^ 510 := by
    have h512 : ((2 ^ 512 : ℕ) : ℝ≥0∞) = 4 * 2 ^ 510 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_add]
    rw [h512]
    push_cast
    exact ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)
  unfold duplexIndiffBound spongeIndiffBound
  calc _ ≤ ((N ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) +
        ((N * N + N : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) +
        ((N * N : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by gcongr
    _ = ((N ^ 2 + (N * N + N) + N * N : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same]
        simp only [Nat.cast_add]
    _ ≤ ((4 * N ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by gcongr
    _ = _ := h4

/-- A duplexing call of Keccak-256 is one of the sponge, with states read through the bijection. -/
private theorem isDuplexCall_symm_of_isDuplexCall256 (hist : List State) (x : State)
    (h : IsDuplexCall256 hist x) :
    IsDuplexCall ((0, 0), 0) (fun B => rateLastBit B = false) (hist.map spongeEquiv.symm.symm)
      (spongeEquiv.symm.symm x) := by
  simpa only [Equiv.symm_symm] using isDuplexCall_of_isDuplexCall256 h

/-- **An event is at most `N^2 / 2^510` more likely in the real world than in the ideal world.**

The game costs at most `N`, and its duplexing calls keep the discipline. -/
theorem keccak256_prEvent_duplexRealRun_le {α : Type}
    {game : OracleComp (DuplexGameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) α} {N : ℕ}
    (hN : WithinDuplexCost keccak256Cost game N) (hD : DuplexCalls IsDuplexCall256 game [])
    (p : α → Prop) :
    Pr{let a ← duplexRealRun keccak256Over game}[p a] ≤
      Pr{let a ← duplexIdealRun duplexSimulator256 duplexSimInit256 game}[p a] +
        (N ^ 2 : ℝ≥0∞) / 2 ^ 510 := by
  have h := prEvent_duplexRun_relabel_le keccakPadding ((0, 0), 0) spongeEquiv.symm digestEquiv
    keccakPadding_lastBlockNotIn isDuplexCall_symm_of_isDuplexCall256
    (keccakPadding_length ▸ hN) hD p
  -- The cardinalities do not depend on how the finite types are enumerated.
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, natCard_spongeState256,
    natCard_bitVec512, ← keccak256Over_eq_spongeHash] at h
  exact h.1.trans (add_le_add le_rfl (duplexIndiffBound_keccak256_le N))

/-- **An event is at most `N^2 / 2^510` more likely in the ideal world than in the real world.**

The game costs at most `N`, and its duplexing calls keep the discipline. -/
theorem keccak256_prEvent_duplexIdealRun_le {α : Type}
    {game : OracleComp (DuplexGameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) α} {N : ℕ}
    (hN : WithinDuplexCost keccak256Cost game N) (hD : DuplexCalls IsDuplexCall256 game [])
    (p : α → Prop) :
    Pr{let a ← duplexIdealRun duplexSimulator256 duplexSimInit256 game}[p a] ≤
      Pr{let a ← duplexRealRun keccak256Over game}[p a] + (N ^ 2 : ℝ≥0∞) / 2 ^ 510 := by
  have h := prEvent_duplexRun_relabel_le keccakPadding ((0, 0), 0) spongeEquiv.symm digestEquiv
    keccakPadding_lastBlockNotIn isDuplexCall_symm_of_isDuplexCall256
    (keccakPadding_length ▸ hN) hD p
  -- The cardinalities do not depend on how the finite types are enumerated.
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, natCard_spongeState256,
    natCard_bitVec512, ← keccak256Over_eq_spongeHash] at h
  exact h.2.trans (add_le_add le_rfl (duplexIndiffBound_keccak256_le N))

/-- **A game in three parts with Keccak-256 has the same chances in both models, up to the bound.**

Its last honest part keeps the duplex discipline, and the game costs at most `N`. -/
theorem keccak256_prEvent_duplexGame_le {β γ δ : Type}
    (pre : OracleComp (RomSpec ByteArray (Vector UInt8 DIGEST_LEN_256)) β)
    (adv : β → OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) γ)
    (post : β → γ → OracleComp (DuplexRomSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State) δ)
    (hpost : ∀ x a, DuplexCallsRom IsDuplexCall256 (post x a) []) {N : ℕ}
    (hN : WithinDuplexCost keccak256Cost (duplexGame pre adv post) N) (p : δ → Prop) :
    Pr{let a ← duplexRealRun keccak256Over (duplexGame pre adv post)}[p a] ≤
        Pr{let a ← duplexRomRun (do
          let x ← simulateQ romToDuplexRom pre
          let a ← duplexAdversary duplexSimulator256 duplexSimInit256 (adv x)
          post x a)}[p a] + (N ^ 2 : ℝ≥0∞) / 2 ^ 510 ∧
      Pr{let a ← duplexRomRun (do
          let x ← simulateQ romToDuplexRom pre
          let a ← duplexAdversary duplexSimulator256 duplexSimInit256 (adv x)
          post x a)}[p a] ≤
        Pr{let a ← duplexRealRun keccak256Over (duplexGame pre adv post)}[p a] +
          (N ^ 2 : ℝ≥0∞) / 2 ^ 510 := by
  have h := prEvent_duplexGame_relabel_le keccakPadding ((0, 0), 0) spongeEquiv.symm digestEquiv
    keccakPadding_lastBlockNotIn isDuplexCall_symm_of_isDuplexCall256 pre adv post hpost
    (keccakPadding_length ▸ hN) p
  -- The cardinalities do not depend on how the finite types are enumerated.
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, natCard_spongeState256,
    natCard_bitVec512, ← keccak256Over_eq_spongeHash] at h
  exact ⟨h.1.trans (add_le_add le_rfl (duplexIndiffBound_keccak256_le N)),
    h.2.trans (add_le_add le_rfl (duplexIndiffBound_keccak256_le N))⟩

end EthLib.Cryptography.Hash.Keccak
