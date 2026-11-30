module

public import EthLib.Cryptography.Proofs.Hash.Keccak.QueryBound
public import EthLib.Cryptography.Proofs.Hash.Keccak.Sponge
public import EthLib.Cryptography.Proofs.Sponge.Duplex.Unfold

/-!
# Proofs: games with Keccak-256, unfolded into calls of the permutation

Keccak-256 over a permutation oracle asks one forward call per block of its padded message.

That is [FIPS 202][fips202] §4, Algorithm 8, with the permutation as an oracle.

A game with Keccak-256 and duplexing calls then unfolds into a game of the permutation alone.

Over the lazy permutation it has the law of the real world.

A bound on the cost of the game is exactly a bound on its calls of the permutation.

[fips202]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open OracleComp OracleSpec EthLib.Cryptography.LazyPermutation
  EthLib.Cryptography.Indifferentiability EthLib.Cryptography.Sponge

/-! ## Keccak-256 over the permutation oracle -/

/-- Over a fixed permutation `π`, Keccak-256 over forward calls returns Keccak-256 over `π`. -/
theorem simulateQ_permImpl_keccak256With_forward (π : Equiv.Perm State) (msg : ByteArray) :
    simulateQ (permImpl π) (keccak256With forward msg) = pure (keccak256Over π msg) :=
  simulateQ_keccak256With_of_pure (permImpl π) forward π (simulateQ_permImpl_forward π) msg

/-- If absorbing `n` blocks by forward calls, then `g` asks at most `N` calls, then `n ≤ N`.

And at some state, `g` asks at most `N - n` calls. -/
theorem exists_of_isQueryBoundP_absorbBlocks_bind {β : Type}
    {g : State → PermComp State β} {rate : Nat} {read : Nat → UInt64} {n start : Nat}
    {S : State} {N : ℕ}
    (h : IsQueryBoundP (Internal.absorbBlocks forward rate read n start S >>= g)
      (·.isRight = true) N) :
    n ≤ N ∧ ∃ T, IsQueryBoundP (g T) (·.isRight = true) (N - n) := by
  induction n generalizing start S N with
  | zero => exact ⟨Nat.zero_le _, S, by simpa [Internal.absorbBlocks] using h⟩
  | succ n ih =>
    rw [Internal.absorbBlocks, bind_assoc, isQueryBoundP_query_bind_iff] at h
    obtain ⟨hN, T, hT⟩ := ih (h.2 State.zero)
    simp only [Sum.isRight_inr, ite_true, not_true_eq_false, false_or] at h hN hT
    exact ⟨by omega, T, by rwa [Nat.sub_sub, Nat.add_comm 1] at hT⟩

/-- Every digest is the squeeze of some state. -/
theorem squeeze256_surjective : Function.Surjective Internal.squeeze256 := fun d =>
  ⟨spongeEquiv.symm ((digestEquiv.symm d, 0), 0), by
    simp [squeeze256_eq_digestEquiv_out, SpongeState.out]⟩

/-- **Keccak-256 over forward calls asks one call per block of its padded message, tightly.**

Every digest is the output of a path, for some answers of the oracle. -/
theorem isTightQueryBound_keccak256With_forward (msg : ByteArray) :
    IsTightQueryBound (keccak256With forward msg) (keccak256Cost msg) := by
  intro γ k N
  refine ⟨fun h => ?_, fun ⟨hle, hk⟩ => ?_⟩
  · rw [keccak256With_eq_squeeze256, Internal.spongeAbsorb,
      Internal.stateBeforeLastPermutation] at h
    simp only [map_bind, bind_assoc, pure_bind] at h
    obtain ⟨hn, T, hT⟩ := exists_of_isQueryBoundP_absorbBlocks_bind h
    rw [map_eq_bind_pure_comp, bind_assoc, isQueryBoundP_query_bind_iff] at hT
    simp only [Sum.isRight_inr, ite_true, not_true_eq_false, false_or, Function.comp_apply,
      pure_bind] at hT
    refine ⟨by rw [keccak256Cost, blockCount]; omega, fun b => ?_⟩
    obtain ⟨S, rfl⟩ := squeeze256_surjective b
    simpa [keccak256Cost, blockCount, Nat.sub_sub] using hT.2 S
  · have := isQueryBoundP_bind (isQueryBoundP_keccak256With isQueryBoundP_forward msg)
      fun b _ => hk b
    rwa [Nat.one_mul, ← keccak256Cost, Nat.add_sub_cancel' hle] at this

/-! ## Games with Keccak-256 -/

/-- The calls of a game, with each Keccak-256 call replaced by its forward calls. -/
abbrev keccakToPerm :
    QueryImpl (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) (PermComp State) :=
  gameToPerm (keccak256With forward)

/-- The calls of a game with duplexing calls, with each Keccak-256 call replaced likewise. -/
abbrev keccakDuplexToPerm :
    QueryImpl (DuplexGameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) (PermComp State) :=
  duplexToPerm (keccak256With forward)

/-- **The real world of Keccak-256 is its unfolded game over the lazy permutation**, in law. -/
theorem simulateQ_realImpl_keccak256Over_evalDistEq_lazy {α : Type}
    (oa : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) α) :
    (do
      let π ← $ᵗ (Equiv.Perm State)
      simulateQ (realImpl keccak256Over π) oa) =ᵈ
    (simulateQ lazyPermImpl (simulateQ keccakToPerm oa)).run' [] :=
  simulateQ_realImpl_evalDistEq_lazy simulateQ_permImpl_keccak256With_forward oa

/-- **With duplexing calls, the real world is the unfolded game over the lazy permutation.** -/
theorem duplexRealRun_keccak256Over_evalDistEq_lazy {α : Type}
    (oa : OracleComp (DuplexGameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) α) :
    duplexRealRun keccak256Over oa =ᵈ
      (simulateQ lazyPermImpl (simulateQ keccakDuplexToPerm oa)).run' [] :=
  duplexRealRun_evalDistEq_lazy simulateQ_permImpl_keccak256With_forward oa

/-- **A game costs at most `N` exactly when its unfolding asks at most `N` calls.** -/
theorem isQueryBoundP_keccakToPerm_iff {α : Type}
    (oa : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) α) (N : ℕ) :
    IsQueryBoundP (simulateQ keccakToPerm oa) (·.isRight = true) N ↔
      WithinCost keccak256Cost oa N :=
  isQueryBoundP_gameToPerm_iff isTightQueryBound_keccak256With_forward oa N

/-- **With duplexing calls, a game costs at most `N` exactly when its unfolding does.** -/
theorem isQueryBoundP_keccakDuplexToPerm_iff {α : Type}
    (oa : OracleComp (DuplexGameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) α) (N : ℕ) :
    IsQueryBoundP (simulateQ keccakDuplexToPerm oa) (·.isRight = true) N ↔
      WithinDuplexCost keccak256Cost oa N :=
  isQueryBoundP_duplexToPerm_iff isTightQueryBound_keccak256With_forward oa N

end EthLib.Cryptography.Hash.Keccak
