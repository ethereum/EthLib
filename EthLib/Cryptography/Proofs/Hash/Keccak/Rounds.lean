module

public import EthLib.Cryptography.Hash.Keccak.Rounds
public import EthLib.Cryptography.Proofs.Hash.Keccak.Permutation
import Mathlib.Data.Fintype.Card

/-!
# Proofs: runs of rounds of Keccak-f[1600]

Keccak-f[1600] is its 24 rounds folded in order, and a run of rounds splits at any round.

Keccak-p[1600, n_r] is the last `n_r` of those rounds, as FIPS 202 §3.4 says.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-- A run of no rounds leaves the state unchanged. -/
@[simp] theorem rounds_zero (start : Nat) (A : State) : rounds start 0 A = A := by
  simp [rounds]

/-- A run of `a + b` rounds is a run of `a` rounds, then a run of `b` rounds after them. -/
theorem rounds_add (start a b : Nat) (A : State) :
    rounds start (a + b) A = rounds (start + a) b (rounds start a A) := by
  simp only [rounds, List.take_add, List.foldl_append, List.drop_drop]

/-- From round 24 on, a run applies no round. -/
theorem rounds_eq_self_of_le {start : Nat} (h : ROUNDS ≤ start) (n : Nat) (A : State) :
    rounds start n A = A := by
  have hl : (List.finRange ROUNDS).length ≤ start := (List.length_finRange).symm ▸ h
  simp [rounds, List.drop_eq_nil_of_le hl]

/-- A run of one round below 24 is that round. -/
theorem rounds_one {start : Nat} (h : start < ROUNDS) (A : State) :
    rounds start 1 A = round ⟨start, h⟩ A := by
  have hl : start < (List.finRange ROUNDS).length := (List.length_finRange).symm ▸ h
  simp [rounds, List.drop_eq_getElem_cons hl]

/-- A run that starts below round 24 is its first round, then the rest of the run. -/
theorem rounds_succ {start : Nat} (h : start < ROUNDS) (n : Nat) (A : State) :
    rounds start (n + 1) A = rounds (start + 1) n (round ⟨start, h⟩ A) := by
  rw [Nat.add_comm, rounds_add, rounds_one h]

/-- The eight-round loop of Keccak-f[1600] from round `i` on is the run of rounds `i` to 23. -/
theorem keccakF.roundsFrom_eq_rounds (i : Nat) (A : State) :
    keccakF.roundsFrom i A = rounds i (ROUNDS - i) A := by
  -- Induction on the number of rounds left.
  have loop : ∀ k i, i + k = ROUNDS → ∀ B, keccakF.roundsFrom i B = rounds i k B := by
    intro k
    induction k with
    | zero =>
      intro i hi B
      rw [keccakF.roundsFrom_eq, dite_eq_right (by omega), rounds_zero]
    | succ k ih =>
      intro i hi B
      rw [keccakF.roundsFrom_eq, dite_eq_left (by omega), rounds_succ (by omega),
        ih (i + 1) (by omega)]
  by_cases h : i ≤ ROUNDS
  · exact loop (ROUNDS - i) i (by omega) A
  -- Past round 23 the loop runs no round.
  · rw [keccakF.roundsFrom_eq, dite_eq_right (by omega), Nat.sub_eq_zero_of_le (by omega),
      rounds_zero]

/-- Keccak-f[1600] is rounds 0 to 23, in order. -/
theorem keccakF_eq_rounds (A : State) : keccakF A = rounds 0 ROUNDS A :=
  keccakF.roundsFrom_eq_rounds 0 A

/-- Keccak-f[1600] is Keccak-p[1600, 24], FIPS 202 §3.4. -/
theorem keccakP_last : keccakP (Fin.last ROUNDS) = keccakF :=
  funext fun A => (keccakF_eq_rounds A).symm

/-- Keccak-f[1600] is its first `24 - n_r` rounds, then Keccak-p[1600, n_r], FIPS 202 §3.4. -/
theorem keccakF_eq_keccakP (nr : Fin (ROUNDS + 1)) (A : State) :
    keccakF A = keccakP nr (rounds 0 (ROUNDS - nr.val) A) := by
  have split := rounds_add 0 (ROUNDS - nr.val) nr.val A
  rw [Nat.zero_add, Nat.sub_add_cancel (Nat.le_of_lt_succ nr.isLt)] at split
  rw [keccakF_eq_rounds, split, keccakP]

/-- Keccak-f[1600] is rounds 0 to 11, then rounds 12 to 23. -/
theorem keccakF_eq_halves (A : State) : keccakF A = rounds 12 12 (rounds 0 12 A) := by
  rw [keccakF_eq_rounds, show ROUNDS = 12 + 12 from rfl, rounds_add]

/-- Keccak-p[1600, 0] runs no round. -/
@[simp] theorem keccakP_zero : keccakP 0 = id :=
  funext fun A => rounds_zero _ A

/-- Every run of rounds is injective. -/
theorem rounds_injective (start n : Nat) : Function.Injective (rounds start n) := by
  induction n generalizing start with
  | zero =>
    intro A B hAB
    simpa using hAB
  | succ n ih =>
    by_cases h : start < ROUNDS
    · intro A B hAB
      rw [rounds_succ h, rounds_succ h] at hAB
      exact round_injective _ (ih _ hAB)
    · intro A B hAB
      rwa [rounds_eq_self_of_le (by omega), rounds_eq_self_of_le (by omega)] at hAB

/-- Keccak-p[1600, n_r] is a permutation of the states. -/
theorem keccakP_bijective (nr : Fin (ROUNDS + 1)) : Function.Bijective (keccakP nr) :=
  Finite.injective_iff_bijective.mp (rounds_injective _ _)

/-- A round is `ι ∘ χ ∘ λ`. -/
theorem round_eq_lambda (ir : Fin ROUNDS) (A : State) : round ir A = iota ir (chi (lambda A)) :=
  rfl

end EthLib.Cryptography.Hash.Keccak
