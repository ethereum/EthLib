module

public import EthLib.Cryptography.Hash.Keccak

/-!
# `Hash.Keccak.Rounds`

Runs of consecutive rounds of Keccak-f[1600], Keccak-p[1600, n_r], and the linear part of a round.

The sources are [FIPS 202][fips202], §3.3 and §3.4, and [the Keccak reference][ref], §2.4.1.

[fips202]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf
[ref]: https://keccak.team/files/Keccak-reference-3.0.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-- Rounds `start` to `start + n - 1` of Keccak-f[1600], in order.

A round index of 24 or more names no round, so the run stops at round 23. -/
def rounds (start n : Nat) (A : State) : State :=
  -- The round indices `start` to `start + n - 1` that are below 24, in increasing order.
  (((List.finRange ROUNDS).drop start).take n).foldl (fun A ir => round ir A) A

/-- Keccak-p[1600, n_r], FIPS 202 §3.3, Algorithm 7, step 2: rounds `24 - n_r` to 23, in order.

The type of `n_r` excludes the negative round indices that FIPS 202 allows past 24 rounds. -/
def keccakP (nr : Fin (ROUNDS + 1)) (A : State) : State :=
  -- Steps 1 and 3 convert between the string and the state, and this function acts on the state.
  --
  -- Step 2: for i_r from 12 + 2l - n_r to 12 + 2l - 1, let A = Rnd(A, i_r), with 12 + 2l = 24.
  rounds (ROUNDS - nr.val) nr.val A

/-- The linear part `λ = π ∘ ρ ∘ θ` of a round, the Keccak reference, version 3.0, §2.4.1.

The reference writes this λ for differences, and its transpose for masks.

So a round, `ι ∘ χ ∘ π ∘ ρ ∘ θ` by FIPS 202 §3.3, is `ι ∘ χ ∘ λ`. -/
def lambda (A : State) : State :=
  pi (rho (theta A))

end EthLib.Cryptography.Hash.Keccak
