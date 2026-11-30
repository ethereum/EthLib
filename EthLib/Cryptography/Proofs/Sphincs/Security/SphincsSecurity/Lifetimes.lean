module

public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Certificates.H26
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Certificates.ClosingAdv

/-!
# The proof of the security theorem

The proof applies the closing theorem of both routes to the numeric certificates.

Small budgets use the linear potential, the one-coin cover potential and the contact bound.

Large budgets use the covers at the survival-weighted baseline.

The same checks give the bound at the adversary's count, given a bound on the verifier's hash calls.

The entry point of the proof states the theorem again and uses this proof.
-/

@[expose] public section

namespace SphincsSecurity.Lifetimes

open Security ForsPotential ENNReal OracleComp

/-- The layered key of height 26 (10 + 8 + 8) has 127 bits of classical security.

Its signature limit is 1,182,000,000. -/
theorem h26_layered_bits : SecurityBits (.layered 26 3 8 24 10 1182000000) 127 :=
  @det_bitsFH (.layered 26 3 8 24 10 1182000000) (by decide) 26 26 24 10 264193 1182000000
    (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) 512487451133699472151040029945233408
    H0.rho_h26_b26 H0.tab_h26_b26 H0.small_h26_b26 H0.near_h26_b26 H0.tab_h26_b26_ok
        H0.rate_h26_b26_ok H0.small_h26_b26_ok
    H0.near_h26_b26_ok H0.check_h26_b26_ok [H0.cover_h26_b26_0] [] H0.covers_h26_L_ok

section Adversary

/-- The layered key of height 26 (10 + 8 + 8), with the signature limit 1,182,000,000. -/
local instance h26Params : Params := .layered 26 3 8 24 10 1182000000

/-- The layered key of height 26 has 127 bits at the adversary's count.

Take a verifier with at most `V` hash calls, and an adversary with at most `q` of its own.

The forgery chance is at most `(q + 264193 + V) / 2^127`, with 264193 the key generation cost. -/
theorem h26_layered_adversary_bits (V : ℕ)
    (hV : ∀ pk message signature,
      (Concrete.verify pk message signature : OracleComp HashSpec Bool).IsQueryBoundP
        (fun _ => True) V)
    (adversary : Adversary) (q : ℕ)
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP AdvCount.IsAdversaryHash q) :
    forgeAdvantage adversary ≤ ((q + (264193 + V) : ℕ) : ℝ≥0∞) / ((2 ^ 127 : ℕ) : ℝ≥0∞) :=
  adv_bitsF (by decide) 26 26 24 10 264193 1182000000
    (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) 512487451133699472151040029945233408
    H0.rho_h26_b26 H0.tab_h26_b26 H0.small_h26_b26 H0.near_h26_b26 H0.tab_h26_b26_ok
        H0.rate_h26_b26_ok H0.small_h26_b26_ok
    H0.near_h26_b26_ok H0.check_h26_b26_ok [H0.cover_h26_b26_0] H0.covers_h26_L_ok V hV
    adversary q hq

end Adversary

end SphincsSecurity.Lifetimes
