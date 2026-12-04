module

import EthLib.Cryptography.Proofs.Xmss.Unforgeability
import EthLib.Cryptography.Proofs.Xmss.Unforgeability.MultiKey
import EthLib.Cryptography.Proofs.Xmss.Security

/-!
# The leanXMSS security bounds that `Consumer.lean` does not state

Each example states one theorem with its type written out.

The tighter bounds come first, then the real game and the budget corollaries.

The axiom checks cover every security bound of leanXMSS.
-/

open OracleComp OracleSpec ENNReal

section RealGame

open XmssSecurity XmssSecurity.Bridge
open EthLib.Cryptography.Xmss.Unforgeability renaming Adversary → EthAdversary

-- The real game of the security proof, with every hash call of the game in the budget.
example (q : Nat) (hq : 1 ≤ q) (adversary : EthAdversary)
    (hbound : HashQueryBound (realGame adversary) ∅ q) :
    Pr{let x ← (simulateQ romImpl (realGame adversary)).run' ∅}[x = true] ≤
      q / ((2 ^ 127 : Nat) : ℝ≥0∞) :=
  realGame_security q hq adversary hbound

end RealGame

namespace EthLib.Cryptography.Xmss.Unforgeability

open EthLib.Cryptography
open EthLib.Cryptography.Xmss.Constants (LOG_LIFETIME)
open XmssSecurity (HashSpec)

-- The adversary's own calls: the verifier's `172` calls and one unit for the two seed guesses.
example : SufCma.StronglyUnforgeable scheme (SufCma.randomOracleModel HashSpec)
    (2 ^ LOG_LIFETIME) 173 127 := stronglyUnforgeable_173

-- All calls after key generation: the model term is `0` below `172` calls.
example (q : Nat) (a : Adversary)
    (hb : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) a q) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) a ≤
      (if q - keyGenQueries < 172 then 0 else
        ((q - keyGenQueries : Nat) : ℝ≥0∞) / ((2 ^ 127 : Nat) : ℝ≥0∞)) +
        ((q - keyGenQueries : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) +
        ((q - 1 : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) :=
  advantage_le_afterKeygen_piecewise q a hb

example (q : Nat) (a : Adversary)
    (hb : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) a q) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) a ≤
      ((q - keyGenQueries + 1 : Nat) : ℝ≥0∞) / ((2 ^ 127 : Nat) : ℝ≥0∞) :=
  advantage_le_afterKeygen_add_one q a hb

/-- A consumer recovers the three-term bound from the piecewise one. -/
private theorem terms_of_piecewise (q : Nat) (a : Adversary)
    (hb : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) a q) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) a ≤
      ((2 * (q - keyGenQueries) + 290 : Nat) : ℝ≥0∞) / ((2 ^ 128 : Nat) : ℝ≥0∞) +
        ((q - keyGenQueries : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) +
        ((q - 1 : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  refine (advantage_le_afterKeygen_piecewise q a hb).trans
    (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  split
  · exact bot_le
  · have scale : ((q - keyGenQueries : Nat) : ℝ≥0∞) / ((2 ^ 127 : Nat) : ℝ≥0∞) =
        ((2 * (q - keyGenQueries) : Nat) : ℝ≥0∞) / ((2 ^ 128 : Nat) : ℝ≥0∞) := by
      rw [show (2 ^ 128 : Nat) = 2 * 2 ^ 127 by norm_num, Nat.cast_mul, Nat.cast_mul]
      exact (ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)).symm
    refine scale.le.trans (ENNReal.div_le_div_right ?_ _)
    exact_mod_cast (show 2 * (q - keyGenQueries) ≤ 2 * (q - keyGenQueries) + 290 by omega)

-- The adversary's own calls, with the calls of the scheme in the budget.
example (adversary : Adversary) {qH r : Nat}
    (hh : ∀ pk, IsQueryBoundP (adversary.main pk) IsAdversaryHash qH)
    (hr : ∀ pk, IsQueryBoundP (adversary.main pk) IsAdversaryRequest r) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) adversary ≤
      (gameQueries qH r : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 127 :=
  advantage_le_adversaryBudget adversary hh hr

example (adversary : Adversary) {qH r : Nat}
    (hh : ∀ pk, IsQueryBoundP (adversary.main pk) IsAdversaryHash qH)
    (hreq : ∀ pk, IsQueryBoundP (adversary.main pk) IsAdversaryRequest r)
    (hr : r ≤ 2 ^ LOG_LIFETIME) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) adversary ≤
      ((qH + lifetimeQueries : Nat) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 127 :=
  advantage_le_lifetime adversary hh hreq hr

-- Signing errors, with the bound on a failed search for a bounded adversary.
example (q : ℕ) (hq : 1 ≤ q) (adversary : ReasonAdversary)
    (hbound : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec)
      (hideReasons adversary) q) {qH r : ℕ}
    (hh : ∀ pk, IsQueryBoundP (adversary.main pk) IsAdversaryHash qH)
    (hr : ∀ pk, IsQueryBoundP (adversary.main pk) IsAdversaryRequest r) :
    reasonForgeAdvantage adversary ≤
      q / ((2 ^ 127 : ℕ) : ℝ≥0∞) + (2 * (gameQueries qH r : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
        r * ((gameQueries qH r : ℝ≥0∞) / 2 ^ 95 + 2 * ENNReal.ofReal (Real.exp (-4000)))) :=
  reasonForgeAdvantage_le_bounded q hq adversary hbound hh hr

end EthLib.Cryptography.Xmss.Unforgeability

#print axioms XmssSecurity.Bridge.realGame_security
#print axioms EthLib.Cryptography.Xmss.Unforgeability.unforgeable
#print axioms EthLib.Cryptography.Xmss.Unforgeability.advantage_le_adversaryBudget
#print axioms EthLib.Cryptography.Xmss.Unforgeability.advantage_le_lifetime
#print axioms EthLib.Cryptography.Xmss.Unforgeability.multiAdvantage_le
#print axioms EthLib.Cryptography.Xmss.Unforgeability.reasonForgeAdvantage_le_add
#print axioms EthLib.Cryptography.Xmss.Unforgeability.reasonForgeAdvantage_le_bounded
#print axioms EthLib.Cryptography.Xmss.Unforgeability.reasonForgeAdvantage_le_exp
#print axioms EthLib.Cryptography.Xmss.Unforgeability.advantage_le_afterKeygen
#print axioms EthLib.Cryptography.Xmss.Unforgeability.advantage_le_afterKeygen_terms
#print axioms EthLib.Cryptography.Xmss.Unforgeability.advantage_le_afterKeygen_piecewise
#print axioms EthLib.Cryptography.Xmss.Unforgeability.advantage_le_afterKeygen_add_one
#print axioms EthLib.Cryptography.Xmss.Unforgeability.stronglyUnforgeable
#print axioms EthLib.Cryptography.Xmss.Unforgeability.stronglyUnforgeable_173
#print axioms EthLib.Cryptography.Xmss.Unforgeability.stronglyUnforgeable_randomPermutationModel
open EthLib.Cryptography.Xmss.Unforgeability in
#print axioms stronglyUnforgeable_randomPermutationModel_two_pow_ten
open EthLib.Cryptography.Xmss.Unforgeability in
#print axioms stronglyUnforgeable_randomPermutationModel_stateless
