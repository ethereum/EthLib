module

import EthLib.Cryptography.Proofs.Xmss.Unforgeability

/-! Downstream statement checks for the adversary that observes signing errors. -/

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography
open EthLib.Cryptography.Xmss.Unforgeability
open XmssSecurity (HashSpec)

example (q : ℕ) (hq : 1 ≤ q) (a : ReasonAdversary)
    (h : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) (hideReasons a) q) :
    reasonForgeAdvantage a ≤ q / ((2 ^ 127 : Nat) : ℝ≥0∞) + signingFailure a :=
  reasonForgeAdvantage_le_add q hq a h

example (q : ℕ) (hq : 1 ≤ q) (a : ReasonAdversary)
    (h : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) (hideReasons a) q)
    {qH r : ℕ} (hh : ∀ pk, IsQueryBoundP (a.main pk) IsAdversaryHash qH)
    (hr : ∀ pk, IsQueryBoundP (a.main pk) IsAdversaryRequest r) :
    reasonForgeAdvantage a ≤ q / ((2 ^ 127 : Nat) : ℝ≥0∞) +
      (gameQueries qH r : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2000)) :=
  reasonForgeAdvantage_le_exp q hq a h hh hr
