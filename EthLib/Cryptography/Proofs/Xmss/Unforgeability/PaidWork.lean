module

public import EthLib.Cryptography.Proofs.Xmss.Unforgeability.Game
import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.CappedExactFirstLaneBound
import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.VerifierCost

/-!
# Strong forgery after paying for leanXMSS key generation

Both bounds charge every hash call in the stateful game.

Source: the leanXMSS specification draft, section "Security".
-/

public section

open OracleComp ENNReal

namespace XmssSecurity

open CappedChain

/-- Bound both model forgery events with the same budget after key generation. -/
private theorem postKeygen_twoLane_le (r : Nat) (small : r < 2 ^ 127) (a : Adversary)
    (budget : HasAfterKeygenHashQueryBound Concrete.scheme a r) :
    forgeAdvantage Concrete.scheme a ≤
      ((2 * r + 290 : Nat) : ENNReal) / ((2 ^ 128 : Nat) : ENNReal) := by
  have first := sourceWinningExactFirstLane_probability_le r a budget
  rw [← cappedExactFirstLane_probability_eq_sourceGlobalExact] at first
  have second := hasSecondLaneBound_of_hashQueryBound r a budget small
  refine (capped_forgeAdvantage_le_exactFirstLane_add_secondLane a).trans
    ((add_le_add first second).trans ?_)
  -- The first event allows 290 extra probes: one per chain plus four digit positions per chain.
  rw [← ENNReal.add_div]
  apply ENNReal.div_le_div _ le_rfl
  exact_mod_cast (show r + forgeryProbeCount + r ≤ 2 * r + 290 by
    simp only [forgeryProbeCount, numChains, chainLength, winternitzBits]
    omega)

end XmssSecurity

namespace EthLib.Cryptography.Xmss.Unforgeability

open XmssSecurity (HashSpec)
open XmssSecurity.Bridge (keygenQueries)

/-- Below 172 calls after key generation, only the two seed-guess terms remain. -/
theorem advantage_postKeygen_piecewise (q : Nat) (a : Adversary)
    (budget : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) a q) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) a ≤
      (if q - 13_434_881 < 172 then 0 else
        ((2 * (q - 13_434_881) + 290 : Nat) : ENNReal) / ((2 ^ 128 : Nat) : ENNReal)) +
        ((q - 13_434_881 : Nat) : ENNReal) / ((2 ^ 256 : Nat) : ENNReal) +
        ((q - 1 : Nat) : ENNReal) / ((2 ^ 256 : Nat) : ENNReal) := by
  rw [advantage_eq, ← XmssSecurity.Bridge.keygenQueries_eq]
  have keyCost := XmssSecurity.Bridge.keygenQueries_eq
  by_cases small : q - keygenQueries < 2 ^ 127
  · have hq : q < 2 ^ 256 := by omega
    have realBudget := hashQueryBound_realGame a q budget
    have seeded := XmssSecurity.Bridge.seededBudget a q hq realBudget
    have remaining := XmssSecurity.Bridge.afterKeygenBudget a q hq seeded
    -- Replacing the seeds costs two terms; the model uses the remaining calls.
    refine (XmssSecurity.Bridge.realGame_le_model q hq a realBudget).trans
      (add_le_add (add_le_add ?_ le_rfl) le_rfl)
    split_ifs with belowVerifier
    · -- Verification can reject early, but acceptance costs 172 calls.
      exact (XmssSecurity.forgeAdvantage_zero_of_afterKeygenHashQueryBound_lt
        _ _ remaining belowVerifier).le
    · exact XmssSecurity.postKeygen_twoLane_le _ small _ remaining
  · -- At this budget the model term alone is at least one.
    have enough : ¬ q - keygenQueries < 172 := by omega
    simp only [enough, ↓reduceIte]
    refine (prEvent_le_one _).trans (le_trans ?_
      ((le_add_right (le_refl _)).trans (le_add_right (le_refl _))))
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast (show 2 ^ 128 ≤ 2 * (q - keygenQueries) + 290 by omega)

/-- The forgery bound is `(r + 146) / 2^127` for `r` calls left after key generation. -/
theorem advantage_postKeygen_146 (q : Nat) (a : Adversary)
    (budget : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) a q) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) a ≤
      ((q - 13_434_881 + 146 : Nat) : ENNReal) / ((2 ^ 127 : Nat) : ENNReal) := by
  let r := q - 13_434_881
  by_cases nontrivial : r + 146 < 2 ^ 127
  · have hq : q ≤ 2 ^ 128 := by dsimp [r] at nontrivial; omega
    have hr : r ≤ 2 ^ 128 := by omega
    have model : (if r < 172 then 0 else
        ((2 * r + 290 : Nat) : ENNReal) / ((2 ^ 128 : Nat) : ENNReal)) ≤
        ((2 * r + 290 : Nat) : ENNReal) / ((2 ^ 128 : Nat) : ENNReal) := by
      split
      · exact zero_le
      · exact le_rfl
    -- Each seed-guess term costs at most one unit of `2^-128`.
    refine (advantage_postKeygen_piecewise q a budget).trans
      ((add_le_add (add_le_add model (XmssSecurity.Bridge.guesses_le hr))
        (XmssSecurity.Bridge.guesses_le (by omega))).trans ?_)
    rw [← ENNReal.add_div, ← ENNReal.add_div]
    have numerator : ((2 * r + 290 : Nat) : ENNReal) + 1 + 1 =
        ((2 * (r + 146) : Nat) : ENNReal) := by
      exact_mod_cast (show 2 * r + 290 + 1 + 1 = 2 * (r + 146) by omega)
    rw [numerator, show (2 ^ 128 : Nat) = 2 * 2 ^ 127 by norm_num, Nat.cast_mul, Nat.cast_mul]
    exact (ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)).le
  · -- A forgery probability is at most one for every game.
    rw [advantage_eq]
    refine (prEvent_le_one _).trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast (Nat.le_of_not_lt nontrivial)

end EthLib.Cryptography.Xmss.Unforgeability
