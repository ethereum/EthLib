module

public import EthLib.Cryptography.Proofs.Xmss.Unforgeability.Game
public import EthLib.Cryptography.Proofs.Xmss.Unforgeability.SeedHops
import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.CappedExactFirstLaneBound

/-!
# Proofs: strong forgery after paying for leanXMSS key generation

Both bounds take a budget on every hash call of the stateful game.

They subtract the calls of key generation before charging the rest.

Source: the leanXMSS specification draft, section "Security".
-/

public section

open OracleComp ENNReal

namespace XmssSecurity

open CappedChain

/-- Bound both model forgery events with the same budget after key generation. -/
private theorem afterKeygen_twoLane_le (r : Nat) (small : r < 2 ^ 127) (a : Adversary)
    (budget : HasAfterKeygenHashQueryBound Concrete.scheme a r) :
    forgeAdvantage Concrete.scheme a ≤
      ((2 * r + 290 : Nat) : ENNReal) / ((2 ^ 128 : Nat) : ENNReal) := by
  have first := sourceWinningExactFirstLane_probability_le r a budget
  rw [← cappedExactFirstLane_probability_eq_sourceGlobalExact] at first
  have second := hasSecondLaneBound_of_hashQueryBound r a budget small
  refine (capped_forgeAdvantage_le_exactFirstLane_add_secondLane a).trans
    ((add_le_add first second).trans ?_)
  -- The first event allows 290 extra probes: one per chain, and one per position of each chain.
  rw [← ENNReal.add_div]
  apply ENNReal.div_le_div _ le_rfl
  exact_mod_cast (show r + forgeryProbeCount + r ≤ 2 * r + 290 by
    simp only [forgeryProbeCount, numChains, chainLength, winternitzBits]
    omega)

end XmssSecurity

namespace EthLib.Cryptography.Xmss.Unforgeability

open XmssSecurity (HashSpec)
open XmssSecurity.Bridge (keygenQueries)

/-- The two names of the key-generation cost agree. -/
private theorem keyGenQueries_eq_keygenQueries : keyGenQueries = keygenQueries := by
  rw [XmssSecurity.Bridge.keygenQueries_eq]
  rfl

/-- The forgery bound is `(2b + 290) / 2^128 + b / 2^256 + (q - 1) / 2^256`, for `b` calls left. -/
theorem advantage_le_afterKeygen_terms (q : Nat) (a : Adversary)
    (budget : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) a q) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) a ≤
      ((2 * (q - keyGenQueries) + 290 : Nat) : ENNReal) / ((2 ^ 128 : Nat) : ENNReal) +
        ((q - keyGenQueries : Nat) : ENNReal) / ((2 ^ 256 : Nat) : ENNReal) +
        ((q - 1 : Nat) : ENNReal) / ((2 ^ 256 : Nat) : ENNReal) := by
  rw [advantage_eq, keyGenQueries_eq_keygenQueries]
  have keyCost := XmssSecurity.Bridge.keygenQueries_eq
  by_cases small : q - keygenQueries < 2 ^ 127
  · have hq : q < 2 ^ 256 := by omega
    have realBudget := hashQueryBound_realGame a q budget
    have seeded := XmssSecurity.Bridge.seededBudget a q hq realBudget
    have remaining := XmssSecurity.Bridge.afterKeygenBudget a q hq seeded
    -- Replacing the seeds costs two terms; the model uses the remaining calls.
    exact (XmssSecurity.Bridge.realGame_le_model q hq a realBudget).trans
      (add_le_add (add_le_add (XmssSecurity.afterKeygen_twoLane_le _ small _ remaining) le_rfl)
        le_rfl)
  · -- At this budget the model term alone is at least one.
    refine (prEvent_le_one _).trans (le_trans ?_
      ((le_add_right (le_refl _)).trans (le_add_right (le_refl _))))
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast (show 2 ^ 128 ≤ 2 * (q - keygenQueries) + 290 by omega)

/-- The forgery bound is `(q - K + 146) / 2^127`, where `K` counts key generation's calls. -/
theorem advantage_le_afterKeygen (q : Nat) (a : Adversary)
    (budget : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) a q) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) a ≤
      ((q - keyGenQueries + 146 : Nat) : ENNReal) / ((2 ^ 127 : Nat) : ENNReal) := by
  let r := q - keyGenQueries
  by_cases nontrivial : r + 146 < 2 ^ 127
  · have hK : keyGenQueries = 13_434_881 := rfl
    have hq : q - 1 ≤ 2 ^ 128 := by dsimp [r] at nontrivial; omega
    have hr : r ≤ 2 ^ 128 := by omega
    -- Each seed-guess term costs at most one unit of `2^-128`.
    refine (advantage_le_afterKeygen_terms q a budget).trans
      ((add_le_add (add_le_add le_rfl (XmssSecurity.Bridge.guesses_le hr))
        (XmssSecurity.Bridge.guesses_le hq)).trans ?_)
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
