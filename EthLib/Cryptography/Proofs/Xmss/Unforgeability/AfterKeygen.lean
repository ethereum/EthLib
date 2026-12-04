module

public import EthLib.Cryptography.Proofs.Xmss.Unforgeability.Game
public import EthLib.Cryptography.Proofs.Xmss.Unforgeability.SeedHops

/-!
# Proofs: strong forgery after paying for leanXMSS key generation

Every bound here takes a budget `q` on every hash call of the stateful game.

They subtract the calls of key generation, `K = 13,434,881`, before charging the rest.

The rest is `r = q - K`.

An accepting verification makes `172` of those calls.

So the model term is `0` below `172` and `r / 2^127` from there on.

`XmssSecurity.VerifierReserve.forgeAdvantage_le_afterKeygen` proves that term.

Replacing the two seeds adds `r / 2^256` and `(q - 1) / 2^256`.

Source: the leanXMSS specification draft, section "Security".
-/

public section

open OracleComp ENNReal

namespace EthLib.Cryptography.Xmss.Unforgeability

open XmssSecurity (HashSpec)
open XmssSecurity.Bridge (keygenQueries)

/-- The two names of the key-generation cost agree. -/
private theorem keyGenQueries_eq_keygenQueries : keyGenQueries = keygenQueries := by
  rw [XmssSecurity.Bridge.keygenQueries_eq]
  rfl

/-- The forgery bound with its three terms, for `r = q - K` calls left after key generation.

The model term is `0` below the verifier's `172` calls and `r / 2^127` from there on. -/
theorem advantage_le_afterKeygen_piecewise (q : Nat) (a : Adversary)
    (hb : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) a q) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) a ≤
      (if q - keyGenQueries < 172 then 0 else
        ((q - keyGenQueries : Nat) : ℝ≥0∞) / ((2 ^ 127 : Nat) : ℝ≥0∞)) +
        ((q - keyGenQueries : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) +
        ((q - 1 : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞) := by
  rw [advantage_eq, keyGenQueries_eq_keygenQueries]
  have hk := XmssSecurity.Bridge.keygenQueries_eq
  by_cases small : q - keygenQueries < 2 ^ 127
  · have hq : q < 2 ^ 256 := by omega
    have hr := hashQueryBound_realGame a q hb
    have hs := XmssSecurity.Bridge.seededBudget a q hq hr
    -- Replacing the seeds costs two terms; the model uses the remaining calls.
    exact (XmssSecurity.Bridge.realGame_le_model q hq a hr).trans
      (add_le_add (add_le_add (XmssSecurity.VerifierReserve.forgeAdvantage_le_afterKeygen _ _
        (XmssSecurity.Bridge.afterKeygenBudget a q hq hs)) le_rfl) le_rfl)
  · -- At this budget the model term alone is at least one.
    have hpos : ¬ q - keygenQueries < 172 := by omega
    simp only [hpos, ↓reduceIte]
    refine (prEvent_le_one _).trans (le_trans ?_
      ((le_add_right (le_refl _)).trans (le_add_right (le_refl _))))
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast (show 2 ^ 127 ≤ q - keygenQueries by omega)

/-- The forgery bound is `(q - K + 1) / 2^127`, where `K` counts key generation's calls.

The two seed terms cost at most one unit of `2^-128` each while the bound is below one. -/
theorem advantage_le_afterKeygen_add_one (q : Nat) (a : Adversary)
    (hb : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) a q) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) a ≤
      ((q - keyGenQueries + 1 : Nat) : ℝ≥0∞) / ((2 ^ 127 : Nat) : ℝ≥0∞) := by
  rw [keyGenQueries_eq_keygenQueries]
  let r := q - keygenQueries
  have hk := XmssSecurity.Bridge.keygenQueries_eq
  by_cases h : r + 1 < 2 ^ 127
  · have hr : r ≤ 2 ^ 128 := by omega
    have hq : q - 1 ≤ 2 ^ 128 := by dsimp [r] at h; omega
    have piece : (if r < 172 then 0 else
        (r : ℝ≥0∞) / ((2 ^ 127 : Nat) : ℝ≥0∞)) ≤
        (r : ℝ≥0∞) / ((2 ^ 127 : Nat) : ℝ≥0∞) := by
      split
      · exact bot_le
      · exact le_rfl
    have piecewise := advantage_le_afterKeygen_piecewise q a hb
    rw [keyGenQueries_eq_keygenQueries] at piecewise
    refine piecewise.trans
      ((add_le_add (add_le_add piece (XmssSecurity.Bridge.guesses_le hr))
        (XmssSecurity.Bridge.guesses_le hq)).trans ?_)
    change (r : ℝ≥0∞) / ↑(2 ^ 127 : Nat) + _ + _ ≤ ↑(r + 1) / ↑(2 ^ 127 : Nat)
    rw [Nat.cast_add, Nat.cast_one, ENNReal.add_div, add_assoc]
    apply add_le_add_right
    -- Two units of `2^-128` are one unit of `2^-127`.
    rw [← ENNReal.add_div, show (2 ^ 128 : Nat) = 2 * 2 ^ 127 by norm_num, Nat.cast_mul,
      show (1 : ℝ≥0∞) + 1 = 2 * 1 by norm_num]
    exact (ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)).le
  · -- A forgery probability is at most one for every game.
    rw [advantage_eq]
    refine (prEvent_le_one _).trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num))
      (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast (Nat.le_of_not_lt h)

/-- The forgery bound is `(2b + 290) / 2^128 + b / 2^256 + (q - 1) / 2^256`, for `b` calls left. -/
theorem advantage_le_afterKeygen_terms (q : Nat) (a : Adversary)
    (budget : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) a q) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) a ≤
      ((2 * (q - keyGenQueries) + 290 : Nat) : ENNReal) / ((2 ^ 128 : Nat) : ENNReal) +
        ((q - keyGenQueries : Nat) : ENNReal) / ((2 ^ 256 : Nat) : ENNReal) +
        ((q - 1 : Nat) : ENNReal) / ((2 ^ 256 : Nat) : ENNReal) := by
  rw [keyGenQueries_eq_keygenQueries]
  have piecewise := advantage_le_afterKeygen_piecewise q a budget
  rw [keyGenQueries_eq_keygenQueries] at piecewise
  refine piecewise.trans
    (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  split
  · exact bot_le
  · -- `r / 2^127` is `2r / 2^128`.
    rw [show (2 ^ 128 : Nat) = 2 * 2 ^ 127 by norm_num, Nat.cast_mul,
      ← ENNReal.mul_div_mul_left ((q - keygenQueries : Nat) : ℝ≥0∞) _
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
    refine ENNReal.div_le_div_right ?_ _
    exact_mod_cast (show 2 * (q - keygenQueries) ≤ 2 * (q - keygenQueries) + 290 by omega)

/-- The forgery bound is `(q - K + 146) / 2^127`, where `K` counts key generation's calls. -/
theorem advantage_le_afterKeygen (q : Nat) (a : Adversary)
    (budget : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) a q) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) a ≤
      ((q - keyGenQueries + 146 : Nat) : ENNReal) / ((2 ^ 127 : Nat) : ENNReal) :=
  (advantage_le_afterKeygen_add_one q a budget).trans (ENNReal.div_le_div_right
    (by exact_mod_cast (show q - keyGenQueries + 1 ≤ q - keyGenQueries + 146 by omega)) _)

end EthLib.Cryptography.Xmss.Unforgeability
