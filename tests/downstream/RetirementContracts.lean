module

import EthLib.Cryptography.Proofs.Xmss.Unforgeability.AdversaryBudget
import EthLib.Cryptography.Proofs.Xmss.Unforgeability.AfterKeygen

open OracleComp OracleSpec
namespace EthLib.Cryptography.Xmss.Unforgeability
open EthLib.Cryptography.Xmss.Constants (LOG_LIFETIME)
open XmssSecurity (HashSpec)
open XmssSecurity.Bridge (keygenQueries)

example : SufCma.StronglyUnforgeable scheme (SufCma.randomOracleModel HashSpec)
    (2 ^ LOG_LIFETIME) 173 127 := stronglyUnforgeable_173

example : SufCma.StronglyUnforgeable scheme (SufCma.randomOracleModel HashSpec)
    (2 ^ LOG_LIFETIME) 318 127 := stronglyUnforgeable

/-- Recover the three-term public bound from the verifier reservation. -/
private theorem terms_from_fresh (q : Nat) (a : Adversary)
    (hb : SufCma.IsGameQueryBound scheme (SufCma.randomOracleModel HashSpec) a q) :
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) a ≤
      ((2 * (q - keyGenQueries) + 290 : Nat) : ENNReal) / ((2 ^ 128 : Nat) : ENNReal) +
        ((q - keyGenQueries : Nat) : ENNReal) / ((2 ^ 256 : Nat) : ENNReal) +
        ((q - 1 : Nat) : ENNReal) / ((2 ^ 256 : Nat) : ENNReal) := by
  have cost : keyGenQueries = keygenQueries := by rw [XmssSecurity.Bridge.keygenQueries_eq]; rfl
  rw [cost]
  refine (advantage_le_afterKeygen_fresh q a hb).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  let r := q - keygenQueries
  split
  · exact bot_le
  · have scale : (r : ENNReal) / ((2 ^ 127 : Nat) : ENNReal) =
        ((2 * r : Nat) : ENNReal) / ((2 ^ 128 : Nat) : ENNReal) := by
      rw [show (2 ^ 128 : Nat) = 2 * 2 ^ 127 by norm_num, Nat.cast_mul, Nat.cast_mul]
      exact (ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)).symm
    refine scale.le.trans (ENNReal.div_le_div_right ?_ _)
    exact_mod_cast (show 2 * r ≤ 2 * r + 290 by omega)

#check advantage_le_afterKeygen
#check advantage_le_afterKeygen_terms
#print axioms terms_from_fresh
end EthLib.Cryptography.Xmss.Unforgeability
