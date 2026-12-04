module

import EthLib.Cryptography.Proofs.Xmss.Unforgeability.Game
import EthLib.Cryptography.Proofs.Xmss.Unforgeability.AdversaryBudget
import EthLib.Cryptography.Proofs.Xmss.Unforgeability.Permutation
import EthLib.Cryptography.Proofs.Xmss.Unforgeability.Stateless
import EthLib.Cryptography.Proofs.Xmss.Unforgeability.MultiKey

namespace EthLib.Cryptography.Xmss.Unforgeability

open EthLib.Cryptography.Xmss.Constants

example : SufCma.StronglyUnforgeableAllCalls scheme
    (SufCma.randomOracleModel XmssSecurity.HashSpec) 127 := unforgeable

example : SufCma.StronglyUnforgeable scheme (SufCma.randomOracleModel XmssSecurity.HashSpec)
    (2 ^ LOG_LIFETIME) 318 127 := stronglyUnforgeable

example : SufCma.StronglyUnforgeable schemeRpm
    (SufCma.randomPermutationModel EthLib.Cryptography.Hash.Keccak.State)
    (2 ^ LOG_LIFETIME) 319 127 := stronglyUnforgeable_randomPermutationModel

open OracleComp OracleSpec ENNReal
open XmssSecurity (HashSpec)
open EthLib.Cryptography.Hash.Keccak (State)
open EthLib.Cryptography.LazyPermutation (PermSpec)

example (adversary : SufCma.Adversary (PermSpec State) SignRequest Message PublicKey Signature) :
    SufCma.advantage schemeRpmStateless (SufCma.randomPermutationModel State) adversary =
      SufCma.advantage schemeRpm (SufCma.randomPermutationModel State) adversary :=
  advantage_schemeRpmStateless adversary

example : SufCma.StronglyUnforgeable schemeRpmStateless (SufCma.randomPermutationModel State)
    (2 ^ LOG_LIFETIME) 319 127 := stronglyUnforgeable_randomPermutationModel_stateless

example {N : ℕ} (adversary : MultiAdversary N) {qH r : ℕ}
    (hh : ∀ pks, IsQueryBoundP (adversary.main pks)
      (SufCma.IsAdversaryHash HashSpec (Fin N × SignRequest) Signature) qH)
    (hr : ∀ pks, IsQueryBoundP (adversary.main pks)
      (SufCma.IsAdversaryRequest HashSpec (Fin N × SignRequest) Signature) r) :
    SufCma.multiAdvantage scheme (SufCma.randomOracleModel HashSpec) adversary ≤
      N * ((multiGameQueries N qH r : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 127) :=
  multiAdvantage_le adversary hh hr

example (N qH r : ℕ) :
    multiGameQueries N qH r = N * keyGenQueries + (qH + r * requestQueries) + verifyQueries := rfl

#print axioms advantage_schemeRpmStateless
#print axioms stronglyUnforgeable_randomPermutationModel_stateless
#print axioms multiAdvantage_le
#print axioms unforgeable
#print axioms stronglyUnforgeable
#print axioms stronglyUnforgeable_randomPermutationModel

end EthLib.Cryptography.Xmss.Unforgeability
