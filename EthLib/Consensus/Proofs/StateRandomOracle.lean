module

public import EthLib.Consensus.Containers.State
public import EthLib.Serialization.Proofs.Ssz.RandomOracle

/-!
# Proofs: two Electra beacon states of one root at mainnet, in the random oracle model

An adversary wins with two different states of one root, and the bound counts every hash.

Source: Bellare and Rogaway, "Random Oracles are Practical", CCS 1993, section 2, "Oracles".

<https://cseweb.ucsd.edu/~mihir/papers/ro.pdf>
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.RandomOracle
open OracleComp OracleSpec ENNReal

/-- At mainnet, the root of an Electra beacon state takes at most 10516278374516 hashes.

The registry, of at most `2^40` validators at 8 hashes each, makes most of them. -/
private theorem hashBound_beaconState_mainnet_pectra :
    (SszType.desc (BeaconState .mainnet .pectra)).hashBound = some 10516278374516 := by
  decide +kernel

/-- At mainnet, two Electra states of one root have probability at most `(q + 4 n)^2 / 2^256`.

Here `n` is 10516278374516, the count of hashes of the root of such a state. -/
theorem prEvent_wins_beaconState_le_mainnet_pectra
    -- An adversary that outputs two values for the Electra beacon state at mainnet.
    (adversary : OracleComp (unifSpec + HashOracle) (Value × Value)) {q : Nat}
    -- The adversary makes at most `q` oracle calls, its private sampling aside.
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    -- The cache of the oracle starts empty, and each answer is 32 uniform bytes.
    Pr{let z ← (simulateQ HashOracle.romImpl
        (experiment (SszType.desc (BeaconState .mainnet .pectra)) adversary)).run ∅}[
      -- A win has probability at most `(q + 4 * 10516278374516)^2 / 2^256`.
      Wins (SszType.desc (BeaconState .mainnet .pectra)) z.1] ≤
      (q + 4 * 10516278374516 : Nat) * (((q + 4 * 10516278374516 : Nat) : ℝ≥0∞) / 2 ^ 256) :=
  prEvent_wins_le_of_adversary hashBound_beaconState_mainnet_pectra adversary hq

end EthLib.Consensus
