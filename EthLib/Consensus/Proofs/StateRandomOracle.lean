module

public import EthLib.Consensus.Containers.State
public import EthLib.Serialization.Proofs.Ssz.RandomOracle

/-!
# Proofs: two beacon states of one root at mainnet, in the random oracle model

An adversary wins with two different beacon states of one root, at a fork before Gloas.

The bound counts every hash of both roots and of their rehash.

Source: Bellare and Rogaway, "Random Oracles are Practical", CCS 1993, section 2.

<https://cseweb.ucsd.edu/~mihir/papers/ro.pdf>
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.RandomOracle
open OracleComp OracleSpec ENNReal

/-- Before Gloas, the root of a beacon state at mainnet takes at most 10516278374531 hashes.

That is the count at Fulu, 15 more than at Electra for the proposer lookahead.

The registry, of at most `2^40` validators, takes `9 * 2^40` of these hashes.

From Gloas the state holds progressive lists with no limit, so it has no count. -/
private theorem hashBound_beaconState_mainnet_le (beforeGloas : fork < .glamsterdam) :
    ∃ calls, (SszType.desc (BeaconState .mainnet fork)).hashBound = some calls ∧
      calls ≤ 10516278374531 := by
  have bounded : (SszType.desc (BeaconState .mainnet fork)).hashBound.any
      (· ≤ 10516278374531) = true := by
    cases fork <;> first | exact absurd beforeGloas (by decide) | decide +kernel
  rcases counted : (SszType.desc (BeaconState .mainnet fork)).hashBound with _ | calls
  · simp [counted] at bounded
  · exact ⟨calls, rfl, by simpa [counted] using bounded⟩

/-- Before Gloas, a win with two different states of one root at mainnet has a bounded probability.

The bound is `(q + 4 * n)^2 / 2^256`, with `n` the count 10516278374531 at Fulu.

That count bounds the hashes of the root of a state at every fork before Gloas.

The node hash is the random oracle, and the adversary makes at most `q` calls to it. -/
theorem prEvent_wins_beaconState_le_mainnet
    -- The fork of the states is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    -- An adversary that outputs two values for the beacon state at mainnet.
    (adversary : OracleComp (unifSpec + HashOracle) (Value × Value)) {q : Nat}
    -- The adversary makes at most `q` oracle calls, its private sampling aside.
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    -- The cache of the oracle starts empty, and each answer is 32 uniform bytes.
    Pr{let z ← (simulateQ HashOracle.romImpl
        (experiment (SszType.desc (BeaconState .mainnet fork)) adversary)).run ∅}[
      -- A win has probability at most `(q + 4 * 10516278374531)^2 / 2^256`.
      Wins (SszType.desc (BeaconState .mainnet fork)) z.1] ≤
      (q + 4 * 10516278374531 : Nat) *
        (((q + 4 * 10516278374531 : Nat) : ℝ≥0∞) / 2 ^ 256) := by
  obtain ⟨calls, counted, le⟩ := hashBound_beaconState_mainnet_le beforeGloas
  refine (prEvent_wins_le_of_adversary counted adversary hq).trans ?_
  gcongr
