module

public import EthLib.Cryptography.Proofs.Hash.Keccak.Duplex
public import EthLib.Cryptography.Proofs.Sponge.Duplex.Verifier

/-!
# Proofs: a verifier with Keccak-256 and duplexing calls, after an adversary of the permutation

An adversary asks Keccak-256 and a uniform permutation in place of Keccak-f[1600].

A verifier reads the adversary's output and transcript, then hashes and makes duplexing calls.

A call overwrites up to 16 lanes of the zero state or an earlier answer.

No permutation query follows a call.

An adversary of two random oracles, without coins, does at least as well, up to `N^2 / 2^510`.

Overwriting is absorbing, as in the mode Overwrite of [Bertoni et al., SAC 2011][duplex], §6.2.

[duplex]: https://keccak.team/files/SpongeDuplex.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open OracleComp OracleSpec ENNReal EthLib.Cryptography.LazyPermutation
  EthLib.Cryptography.Indifferentiability EthLib.Cryptography.Sponge

/-- The Keccak-256 simulator with duplexing calls asks the random oracles at most once per call. -/
theorem isQueryBoundP_duplexSimulator256 (t : (PermSpec State).Domain)
    (s : SimState (BitVec 256) (BitVec 832) (BitVec 512)) :
    IsQueryBoundP ((duplexSimulator256 t).run s) (·.isRight = true) 1 :=
  isQueryBoundP_duplexRelabelSim _ _ (isQueryBoundP_duplexSimulator keccakPadding) t s

/-- **A Keccak-256 verifier with the duplex discipline moves to the random-oracle model.**

An event of the game is at most `N^2 / 2^510` more likely than against an adversary of the oracles.

`N` bounds the cost of the game, and `Q` the calls of the adversary.

That adversary flips no coin and asks at most `Q` queries.

Each outcome of its run is an outcome of the adversary with the simulator.

It is chosen by maximizing, so it need not be efficient. -/
theorem keccak256_exists_prEvent_duplexVerifierGame_le {γ β : Type}
    (adv : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) γ) {Q : ℕ}
    (hQ : WithinCost (fun _ => 1) adv Q)
    (V : γ × List (PermEntry State) →
      OracleComp (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State) β)
    (hV : ∀ z, DuplexCallsRom IsDuplexCall256
      (liftComp (V z) (DuplexRomSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State)) [])
    {N : ℕ} (hN : WithinDuplexCost keccak256Cost (duplexVerifierGame adv V) N)
    (p : β → Prop) :
    ∃ adv' : OracleComp (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State)
        (γ × List (PermEntry State)),
      adv'.IsTotalQueryBound Q ∧
      Pr{let z ← duplexRealRun keccak256Over (duplexVerifierGame adv V)}[p z] ≤
        Pr{let z ← duplexRomExperiment adv' V}[p z] + (N ^ 2 : ℝ≥0∞) / 2 ^ 510 ∧
      ∀ z ∈ support ((simulateQ
          (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State).randomOracle
          adv').run ∅),
        z ∈ support ((simulateQ
          (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State).romImpl
          (duplexAdversary duplexSimulator256 duplexSimInit256
            (duplexLoggedAdversary adv))).run ∅) := by
  -- The new adversary comes from the generic bound, which picks it by maximizing.
  obtain ⟨adv', hadv', hle, hsupp⟩ := exists_prEvent_duplexRomRun_le
    isQueryBoundP_duplexSimulator256 duplexSimInit256 adv hQ V p
  -- The indifferentiability bound moves the game from the permutation to the random oracles.
  have h := (keccak256_prEvent_duplexGame_le (pure ()) (fun _ => duplexLoggedAdversary adv) _
    (fun _ z => hV z) hN p).1
  simp only [simulateQ_pure, pure_bind] at h
  exact ⟨adv', hadv', h.trans (add_le_add hle le_rfl), hsupp⟩

end EthLib.Cryptography.Hash.Keccak
