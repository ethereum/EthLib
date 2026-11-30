module

public import EthLib.Cryptography.Proofs.Hash.Keccak.Duplex
public import EthLib.Cryptography.Proofs.Hash.Keccak.Transcript
public import EthLib.Cryptography.Proofs.Sponge.Duplex.RelabelPaths
public import EthLib.Cryptography.Proofs.Sponge.Duplex.Verifier

/-!
# Proofs: a verifier with Keccak-256 and duplexing calls, after an adversary of the permutation

An adversary asks Keccak-256 and a uniform permutation in place of Keccak-f[1600].

A verifier reads the adversary's output and transcript, then hashes and makes duplexing calls.

A call overwrites up to 16 lanes of the zero state or an earlier answer.

No permutation query follows a call.

An adversary of two random oracles, without coins, does at least as well, up to `N^2 / 2^510`.

After a run with the simulator, each hash of the returned transcript is the cached hash answer.

From no answer, each cached duplexing answer is the first forward answer at its input.

From no answer, when the adversary asks no hash, the cached hashes are those of the transcript.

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
      RunsWithSimulator duplexSimulator256 duplexSimInit256 adv adv' := by
  -- The new adversary comes from the generic bound, which picks it by maximizing.
  obtain ⟨adv', hadv', hle, hsupp⟩ := exists_prEvent_duplexRomRun_le
    isQueryBoundP_duplexSimulator256 duplexSimInit256 adv hQ V p
  -- The indifferentiability bound moves the game from the permutation to the random oracles.
  have h := (keccak256_prEvent_duplexGame_le (pure ()) (fun _ => duplexLoggedAdversary adv) _
    (fun _ z => hV z) hN p).1
  simp only [simulateQ_pure, pure_bind] at h
  exact ⟨adv', hadv', h.trans (add_le_add hle le_rfl), hsupp⟩

/-! ## The transcript and the cache after a run with the simulator -/

/-- **Each hash of the transcript is the random oracle's answer**, after a run with the simulator.

The adversary returns its transcript, and the random oracles start with any answers. -/
theorem keccak256_cache_eq_of_mem_transcriptPaths256 {γ : Type}
    (adv : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) γ)
    (c : (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State).QueryCache) {z}
    (hz : z ∈ support ((simulateQ
      (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State).romImpl
      (duplexAdversary duplexSimulator256 duplexSimInit256 (duplexLoggedAdversary adv))).run c))
    {msg : ByteArray} {d : Vector UInt8 DIGEST_LEN_256}
    (hmd : (msg, d) ∈ transcriptPaths256 z.1.2) : z.2 (.inl msg) = some d := by
  -- The run reads back as a run of the generic simulator over sponge states.
  --
  -- The lemma is named before it is destructured, which keeps its instances.
  have h := exists_mem_support_logged_of_duplexRelabelSim spongeEquiv.symm digestEquiv
    (duplexSimulator keccakPadding) duplexSimInit256 adv c hz
  obtain ⟨w, hw, hlog, hcache⟩ := h
  rw [Equiv.symm_symm] at hlog
  rw [mem_transcriptPaths256_iff, ← hlog] at hmd
  have hc := cache_eq_of_mem_transcriptPaths keccakPadding ((0, 0), 0) _ _ hw hmd
  rw [hcache, duplexCacheRelabel_inl, Option.map_eq_some_iff] at hc
  obtain ⟨d', hd', hd'₀⟩ := hc
  rw [hd', ← digestEquiv.symm.injective hd'₀]

/-- **The hashes of the transcript are the hash answers of the run.**

The adversary asks no hash itself, as an adversary of the coins and the permutation does.

The random oracles start with no answer. -/
theorem keccak256_cache_eq_iff_mem_transcriptPaths256 {γ : Type}
    (adv : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) γ)
    (hadv : IsQueryBoundP adv (fun t => t.isRight = true) 0) {z}
    (hz : z ∈ support ((simulateQ
      (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State).romImpl
      (duplexAdversary duplexSimulator256 duplexSimInit256 (duplexLoggedAdversary adv))).run ∅))
    {msg : ByteArray} {d : Vector UInt8 DIGEST_LEN_256} :
    z.2 (.inl msg) = some d ↔ (msg, d) ∈ transcriptPaths256 z.1.2 := by
  refine ⟨fun h => ?_, keccak256_cache_eq_of_mem_transcriptPaths256 adv ∅ hz⟩
  -- The run reads back as a run of the generic simulator over sponge states.
  have h := exists_mem_support_logged_of_duplexRelabelSim spongeEquiv.symm digestEquiv
    (duplexSimulator keccakPadding) duplexSimInit256 adv ∅ hz
  obtain ⟨w, hw, hlog, hcache⟩ := h
  rw [Equiv.symm_symm] at hlog
  -- The relabelled adversary asks no hash either.
  have hadv' := isQueryBoundP_mapLens_gameRelabelLens_isRight spongeEquiv.symm digestEquiv hadv
  rw [duplexCacheRelabel_empty] at hw
  rw [mem_transcriptPaths256_iff, ← hlog]
  refine (cache_eq_iff_mem_transcriptPaths keccakPadding ((0, 0), 0) _ hadv' hw).mp ?_
  rw [hcache, duplexCacheRelabel_inl, h]
  rfl

/-- **Each duplexing answer of the run is the first forward answer of the transcript.**

The random oracles start with no answer. -/
theorem keccak256_firstForward_eq_of_cache_eq {γ : Type}
    (adv : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) γ) {z}
    (hz : z ∈ support ((simulateQ
      (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State).romImpl
      (duplexAdversary duplexSimulator256 duplexSimInit256 (duplexLoggedAdversary adv))).run ∅))
    {x y : State} (hxy : z.2 (.inr x) = some y) : firstForward z.1.2 x = some y := by
  -- The run reads back as a run of the generic simulator over sponge states.
  have h := exists_mem_support_logged_of_duplexRelabelSim spongeEquiv.symm digestEquiv
    (duplexSimulator keccakPadding) duplexSimInit256 adv ∅ hz
  obtain ⟨w, hw, hlog, hcache⟩ := h
  rw [Equiv.symm_symm] at hlog
  rw [duplexCacheRelabel_empty] at hw
  -- The answer at `x`, read on sponge states, is a first forward answer there.
  have hw' : w.2 (.inr (spongeEquiv x)) = some (spongeEquiv y) := by
    rw [hcache, duplexCacheRelabel_inr, Equiv.symm_apply_apply, hxy]
    rfl
  have h := (cache_or_firstForward_of_cache_eq keccakPadding ((0, 0), 0) _ ∅ hw hw').resolve_left
    (by simp)
  rw [hlog, firstForward_map, Option.map_eq_some_iff] at h
  obtain ⟨y', hy', hyy'⟩ := h
  rwa [← spongeEquiv.injective hyy']

/-- **Each hash of the returned transcript is the random oracle's answer.**

It holds for each adversary of the oracles whose runs from no answer are runs with the simulator. -/
theorem keccak256_cache_eq_of_mem_transcriptPaths256_of_mem_support {γ : Type}
    (adv : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) γ)
    {adv' : OracleComp (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State)
      (γ × List (PermEntry State))}
    (h : RunsWithSimulator duplexSimulator256 duplexSimInit256 adv adv')
    {z} (hz : z ∈ support ((simulateQ
      (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State).randomOracle adv').run ∅))
    {msg : ByteArray} {d : Vector UInt8 DIGEST_LEN_256}
    (hmd : (msg, d) ∈ transcriptPaths256 z.1.2) : z.2 (.inl msg) = some d :=
  keccak256_cache_eq_of_mem_transcriptPaths256 adv ∅ (h z hz) hmd

/-- **The hashes of the returned transcript are the hash answers of the run.**

It holds for each adversary of the oracles whose runs from no answer are runs with the simulator.

The adversary of the game asks no hash itself. -/
theorem keccak256_cache_eq_iff_mem_transcriptPaths256_of_mem_support {γ : Type}
    (adv : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) γ)
    (hadv : IsQueryBoundP adv (fun t => t.isRight = true) 0)
    {adv' : OracleComp (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State)
      (γ × List (PermEntry State))}
    (h : RunsWithSimulator duplexSimulator256 duplexSimInit256 adv adv')
    {z} (hz : z ∈ support ((simulateQ
      (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State).randomOracle adv').run ∅))
    {msg : ByteArray} {d : Vector UInt8 DIGEST_LEN_256} :
    z.2 (.inl msg) = some d ↔ (msg, d) ∈ transcriptPaths256 z.1.2 :=
  keccak256_cache_eq_iff_mem_transcriptPaths256 adv hadv (h z hz)

/-- **Each duplexing answer is the first forward answer of the returned transcript.**

It holds for each adversary of the oracles whose runs from no answer are runs with the simulator. -/
theorem keccak256_firstForward_eq_of_cache_eq_of_mem_support {γ : Type}
    (adv : OracleComp (GameSpec State ByteArray (Vector UInt8 DIGEST_LEN_256)) γ)
    {adv' : OracleComp (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State)
      (γ × List (PermEntry State))}
    (h : RunsWithSimulator duplexSimulator256 duplexSimInit256 adv adv')
    {z} (hz : z ∈ support ((simulateQ
      (DuplexOracleSpec ByteArray (Vector UInt8 DIGEST_LEN_256) State).randomOracle adv').run ∅))
    {x y : State} (hxy : z.2 (.inr x) = some y) : firstForward z.1.2 x = some y :=
  keccak256_firstForward_eq_of_cache_eq adv (h z hz) hxy

end EthLib.Cryptography.Hash.Keccak
