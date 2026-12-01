module

public import EthLib.Cryptography.Proofs.Hash.Keccak.Sponge
public import EthLib.Cryptography.Proofs.Hash.Keccak.Unpad
public import EthLib.Cryptography.Proofs.Sponge.Replay

/-!
# Proofs: the Keccak-256 hashes whose paths the simulator roots in a transcript

The simulator replays a transcript of Keccak states, read as sponge states.

It simplifies Algorithm 3 of [Bertoni, Daemen, Peeters, Van Assche, Eurocrypt 2008][sponge], §4.3.

It unpads each path as bytes, and each hash it lists is Keccak-256 over the first forward answers.

It may miss a hash whose path meets an inverse query, comes out of order or shares a capacity.

[sponge]: https://keccak.team/files/SpongeIndifferentiability.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open EthLib.Cryptography.Sponge

/-- **Unpadding blocks of Keccak-256 is unpadding their bytes.** -/
theorem keccakPadding_unpad (β : List (BitVec 256 × BitVec 832)) :
    keccakPadding.unpad β = unpad RATE_256 (spongeBlocksBytes β) := by
  refine Option.ext fun m => ?_
  rw [Padding.unpad_eq_some_iff, unpad_eq_some_iff (by decide), ← spongeBlocksBytes_spongePad]
  exact spongeBlocksBytes_injective.eq_iff.symm

/-- **The Keccak-256 hashes whose paths the simulator roots, replaying a transcript.**

The transcript is read on sponge states, and the replay starts at the zero state.

Each message comes with the digest of the last state of its path.

The list is sound, not complete.

A path that meets an inverse query or comes out of order is not listed.

Nor is a path that shares its capacity with a later rooted state. -/
def transcriptPaths256 (log : List (PermEntry State)) :
    List (ByteArray × Vector UInt8 DIGEST_LEN_256) :=
  (transcriptPathsWith (fun β => unpad RATE_256 (spongeBlocksBytes β)) ((0, 0), 0)
    (log.map (PermEntry.map spongeEquiv))).map fun p => (p.1, digestEquiv p.2)

/-- **The Keccak-256 hashes of a transcript are the hashes that the sponge's transcript holds.**

The transcript is read on sponge states, and the digests as bytes. -/
theorem transcriptPaths256_eq (log : List (PermEntry State)) :
    transcriptPaths256 log =
      (transcriptPaths keccakPadding ((0, 0), 0) (log.map (PermEntry.map spongeEquiv))).map
        fun p => (p.1, digestEquiv p.2) := by
  rw [transcriptPaths256, transcriptPaths, funext keccakPadding_unpad]

/-- A hash is in a transcript exactly when it is in the sponge's transcript, its digest as bits. -/
theorem mem_transcriptPaths256_iff {log : List (PermEntry State)} {msg : ByteArray}
    {d : Vector UInt8 DIGEST_LEN_256} :
    (msg, d) ∈ transcriptPaths256 log ↔
      (msg, digestEquiv.symm d) ∈
        transcriptPaths keccakPadding ((0, 0), 0) (log.map (PermEntry.map spongeEquiv)) := by
  rw [transcriptPaths256_eq, List.mem_map]
  constructor
  · rintro ⟨⟨m, d₀⟩, hp, hpd⟩
    simp only [Prod.mk.injEq] at hpd
    obtain ⟨rfl, rfl⟩ := hpd
    rwa [Equiv.symm_apply_apply]
  · intro h
    exact ⟨_, h, by simp⟩

/-- A message with a digest is listed exactly when a rooted state has that digest.

The path of that state also unpads to the message. -/
theorem mem_transcriptPaths256_iff_exists_mem_chains {log : List (PermEntry State)}
    {m : ByteArray} {d : Vector UInt8 DIGEST_LEN_256} :
    (m, d) ∈ transcriptPaths256 log ↔
      ∃ p ∈ (SimState.replay ((0, 0), 0) (log.map (PermEntry.map spongeEquiv))).chains,
        unpad RATE_256 (spongeBlocksBytes p.2) = some m ∧ digestEquiv p.1.1.1 = d := by
  simp only [transcriptPaths256, transcriptPathsWith, SimState.pathsWith, List.mem_map,
    List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨p, hp, m', hu, rfl⟩, rfl, rfl⟩
    exact ⟨p, hp, hu, rfl⟩
  · rintro ⟨p, hp, hu, rfl⟩
    exact ⟨_, ⟨p, hp, m, hu, rfl⟩, rfl, rfl⟩

/-- Reading a transcript on sponge states reads its first forward answers on them. -/
private theorem firstForward_map_spongeEquiv (log : List (PermEntry State)) :
    (fun x => spongeEquiv <$> firstForward log (spongeEquiv.symm x)) =
      firstForward (log.map (PermEntry.map spongeEquiv)) := by
  funext x
  rw [← spongeEquiv.apply_symm_apply x, firstForward_map, Equiv.apply_symm_apply]
  rfl

/-- **Each hash of a transcript is Keccak-256 over its first forward answers.** -/
theorem keccak256With_firstForward_eq_of_mem_transcriptPaths256 {log : List (PermEntry State)}
    {msg : ByteArray} {d : Vector UInt8 DIGEST_LEN_256} (h : (msg, d) ∈ transcriptPaths256 log) :
    keccak256With (firstForward log) msg = some d := by
  rw [mem_transcriptPaths256_iff] at h
  simp only [transcriptPaths, transcriptPathsWith, SimState.pathsWith, List.mem_filterMap,
    Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨s, β⟩, hmem, m', hu, rfl, hd⟩ := h
  -- The path of the rooted state is the padding of the message.
  have hpad : keccakPadding.pad m' = β := (keccakPadding.unpad_eq_some_iff _ _).mp hu
  rw [keccak256With_eq_sponge, firstForward_map_spongeEquiv, sponge, hpad,
    absorbAll_firstForward_of_mem_replay _ _ hmem]
  change some (digestEquiv s.1.1) = some d
  rw [hd, Equiv.apply_symm_apply]

/-- **Each hash of a transcript is Keccak-256 over each extension of its first forward answers.** -/
theorem keccak256Over_eq_of_mem_transcriptPaths256 {π : State → State}
    {log : List (PermEntry State)} (hπ : ∀ x y, firstForward log x = some y → π x = y)
    {msg : ByteArray} {d : Vector UInt8 DIGEST_LEN_256} (h : (msg, d) ∈ transcriptPaths256 log) :
    keccak256Over π msg = d := by
  have h1 := keccak256With_firstForward_eq_of_mem_transcriptPaths256 h
  rw [keccak256With_eq_sponge, sponge] at h1
  simp only [Option.map_eq_map, Option.map_eq_some_iff] at h1
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := h1
  -- The first forward answers extend to `π`, read on sponge states.
  have hmono := absorbAll_eq_some_of_forall_eq_some
    (g := fun x => some (spongeEquiv (π (spongeEquiv.symm x))))
    (fun x y hxy => by
      simp only [Option.map_eq_some_iff] at hxy
      obtain ⟨y', hy', rfl⟩ := hxy
      rw [hπ _ _ hy']) _ _ _ ht
  have hpure := absorbAll_pure (m := Option) (fun x => spongeEquiv (π (spongeEquiv.symm x)))
    ((0, 0), 0) (keccakPadding.pad msg)
  change absorbAll (fun x => (pure _ : Option _)) _ _ = _ at hmono
  rw [hpure, Option.pure_def, Option.some_inj] at hmono
  show Id.run (keccak256With (fun S => pure (π S)) msg) = _
  rw [keccak256With_eq_sponge, sponge]
  simp only [map_pure, Id.run_map]
  rw [hmono]

end EthLib.Cryptography.Hash.Keccak
