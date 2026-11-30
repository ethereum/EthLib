module

public import EthLib.Cryptography.Proofs.Sphincs.Unforgeability
public import EthLib.Cryptography.Proofs.Sphincs.QueryBound
public import EthLib.Cryptography.Proofs.Sphincs.Unforgeability.HonestQueries
public import EthLib.Cryptography.Proofs.HashSig.Permutation

/-!
# Proofs: leanSPHINCS in the random-permutation model

The step from the random oracle is EthLib's weaker version of Theorem 2 of [Bertoni et al.][sponge], §4.3.

`H` is Keccak-256 over a random permutation of the Keccak state, whose inverse is an oracle too.

The adversary is charged for its own calls of the permutation and its inverse only.

The bound is that of the random-oracle model plus one unit `2^-127`.

[sponge]: https://keccak.team/files/SpongeIndifferentiability.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Sphincs.Unforgeability.Bridge

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Sphincs.Constants
open EthLib.Cryptography.Hash.Keccak (State keccak256With keccakF)
open EthLib.Cryptography.LazyPermutation (PermSpec forward)
open EthLib.Cryptography.HashSig (HashSpec OracleWorld keccakImpl blockCost
  simulateQ_keccakImpl_liftM_prob simulateQ_keccakImpl_queryH isChargeBound_queryH
  isChargeBound_keccak256With_forward)
open PFunctor.FreeM (IsChargeBound isChargeBound_map_iff')

/-- The algorithms lift to the game's oracles with `H`, since lifting keeps `pure` and `bind`. -/
private theorem liftM_keyGenWith_signWith_verifyWith :
    (∀ seed, (liftM (keyGenWith H seed) : OracleComp OracleWorld _) =
      keyGenWith (fun x => liftM (H x)) seed) ∧
    (∀ sk msg, (liftM (signWith H sk msg) : OracleComp OracleWorld _) =
      signWith (fun x => liftM (H x)) sk msg) ∧
    (∀ pk msg sig, (liftM (verifyWith H pk msg sig) : OracleComp OracleWorld _) =
      verifyWith (fun x => liftM (H x)) pk msg sig) :=
  have map_pure := fun {β : Type} (b : β) =>
    (_root_.liftM_pure b : (liftM (pure b : OracleComp HashSpec β) :
      OracleComp OracleWorld β) = pure b)
  have map_bind := fun {β γ : Type} (x : OracleComp HashSpec β)
      (f : β → OracleComp HashSpec γ) =>
    (_root_.liftM_bind x f : (liftM (x >>= f) : OracleComp OracleWorld γ) = _)
  ⟨keyGenWith_map_monad _ map_pure map_bind H, signWith_map_monad _ map_pure map_bind H,
    verifyWith_map_monad _ map_pure map_bind H⟩

/-- leanSPHINCS with `H` Keccak-256 over a random permutation of the Keccak state.

`H` makes one forward call of the permutation per block of its input.

The rule of use is the scheme's: at most `2^30` signing requests.

With Keccak-f[1600] as the permutation, its algorithms are EthLib's. -/
noncomputable def schemeRpm :
    SufCma.Scheme (PermSpec State) Message Message PublicKey SecretKey Signature :=
  { scheme with
    keyGen := liftM sampleSeed >>= fun seed =>
      Prod.swap <$> keyGenWith (keccak256With forward) seed
    sign := fun sk message => (fun answer => (answer, sk)) <$>
      (Except.toOption <$> signWith (keccak256With forward) sk message)
    verify := fun pk message signature =>
      verifyWith (keccak256With forward) pk message signature }

/-- EthLib's hash is Keccak-256 with Keccak-f[1600] as the permutation. -/
theorem hashId_eq_keccak256With_keccakF :
    hashId = keccak256With fun S => (pure (keccakF S) : Id State) :=
  rfl

/-- With Keccak-f[1600] as the permutation, key generation is EthLib's. -/
theorem keyGen_eq_keyGenWith_keccakF (seed : Seed) :
    keyGen seed =
      (keyGenWith (keccak256With fun S => (pure (keccakF S) : Id State)) seed).run := by
  rw [← hashId_eq_keccak256With_keccakF]
  rfl

/-- With Keccak-f[1600] as the permutation, signing is EthLib's. -/
theorem sign_eq_signWith_keccakF (sk : SecretKey) (message : Message) :
    sign sk message =
      (signWith (keccak256With fun S => (pure (keccakF S) : Id State)) sk message).run := by
  rw [← hashId_eq_keccak256With_keccakF]
  rfl

/-- With Keccak-f[1600] as the permutation, verification is EthLib's. -/
theorem verify_eq_verifyWith_keccakF (pk : PublicKey) (message : Message)
    (signature : Signature) :
    verify pk message signature =
      (verifyWith (keccak256With fun S => (pure (keccakF S) : Id State)) pk message
        signature).run := by
  rw [← hashId_eq_keccak256With_keccakF]
  rfl

/-- The scheme over the permutation is the scheme with each hash query run as Keccak-256. -/
theorem schemeRpm_eq_mapOracles : schemeRpm = scheme.mapOracles keccakImpl := by
  -- Running the hash queries keeps `pure` and `bind`, and sends `H` to Keccak-256.
  let φ : ∀ {β : Type}, OracleComp HashSpec β → OracleComp (unifSpec + PermSpec State) β :=
    fun x => simulateQ keccakImpl (liftM x : OracleComp OracleWorld _)
  have map_pure : ∀ {β : Type} (b : β), φ (pure b) = pure b := fun b => by
    simp only [φ, _root_.liftM_pure, simulateQ_pure]
  have map_bind : ∀ {β γ : Type} (x : OracleComp HashSpec β)
      (f : β → OracleComp HashSpec γ), φ (x >>= f) = φ x >>= fun b => φ (f b) :=
    fun x f => by simp only [φ, _root_.liftM_bind, simulateQ_bind]
  have hH : (fun x => φ (H x)) = keccak256With forward := funext simulateQ_keccakImpl_queryH
  -- Key generation: the seed passes through, and `H` becomes Keccak-256.
  have hK : simulateQ keccakImpl scheme.keyGen = liftM sampleSeed >>= fun seed =>
      Prod.swap <$> keyGenWith (keccak256With forward) seed := by
    change simulateQ keccakImpl (liftM sampleSeed >>= fun seed =>
      Prod.swap <$> (liftM (keyGenWith H seed) : OracleComp OracleWorld _)) = _
    rw [simulateQ_bind, simulateQ_keccakImpl_liftM_prob]
    refine bind_congr fun seed => ?_
    rw [simulateQ_map]
    exact congrArg _ ((keyGenWith_map_monad φ map_pure map_bind H seed).trans (by rw [hH]))
  -- Signing and verification: `H` becomes Keccak-256.
  have hS : ∀ sk message, simulateQ keccakImpl (scheme.sign sk message) =
      (fun answer => (answer, sk)) <$>
        (Except.toOption <$> signWith (keccak256With forward) sk message) :=
    fun sk message => by
      change simulateQ keccakImpl ((fun answer => (answer, sk)) <$>
        (liftM (Except.toOption <$> signWith H sk message) : OracleComp OracleWorld _)) = _
      rw [simulateQ_map, _root_.liftM_map, simulateQ_map]
      exact congrArg _ (congrArg _
        ((signWith_map_monad φ map_pure map_bind H sk message).trans (by rw [hH])))
  have hV : ∀ pk message signature, simulateQ keccakImpl (scheme.verify pk message signature) =
      verifyWith (keccak256With forward) pk message signature := fun pk message signature =>
    (verifyWith_map_monad φ map_pure map_bind H pk message signature).trans (by rw [hH])
  unfold schemeRpm SufCma.Scheme.mapOracles
  simp only [hK, hS, hV]

/-! ## The permutation calls of the algorithms -/

/-- A call of `H` among the game's oracles is charged its permutations. -/
theorem isChargeBound_liftM_H (input : ByteArray) :
    IsChargeBound (liftM (H input) : OracleComp OracleWorld (Vector UInt8 32))
      (SufCma.hashCharge (hs := HashSpec) blockCost) (permutations input.size) := by
  rw [permutations_eq_blockCount]
  exact isChargeBound_queryH input

/-- Key generation is charged at most `271361` blocks. -/
theorem isChargeBound_scheme_keyGen :
    IsChargeBound scheme.keyGen (SufCma.hashCharge (hs := HashSpec) blockCost) 271361 := by
  have hk : ∀ seed, IsChargeBound (Prod.swap <$> (liftM (keyGenWith H seed) :
      OracleComp OracleWorld _)) (SufCma.hashCharge (hs := HashSpec) blockCost) 271361 :=
    fun seed => by
      rw [isChargeBound_map_iff', liftM_keyGenWith_signWith_verifyWith.1 seed]
      exact isChargeBound_keyGenWith_permutations isChargeBound_liftM_H seed
  have h := (SufCma.isChargeBound_hashCharge_liftM blockCost sampleSeed).bind hk
  rw [zero_add] at h
  exact h

/-- A request is charged at most `481350 + 3 * 2^32` blocks, whatever the key. -/
theorem isChargeBound_scheme_sign (sk : SecretKey) (message : Message) :
    IsChargeBound (scheme.sign sk message) (SufCma.hashCharge (hs := HashSpec) blockCost)
      (481350 + 3 * MAX_COUNTER_TRIALS) := by
  change IsChargeBound ((fun answer => (answer, sk)) <$>
    (liftM (Except.toOption <$> signWith H sk message) : OracleComp OracleWorld _)) _ _
  rw [isChargeBound_map_iff', _root_.liftM_map, isChargeBound_map_iff',
    liftM_keyGenWith_signWith_verifyWith.2.1]
  exact isChargeBound_signWith_permutations isChargeBound_liftM_H sk message

/-- Verification is charged at most `515` blocks. -/
theorem isChargeBound_scheme_verify (pk : PublicKey) (message : Message)
    (signature : Signature) :
    IsChargeBound (scheme.verify pk message signature)
      (SufCma.hashCharge (hs := HashSpec) blockCost) VERIFY_PERMUTATIONS := by
  change IsChargeBound (liftM (verifyWith H pk message signature) :
    OracleComp OracleWorld _) _ _
  rw [liftM_keyGenWith_signWith_verifyWith.2.2]
  exact isChargeBound_verifyWith_permutations isChargeBound_liftM_H pk message signature

/-! ## The permutation calls of the scheme over the permutation -/

/-- Keccak-256 over the permutation makes the specification's count of permutation calls. -/
theorem isChargeBound_keccak256With_forward_permutations (input : ByteArray) :
    IsChargeBound (keccak256With forward input) (SufCma.hashCost (hs := PermSpec State))
      (permutations input.size) := by
  rw [permutations_eq_blockCount]
  exact isChargeBound_keccak256With_forward input

/-- Key generation over the permutation makes at most `271361` calls of it. -/
theorem isChargeBound_schemeRpm_keyGen :
    IsChargeBound schemeRpm.keyGen (SufCma.hashCost (hs := PermSpec State)) 271361 := by
  have h := (SufCma.isChargeBound_hashCharge_liftM _ sampleSeed).bind fun seed =>
    (isChargeBound_map_iff' Prod.swap _).2 (isChargeBound_keyGenWith_permutations
      isChargeBound_keccak256With_forward_permutations seed)
  rw [zero_add] at h
  exact h

/-- A request over the permutation makes at most `481350 + 3 * 2^32` calls of it. -/
theorem isChargeBound_schemeRpm_sign (sk : SecretKey) (message : Message) :
    IsChargeBound (schemeRpm.sign sk message) (SufCma.hashCost (hs := PermSpec State))
      (481350 + 3 * MAX_COUNTER_TRIALS) :=
  (isChargeBound_map_iff' _ _).2 <| (isChargeBound_map_iff' _ _).2 <|
    isChargeBound_signWith_permutations isChargeBound_keccak256With_forward_permutations sk
      message

/-- Verification over the permutation makes at most `515` calls of it. -/
theorem isChargeBound_schemeRpm_verify (pk : PublicKey) (message : Message)
    (signature : Signature) :
    IsChargeBound (schemeRpm.verify pk message signature)
      (SufCma.hashCost (hs := PermSpec State)) VERIFY_PERMUTATIONS :=
  isChargeBound_verifyWith_permutations isChargeBound_keccak256With_forward_permutations pk
    message signature

/-! ## The theorem -/

/-- **leanSPHINCS is strongly unforgeable in the random-permutation model.**

The adversary itself makes at most `q` calls of the permutation or its inverse.

It makes at most `2^30` requests, and forges with probability at most `(q + 264685) * 2^-127`.

Key generation, the signer and the final verification are not charged to `q`. -/
theorem stronglyUnforgeable_randomPermutationModel :
    SufCma.StronglyUnforgeable schemeRpm (SufCma.randomPermutationModel State)
      SIGNATURE_LIMIT 264685 127 := by
  rw [schemeRpm_eq_mapOracles]
  -- The scheme's calls for `2^30` requests stay far below `2^128`.
  have hsmall : 271361 + SIGNATURE_LIMIT * (481350 + 3 * MAX_COUNTER_TRIALS) +
      VERIFY_PERMUTATIONS ≤ 2 ^ 128 := by
    rw [verify_permutations_eq.1]
    norm_num [SIGNATURE_LIMIT, MAX_COUNTER_TRIALS]
  exact HashSig.stronglyUnforgeable_randomPermutationModel_of_randomOracleModel scheme
    (by norm_num) stronglyUnforgeable isChargeBound_scheme_keyGen isChargeBound_scheme_sign
    isChargeBound_scheme_verify hsmall

/-- **leanSPHINCS is strongly unforgeable in the random-permutation model, with slack `2^19`.**

The adversary itself makes at most `q` calls of the permutation or its inverse and `2^30` requests.

It forges with probability at most `(q + 2^19) * 2^-127`. -/
theorem stronglyUnforgeable_randomPermutationModel_two_pow_nineteen :
    SufCma.StronglyUnforgeable schemeRpm (SufCma.randomPermutationModel State)
      SIGNATURE_LIMIT (2 ^ 19) 127 :=
  SufCma.StronglyUnforgeable.of_slack_le _ stronglyUnforgeable_randomPermutationModel
    (by norm_num)

end EthLib.Cryptography.Sphincs.Unforgeability.Bridge
