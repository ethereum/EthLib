module

public import EthLib.Cryptography.Proofs.Secp256k1.Security.CurveBound
public import EthLib.Cryptography.Proofs.Secp256k1.Security.CurveScheme
public import EthLib.Cryptography.Proofs.Secp256r1.Sign

/-!
# Proofs: the security of ECDSA over P-256

P-256 ECDSA is a GenDSA scheme, for messages that a hash maps to 32 bytes.

With `Π` the identity, its verification is the game's, for `r` and `s` below `n`.

The bound on a chosen-message forger of the game holds for it, with the image test as a hypothesis.

It reaches EthLib only if the identity behaves as a bijective random oracle.

P-256 has no low-s rule, so the normal form of `s` is the identity.

Source: [Fersch, Kiltz, Poettering, CCS 2016][fkp], §3.1, §4, Theorems 1 and 2.

[fkp]: https://doi.org/10.1145/2976749.2978413
-/

@[expose] public section

namespace EthLib.Cryptography.Secp256r1.Security

open Secp256k1.Security OracleComp OracleSpec ENNReal Point

variable {M : Type}

/-- P-256 ECDSA as a GenDSA scheme, for messages that `H` hashes to 32 bytes.

A message is what `H` hashes, such as the signed data of a WebAuthn assertion.

TLS 1.3 signs one in its CertificateVerify message ([RFC 8446 §4.4.3][rfc8446]).

With `H` the identity on digests, forging needs no signature.

[rfc8446]: https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3 -/
noncomputable def ecdsaScheme (H : M → Vector UInt8 32) :
    Scheme (ZMod Fn.modulus) curve.Point Bits256 M :=
  -- The hash is read as a big-endian integer, as signing and verification read it.
  --
  -- P-256 has no low-s rule, so the normal form of `s` is the identity.
  curveScheme domain toPoint (by decide) id fun m => Base.ByteOrder.ofBE (H m).toList

variable (H : M → Vector UInt8 32)

/-- The base point is not the identity. -/
theorem ecdsaScheme_g_ne_zero : (ecdsaScheme H).g ≠ 0 :=
  curveScheme_g_ne_zero laws _ _ _

/-- Opposite points have the same `x` coordinate. -/
theorem ecdsaScheme_encodeNeg : (ecdsaScheme H).EncodeNeg :=
  curveScheme_encodeNeg laws _ _ _

/-- Two nonzero points with the same `x` coordinate are equal or opposite. -/
theorem ecdsaScheme_semiInjective : (ecdsaScheme H).SemiInjective :=
  curveScheme_semiInjective laws _ _ _ toPoint_surjective

/-- The normal form keeps `s`. -/
theorem ecdsaScheme_normalizeSign : (ecdsaScheme H).NormalizeSign :=
  fun _ => Or.inl rfl

/-- EthLib's verification is the game's, with `Π` the identity, when `r` and `s` are below `n`.

The key is any pair: one off the curve maps to the identity, which both reject. -/
theorem verify_eq_verify_ecdsaScheme (q : Point) (m : M) (r s : Nat) :
    Secp256r1.verify q (Base.ByteOrder.ofBE (H m).toList) r s =
      (decide (r < Fn.modulus ∧ s < Fn.modulus) &&
        Secp256k1.Security.verify (ecdsaScheme H) (Equiv.refl Bits256) (toPoint q) m r s) := by
  -- The game draws `Π` uniformly, so a bound on it says nothing provable about `Π` the identity.
  --
  -- Applying it to EthLib assumes that the identity behaves as a bijective random oracle.
  unfold ecdsaScheme
  exact curve_verify_eq_verify_curveScheme laws _ id (fun m => Base.ByteOrder.ofBE (H m).toList)
    (fun _ hq => ShortWeierstrass.Point.toPoint_eq_zero_of_isOnCurve_eq_false embedding hq)
    q m r s

/-- Every signature from EthLib's signing is the game's signature from some nonzero nonce.

EthLib draws the nonce by [RFC 6979 §3.2][rfc6979].

The game draws it uniformly.

The theorem does not say which nonce, and says nothing about how the nonces are drawn.

[rfc6979]: https://www.rfc-editor.org/rfc/rfc6979#section-3.2 -/
theorem exists_signNonce_of_sign {d r s : Fn} {m : M} (h : Ecdsa.sign d (H m) = some (r, s)) :
    ∃ k : ZMod Fn.modulus, k ≠ 0 ∧
      signNonce (ecdsaScheme H) (Equiv.refl Bits256) (Fn.toZMod d) m k =
        some (Fn.toZMod r, Fn.toZMod s) := by
  -- Signing runs the generic loop, whose result exposes the nonce it used.
  unfold Ecdsa.sign at h
  split at h
  · cases h
  obtain ⟨k, x, y, hk, hR, hr, hr0, hs, hs0⟩ := Ecdsa.signWith_spec h
  refine ⟨Fn.toZMod k, fun h0 => hk (Fn.toZMod.injective (h0.trans (map_zero _).symm)), ?_⟩
  exact signNonce_curveScheme laws _ _ _ hk hR hr hr0 hs hs0
    (EthLib.Cryptography.Ecdsa.Curve.toZMod_ofNat Fn.toZMod _).symm

variable [DecidableEq M]

/-- **The bound on a chosen-message forger of P-256 ECDSA.** -/
theorem forgeAdvantage_ecdsaScheme_le [UniformAnswerMeasure (Unit →ₒ Bits256)]
    -- The inverse solver's test agrees with the slow search over the nonzero multiples of `g`.
    {inImage : Bits256 → Bool} (hImage : ∀ α, inImage α = encodesPoint (ecdsaScheme H) α)
    -- The bound on the nonces that one signing query tries.
    (fuel : ℕ)
    -- The forger, and its two query bounds.
    (adversary : Adversary (ZMod Fn.modulus) curve.Point Bits256 M) {qPerm qSign : ℕ}
    -- On every key, the forger asks for `Π` or its inverse at most `qPerm` times.
    (hPerm : ∀ X, IsQueryBoundP (adversary.main X) (isPermQuery · = true) qPerm)
    -- On every key, the forger asks for signatures at most `qSign` times.
    (hSign : ∀ X, IsQueryBoundP (adversary.main X) (isSignQuery · = true) qSign) :
    -- The scheme is P-256 ECDSA with the hash `H`.
    let scheme := ecdsaScheme H
    -- The key-only forger is built from the chosen-message forger.
    let forger := keylessForger scheme fuel adversary
    -- The advantage of the chosen-message forger is at most the sum of the terms below.
    forgeAdvantage scheme fuel adversary ≤
      -- The first term is `C(qPerm + 1, 2) / 2^256`.
      ((qPerm + 1).choose 2 : ℝ≥0∞) / FinEnum.card Bits256 +
        -- Add the chance that the inverse solver finds the discrete logarithm.
        Pr{let b ← DiffieHellman.dlogExperiment scheme.g
            (inverseSolver scheme inImage forger)}[b = true] +
        -- Add `(qPerm + 1) / 2^256`.
        (qPerm + 1 : ℝ≥0∞) / FinEnum.card Bits256 +
        -- Add the square root of the product of `qPerm + 1` and the sum of two terms.
        ((qPerm + 1 : ℝ≥0∞) *
          -- The first term is the chance that the forward solver finds the discrete logarithm.
          (Pr{let b ← DiffieHellman.dlogExperiment scheme.g (forwardSolver scheme forger qPerm)}[
              b = true] +
            -- The second term is `qPerm + 1` times the advantage of the reduction to division.
            (qPerm + 1) * divisionAdvantage scheme (divisionReduction scheme forger qPerm))) ^
          (2⁻¹ : ℝ) +
        -- Add the chance that the keyless solver finds the discrete logarithm.
        Pr{let b ← DiffieHellman.dlogExperiment scheme.g (keylessSolver scheme fuel adversary)}[
          b = true] +
        -- Add the advantage of the finder of hash collisions.
        collisionAdvantage scheme (collisionFinder scheme fuel adversary) +
        -- Add the bound on a conflict with a programmed value of `Π`.
        conflictBound (ZMod Fn.modulus) Bits256 fuel qPerm qSign :=
  -- It covers EthLib's verifier only for a bijective random oracle identity, false bitwise (§1).

  -- It is the bound of the game, with each hypothesis on the scheme proved for P-256.
  forgeAdvantage_curveScheme_le laws (by decide) id (ecdsaScheme_normalizeSign H) _ (by decide)
    toPoint_surjective hImage fuel adversary hPerm hSign

/-! ## A forger on raw digests

With `H` the identity on 32-byte digests, forging needs no signature.

So for that `H`, the bound above with one query to `Π` and none for signatures is near 1 or more.
-/

/-- The key-only forger on raw digests: it reads `t` from `Π` at `g + X` and signs it by `(t, t)`.

Its message is `t` as a 32-byte big-endian digest. -/
noncomputable def digestForger :
    Adversary (ZMod Fn.modulus) curve.Point Bits256 (Vector UInt8 32) where
  main X := do
    -- Query the forward permutation once at the encoding of `g + X`.
    let a ← query (spec := Spec (ZMod Fn.modulus) Bits256 (Vector UInt8 32))
      (.inr (.inl ((ecdsaScheme id).encode ((ecdsaScheme id).g + X))))
    -- Read `t` modulo the group order and output the digest of `t` with signature `(t, t)`.
    --
    -- Then `U = t g + t X` and `U / t = g + X`, whose conversion is `t`.
    pure (Base.ByteOrder.toBE 32 ((a.val : ZMod Fn.modulus)).val,
      (a.val : ZMod Fn.modulus), (a.val : ZMod Fn.modulus))

/-- The scalar read from the permutation answer at `g + x • g`. -/
private noncomputable def digestForgerScalar (π : Equiv.Perm Bits256) (x : ZMod Fn.modulus) :
    ZMod Fn.modulus :=
  ((π ((ecdsaScheme id).encode ((ecdsaScheme id).g + x • (ecdsaScheme id).g))).val :
    ZMod Fn.modulus)

/-- Hashing the 32-byte big-endian encoding of a scalar returns that scalar. -/
private theorem hash_toBE_digest (t : ZMod Fn.modulus) :
    (ecdsaScheme id).hash (Base.ByteOrder.toBE 32 t.val) = t := by
  have hlt : t.val < 256 ^ 32 := (ZMod.val_lt t).trans (by decide)
  show ((Base.ByteOrder.ofBE (Base.ByteOrder.toBE 32 t.val).toList : Nat) : ZMod Fn.modulus) = t
  rw [Base.ByteOrder.ofBE_toBE_of_lt hlt]
  exact (ZMod.natCast_val t).trans (ZMod.cast_id Fn.modulus t)

/-- On every public key, the key-only digest forger makes at most one permutation query. -/
theorem digestForger_perm_bound
    -- Take any public key point on P-256.
    (X : curve.Point) :
    -- The forger makes at most one permutation query.
    IsQueryBoundP (digestForger.main X) (isPermQuery · = true) 1 :=
  (isQueryBoundP_query_bind_iff _ _ _ _).2
    ⟨by simp [isPermQuery], fun _ => isQueryBoundP_pure _ _ _⟩

/-- On every public key, the key-only digest forger makes no signing query. -/
theorem digestForger_sign_bound
    -- Take any public key point on P-256.
    (X : curve.Point) :
    -- The forger makes zero signing queries.
    IsQueryBoundP (digestForger.main X) (isSignQuery · = true) 0 :=
  (isQueryBoundP_query_bind_iff _ _ _ _).2
    ⟨by simp [isSignQuery], fun _ => isQueryBoundP_pure _ _ _⟩

/-- Running the digest forger returns the digest of `t` with signature `(t, t)` and empty cache. -/
private theorem digestForger_run (fuel : Nat) (π : Equiv.Perm Bits256) (x : ZMod Fn.modulus) :
    (simulateQ (impl (ecdsaScheme id) fuel π x)
      (digestForger.main (x • (ecdsaScheme id).g))).run [] =
      pure ((Base.ByteOrder.toBE 32 (digestForgerScalar π x).val,
        digestForgerScalar π x, digestForgerScalar π x), []) := by
  simp only [impl, add_apply_inl, HasQuery.instOfMonadLift_query, digestForger, add_apply_inr,
    Nat.reducePow, ZMod.val_natCast, bind_pure_comp, simulateQ_map, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, map_pure, id_eq, StateT.run_pure,
    digestForgerScalar]

/-- The digest forger wins exactly when the key avoids `0` and `-1` and `t` is nonzero. -/
private theorem digestForger_win_iff (π : Equiv.Perm Bits256) (x : ZMod Fn.modulus) :
    (!signed ([] : Cache (ZMod Fn.modulus) (Vector UInt8 32))
        (Base.ByteOrder.toBE 32 (digestForgerScalar π x).val) &&
      Secp256k1.Security.verify (ecdsaScheme id) π (x • (ecdsaScheme id).g)
        (Base.ByteOrder.toBE 32 (digestForgerScalar π x).val)
        (digestForgerScalar π x) (digestForgerScalar π x)) = true ↔
      (x ≠ 0 ∧ x ≠ -1) ∧ digestForgerScalar π x ≠ 0 := by
  have hg := ecdsaScheme_g_ne_zero id
  -- With `H(m) = t`, the point `U` of verification is `t (1 + x) g`.
  have hU : (ecdsaScheme id).hash (Base.ByteOrder.toBE 32 (digestForgerScalar π x).val) •
      (ecdsaScheme id).g + digestForgerScalar π x • (x • (ecdsaScheme id).g) =
      (digestForgerScalar π x * (1 + x)) • (ecdsaScheme id).g := by
    rw [hash_toBE_digest, smul_smul, ← add_smul, mul_add, mul_one]
  have hconv : ∀ c : ZMod Fn.modulus, c ≠ 0 → conversion (ecdsaScheme id) π
      (c⁻¹ • (c * (1 + x)) • (ecdsaScheme id).g) = digestForgerScalar π x := by
    intro c hc
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, add_smul, one_smul]
    rfl
  have hx1 : 1 + x ≠ 0 ↔ x ≠ -1 := by
    rw [Ne, Ne, add_comm, add_eq_zero_iff_eq_neg]
  simp only [signed, List.lookup_nil, Bool.not_false, Bool.true_and, Secp256k1.Security.verify,
    hU, decide_eq_true_eq, smul_ne_zero_iff, ne_eq, hg, not_false_eq_true, and_true,
    mul_ne_zero_iff]
  rw [← ne_eq (1 + x), hx1]
  exact ⟨fun h => ⟨⟨h.1, h.2.2.2.1.2⟩, h.2.1⟩,
    fun h => ⟨h.1.1, h.2, h.2, ⟨h.2, h.1.2⟩, hconv _ h.2⟩⟩

-- The linter of constructor names exceeds its recursion depth on the `2^256` terms below.
set_option linter.constructorNameAsVariable false in
/-- A uniform permutation maps a fixed input to a nonzero scalar with chance `(2^256 - 2) / 2^256`.

The answer is uniform on `2^256` values, and only `0` and `n` reduce to `0`, since `2^256 < 2 n`. -/
private theorem prEvent_perm_apply_reduce_ne_zero (input : Bits256) :
    Pr{let π ← $ᵗ (Equiv.Perm Bits256)}[((π input).val : ZMod Fn.modulus) ≠ 0] =
      (((2 ^ 256 - 2 : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞)) := by
  classical
  set N : Nat := 2 ^ 256 with hN
  set b0 : Bits256 := ⟨0, by norm_num⟩ with hb0
  set bn : Bits256 := ⟨Fn.modulus, by decide⟩ with hbn
  set K : Nat := (Finset.univ.filter (fun π : Equiv.Perm Bits256 => π input = b0)).card with hK
  have fiber_eq : ∀ b : Bits256,
      (Finset.univ.filter (fun π : Equiv.Perm Bits256 => π input = b)).card = K := by
    intro b
    apply Finset.card_bij (fun π _ => π.trans (Equiv.swap b b0))
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      simp only [Equiv.trans_apply]
      rw [hπ]
      exact Equiv.swap_apply_left b b0
    · intro π₁ _ π₂ _ h
      ext y
      have hy := Equiv.congr_fun h y
      simp only [Equiv.trans_apply] at hy
      exact congrArg Fin.val ((Equiv.swap b b0).injective hy)
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      refine ⟨π.trans (Equiv.swap b0 b), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show (Equiv.swap b0 b) (π input) = b
        rw [hπ]
        exact Equiv.swap_apply_left b0 b
      · ext y
        simp only [Equiv.trans_apply]
        rw [Equiv.swap_comm b0 b]
        exact congrArg Fin.val (Equiv.swap_apply_self b b0 (π y))
  have hcard : Fintype.card (Equiv.Perm Bits256) = N * K := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm Bits256)))
      (t := (Finset.univ : Finset Bits256)) (f := fun π => π input) (by simp)
    rw [Finset.card_univ] at h
    rw [h]
    simp_rw [fiber_eq]
    rw [Finset.sum_const, Finset.card_univ]
    simp [hN]
  have hnot : (Finset.univ.filter
        (fun π : Equiv.Perm Bits256 => ¬ ((π input).val : ZMod Fn.modulus) ≠ 0)).card =
      2 * K := by
    have hset : Finset.univ.filter
          (fun π : Equiv.Perm Bits256 => ¬ ((π input).val : ZMod Fn.modulus) ≠ 0) =
        Finset.univ.filter (fun π : Equiv.Perm Bits256 => π input = b0) ∪
          Finset.univ.filter (fun π : Equiv.Perm Bits256 => π input = bn) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_not]
      constructor
      · intro h
        have hdvd : Fn.modulus ∣ (π input).val :=
          (ZMod.natCast_eq_zero_iff (π input).val Fn.modulus).mp h
        obtain ⟨k, hk⟩ := hdvd
        -- Below `2^256 < 2 n`, the multiples of `n` are `0` and `n`.
        have hk2 : k < 2 := Nat.lt_of_mul_lt_mul_left (a := Fn.modulus)
          (hk ▸ (π input).isLt.trans (by decide))
        rcases k with _ | _ | k
        · exact Or.inl (Fin.ext (by simp [hk, hb0]))
        · exact Or.inr (Fin.ext (by simp [hk, hbn]))
        · omega
      · rintro (h | h)
        · rw [h]; simp [hb0]
        · rw [h]; simp [hbn]
    rw [hset, Finset.card_union_of_disjoint]
    · rw [fiber_eq bn, ← hK]
      exact (two_mul K).symm
    · rw [Finset.disjoint_filter]
      intro π _ h1 h2
      exact absurd (congrArg Fin.val (h1.symm.trans h2)) (by decide)
  have hfilter : (Finset.univ.filter
        (fun π : Equiv.Perm Bits256 => ((π input).val : ZMod Fn.modulus) ≠ 0)).card =
      (N - 2) * K := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm Bits256)))
      (p := fun π : Equiv.Perm Bits256 => ((π input).val : ZMod Fn.modulus) ≠ 0)
    rw [Finset.card_univ, hcard, hnot] at h
    have hsub : (N - 2) * K = N * K - 2 * K := Nat.sub_mul N 2 K
    omega
  rw [SampleableType.prEvent_uniformSample, hfilter, hcard]
  have hKpos : 0 < K := by
    rw [hK, Finset.card_pos]
    exact ⟨Equiv.swap input b0, by simp [hb0]⟩
  have hK0' : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hKpos.ne'
  have hKtop : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
  rw [Nat.cast_mul, Nat.cast_mul]
  rw [ENNReal.mul_div_mul_right _ _ hK0' hKtop]

/-- A uniform key scalar avoids `0` and `-1` with probability `(n - 2) / n`. -/
private theorem prEvent_key_ne_zero_and_neg_one :
    Pr{let x ← $ᵗ (ZMod Fn.modulus)}[x ≠ 0 ∧ x ≠ -1] =
      ((Fn.modulus - 2 : Nat) : ℝ≥0∞) / Fn.modulus := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  have h01 : (0 : ZMod Fn.modulus) ≠ -1 := by decide
  have hfilter : (Finset.univ.filter
        (fun x : ZMod Fn.modulus => x ≠ 0 ∧ x ≠ -1)).card = Fn.modulus - 2 := by
    have hset : Finset.univ.filter (fun x : ZMod Fn.modulus => x ≠ 0 ∧ x ≠ -1) =
        Finset.univ \ {0, -1} := by
      ext x
      simp
    rw [hset, Finset.card_sdiff, Finset.card_univ, ZMod.card Fn.modulus,
      Finset.inter_univ, Finset.card_pair h01]
  rw [hfilter, ZMod.card Fn.modulus]

/-- **The key-only forger on raw digests wins with advantage `(n - 2) / n · (2^256 - 2) / 2^256`.**

It wins when the key `x` is neither `0` nor `-1`, and `t` is nonzero. -/
theorem forgeAdvantage_digestForger
    -- Take any bound on the nonces tried by a signing query: the forger asks for no signature.
    (fuel : Nat) :
    -- The key avoids `0` and `-1` with chance `(n - 2) / n`, for `n` of SEC 2 v2 §2.4.2.
    --
    -- The key `0` is possible only because the game draws the key from all scalars.
    forgeAdvantage (ecdsaScheme id) fuel digestForger =
      (((Fn.modulus - 2 : Nat) : ℝ≥0∞) / Fn.modulus) *
        -- `t` is nonzero with chance `(2^256 - 2) / 2^256`, for `Π` on integers below `2^256`.
        ((((2 ^ 256 - 2 : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞))) := by
  have hexp : forgeAdvantage (ecdsaScheme id) fuel digestForger =
      Pr{let π ← $ᵗ (Equiv.Perm Bits256); let x ← $ᵗ (ZMod Fn.modulus)}[
        (x ≠ 0 ∧ x ≠ -1) ∧ digestForgerScalar π x ≠ 0] := by
    unfold forgeAdvantage experiment
    simp only [digestForger_run, pure_bind, prEvent_norm]
    simp only [digestForger_win_iff]
  -- Draw the key first: for each key, the answer of `Π` is nonzero with the same chance.
  rw [hexp, prEvent_bind_bind_swap_of_countable_left,
    prEvent_bind_and_eq_mul_of_support ($ᵗ (ZMod Fn.modulus)) (fun _ => $ᵗ (Equiv.Perm Bits256))
      (fun x => x ≠ 0 ∧ x ≠ -1) (fun x π => digestForgerScalar π x ≠ 0)
      (fun _ _ => prEvent_perm_apply_reduce_ne_zero _), prEvent_key_ne_zero_and_neg_one]

end EthLib.Cryptography.Secp256r1.Security
