module

import EthLib.Base.Proofs.ByteOrder
public import EthLib.Cryptography.Proofs.Secp256k1.Security.CurveBound
public import EthLib.Cryptography.Proofs.Secp256k1.Security.CurveScheme
public import EthLib.Cryptography.Proofs.Secp256r1.Sign
import VCVio.EvalDist.Monad.Measure
import VCVio.EvalDist.ProbabilityBounds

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


/-- The key-only forger on raw digests, querying `g + X` once and returning `(t, t)` on `t`. -/
noncomputable def digestForger :
    Adversary (ZMod Fn.modulus) curve.Point Bits256 (Vector UInt8 32) where
  main X := do
    -- Query the forward permutation once at the encoding of `g + X`.
    let a ← query (spec := Spec (ZMod Fn.modulus) Bits256 (Vector UInt8 32))
      (.inr (.inl ((ecdsaScheme id).encode ((ecdsaScheme id).g + X))))
    -- Read `t` modulo the group order and output the digest of `t` with signature `(t, t)`.
    pure (Base.ByteOrder.toBE 32 ((a.val : ZMod Fn.modulus)).val,
      (a.val : ZMod Fn.modulus), (a.val : ZMod Fn.modulus))

/-- The scalar read from the permutation answer at `g + x • g`. -/
private noncomputable def digestForgerScalar (π : Equiv.Perm Bits256) (x : ZMod Fn.modulus) :
    ZMod Fn.modulus :=
  ((π ((ecdsaScheme id).encode ((ecdsaScheme id).g + x • (ecdsaScheme id).g))).val :
    ZMod Fn.modulus)

/-- The group order of P-256 lies below `2 ^ 256`. -/
private theorem modulus_lt_two_pow : Fn.modulus < 2 ^ 256 := by decide

/-- The group order of P-256 exceeds `2`. -/
private theorem two_lt_modulus : 2 < Fn.modulus := by decide

/-- Hashing the 32-byte big-endian encoding of a scalar returns that scalar. -/
private theorem hash_toBE_digest (t : ZMod Fn.modulus) :
    (ecdsaScheme id).hash (Base.ByteOrder.toBE 32 t.val) = t := by
  have hlt : t.val < 256 ^ 32 := by
    have h1 : t.val < Fn.modulus := ZMod.val_lt t
    have h2 : (256 : Nat) ^ 32 = 2 ^ 256 := by norm_num
    have h3 := modulus_lt_two_pow
    omega
  show ((Base.ByteOrder.ofBE (Base.ByteOrder.toBE 32 t.val).toList : Nat) : ZMod Fn.modulus) = t
  rw [Base.ByteOrder.ofBE_toBE_of_lt hlt]
  exact (ZMod.natCast_val t).trans (ZMod.cast_id Fn.modulus t)

/-- On every public key, the key-only digest forger makes at most one permutation query. -/
theorem digestForger_perm_bound
    -- Take any public key point on P-256.
    (X : curve.Point) :
    -- The forger makes at most one permutation query.
    IsQueryBoundP (digestForger.main X) (isPermQuery · = true) 1 := by
  show IsQueryBoundP (do
      let a ← query (spec := Spec (ZMod Fn.modulus) Bits256 (Vector UInt8 32))
        (.inr (.inl ((ecdsaScheme id).encode ((ecdsaScheme id).g + X))))
      pure (Base.ByteOrder.toBE 32 ((a.val : ZMod Fn.modulus)).val,
        (a.val : ZMod Fn.modulus), (a.val : ZMod Fn.modulus))) (isPermQuery · = true) 1
  refine isQueryBoundP_bind (n := 1) (m := 0)
    (oa := (query (spec := Spec (ZMod Fn.modulus) Bits256 (Vector UInt8 32))
      (.inr (.inl ((ecdsaScheme id).encode ((ecdsaScheme id).g + X)))) :
      OracleComp (Spec (ZMod Fn.modulus) Bits256 (Vector UInt8 32)) Bits256))
    (ob := fun a => pure (Base.ByteOrder.toBE 32 ((a.val : ZMod Fn.modulus)).val,
      (a.val : ZMod Fn.modulus), (a.val : ZMod Fn.modulus))) ?_
    (fun a _ => isQueryBoundP_pure (isPermQuery · = true) _ _)
  show IsQueryBoundP (liftM ((Spec (ZMod Fn.modulus) Bits256 (Vector UInt8 32)).query
    (.inr (.inl ((ecdsaScheme id).encode ((ecdsaScheme id).g + X)))))) (isPermQuery · = true) 1
  rw [isQueryBoundP_query_iff]
  intro _
  norm_num

/-- On every public key, the key-only digest forger makes no signing query. -/
theorem digestForger_sign_bound
    -- Take any public key point on P-256.
    (X : curve.Point) :
    -- The forger makes zero signing queries.
    IsQueryBoundP (digestForger.main X) (isSignQuery · = true) 0 := by
  show IsQueryBoundP (do
      let a ← query (spec := Spec (ZMod Fn.modulus) Bits256 (Vector UInt8 32))
        (.inr (.inl ((ecdsaScheme id).encode ((ecdsaScheme id).g + X))))
      pure (Base.ByteOrder.toBE 32 ((a.val : ZMod Fn.modulus)).val,
        (a.val : ZMod Fn.modulus), (a.val : ZMod Fn.modulus))) (isSignQuery · = true) 0
  refine isQueryBoundP_bind (n := 0) (m := 0)
    (oa := (query (spec := Spec (ZMod Fn.modulus) Bits256 (Vector UInt8 32))
      (.inr (.inl ((ecdsaScheme id).encode ((ecdsaScheme id).g + X)))) :
      OracleComp (Spec (ZMod Fn.modulus) Bits256 (Vector UInt8 32)) Bits256))
    (ob := fun a => pure (Base.ByteOrder.toBE 32 ((a.val : ZMod Fn.modulus)).val,
      (a.val : ZMod Fn.modulus), (a.val : ZMod Fn.modulus))) ?_
    (fun a _ => isQueryBoundP_pure (isSignQuery · = true) _ _)
  show IsQueryBoundP (liftM ((Spec (ZMod Fn.modulus) Bits256 (Vector UInt8 32)).query
    (.inr (.inl ((ecdsaScheme id).encode ((ecdsaScheme id).g + X)))))) (isSignQuery · = true) 0
  rw [isQueryBoundP_query_iff]
  intro h
  cases h

/-- Running the digest forger returns the digest of `t` with signature `(t, t)` and empty cache. -/
private theorem digestForger_run (fuel : Nat) (π : Equiv.Perm Bits256) (x : ZMod Fn.modulus) :
    (simulateQ (impl (ecdsaScheme id) fuel π x)
      (digestForger.main (x • (ecdsaScheme id).g))).run [] =
      pure ((Base.ByteOrder.toBE 32 (digestForgerScalar π x).val,
        digestForgerScalar π x, digestForgerScalar π x), []) := by
  show (simulateQ (impl (ecdsaScheme id) fuel π x) (do
      let a ← query (spec := Spec (ZMod Fn.modulus) Bits256 (Vector UInt8 32))
        (.inr (.inl ((ecdsaScheme id).encode ((ecdsaScheme id).g + x • (ecdsaScheme id).g))))
      pure (Base.ByteOrder.toBE 32 ((a.val : ZMod Fn.modulus)).val,
        (a.val : ZMod Fn.modulus), (a.val : ZMod Fn.modulus)))).run [] = _
  rw [simulateQ_bind, simulateQ_HasQuery_query]
  show ((impl (ecdsaScheme id) fuel π x
      (.inr (.inl ((ecdsaScheme id).encode ((ecdsaScheme id).g + x • (ecdsaScheme id).g))))).run []
      >>= fun p => (simulateQ (impl (ecdsaScheme id) fuel π x)
        (pure (Base.ByteOrder.toBE 32 ((p.1.val : ZMod Fn.modulus)).val,
          (p.1.val : ZMod Fn.modulus), (p.1.val : ZMod Fn.modulus)))).run p.2) = _
  show ((pure (π ((ecdsaScheme id).encode ((ecdsaScheme id).g + x • (ecdsaScheme id).g))) :
        StateT (Cache (ZMod Fn.modulus) (Vector UInt8 32)) ProbComp Bits256).run []
      >>= fun p => (simulateQ (impl (ecdsaScheme id) fuel π x)
        (pure (Base.ByteOrder.toBE 32 ((p.1.val : ZMod Fn.modulus)).val,
          (p.1.val : ZMod Fn.modulus), (p.1.val : ZMod Fn.modulus)))).run p.2) = _
  simp only [StateT.run_pure, pure_bind, simulateQ_pure, StateT.run_pure]
  rfl

/-- The digest forger wins exactly when the key avoids `0` and `-1` and `t` is nonzero. -/
private theorem digestForger_win_iff (π : Equiv.Perm Bits256) (x : ZMod Fn.modulus) :
    (!signed ([] : Cache (ZMod Fn.modulus) (Vector UInt8 32))
        (Base.ByteOrder.toBE 32 (digestForgerScalar π x).val) &&
      Secp256k1.Security.verify (ecdsaScheme id) π (x • (ecdsaScheme id).g)
        (Base.ByteOrder.toBE 32 (digestForgerScalar π x).val)
        (digestForgerScalar π x) (digestForgerScalar π x)) = true ↔
      (x ≠ 0 ∧ x ≠ -1) ∧ digestForgerScalar π x ≠ 0 := by
  have hg : (ecdsaScheme id).g ≠ 0 := ecdsaScheme_g_ne_zero id
  set t := digestForgerScalar π x with ht
  have hU : (ecdsaScheme id).hash (Base.ByteOrder.toBE 32 t.val) • (ecdsaScheme id).g +
      t • (x • (ecdsaScheme id).g) = t • ((ecdsaScheme id).g + x • (ecdsaScheme id).g) := by
    rw [hash_toBE_digest, smul_add]
  have hX : x • (ecdsaScheme id).g ≠ 0 ↔ x ≠ 0 := by
    rw [Ne, smul_eq_zero]
    simp [hg]
  have hU0 : t • ((ecdsaScheme id).g + x • (ecdsaScheme id).g) ≠ 0 ↔ t ≠ 0 ∧ x ≠ -1 := by
    have h1 : (ecdsaScheme id).g + x • (ecdsaScheme id).g = (1 + x) • (ecdsaScheme id).g := by
      rw [add_smul, one_smul]
    rw [h1, smul_smul, Ne, smul_eq_zero]
    simp only [hg, or_false]
    constructor
    · intro h
      have h' : t ≠ 0 ∧ (1 : ZMod Fn.modulus) + x ≠ 0 := mul_ne_zero_iff.mp h
      refine ⟨h'.1, fun hx => h'.2 ?_⟩
      rw [hx]; simp
    · rintro ⟨ht0, hx⟩
      apply mul_ne_zero ht0
      intro h
      apply hx
      linear_combination h
  have hconv : t ≠ 0 →
      conversion (ecdsaScheme id) π (t⁻¹ • (t • ((ecdsaScheme id).g + x • (ecdsaScheme id).g))) =
        t := by
    intro ht0
    rw [inv_smul_smul₀ ht0]
    rfl
  show (!signed ([] : Cache (ZMod Fn.modulus) (Vector UInt8 32))
        (Base.ByteOrder.toBE 32 t.val) &&
      Secp256k1.Security.verify (ecdsaScheme id) π (x • (ecdsaScheme id).g)
        (Base.ByteOrder.toBE 32 t.val) t t) = true ↔ _
  have hsigned : signed ([] : Cache (ZMod Fn.modulus) (Vector UInt8 32))
      (Base.ByteOrder.toBE 32 t.val) = false := rfl
  rw [hsigned]
  simp only [Bool.not_false, Bool.true_and]
  show decide (x • (ecdsaScheme id).g ≠ 0 ∧ t ≠ 0 ∧ t ≠ 0 ∧
      (ecdsaScheme id).hash (Base.ByteOrder.toBE 32 t.val) • (ecdsaScheme id).g +
        t • (x • (ecdsaScheme id).g) ≠ 0 ∧
      conversion (ecdsaScheme id) π
        (t⁻¹ • ((ecdsaScheme id).hash (Base.ByteOrder.toBE 32 t.val) • (ecdsaScheme id).g +
          t • (x • (ecdsaScheme id).g))) = t) = true ↔ _
  rw [hU, decide_eq_true_eq, hX, hU0]
  constructor
  · rintro ⟨hx, ht0, -, ⟨-, hx1⟩, -⟩
    exact ⟨⟨hx, hx1⟩, ht0⟩
  · rintro ⟨⟨hx, hx1⟩, ht0⟩
    exact ⟨hx, ht0, ht0, ⟨ht0, hx1⟩, hconv ht0⟩

/-- Factor a joint event whose inner probability is constant on the outer predicate. -/
private theorem prEvent_bind_and_eq_mul {α β : Type} (mx : ProbComp α)
    (my : α → ProbComp β) (q : α → β → Prop) (p : α → Prop) {c : ℝ≥0∞}
    (hq : ∀ a, p a → Pr{let b ← my a}[q a b] = c) :
    Pr{let a ← mx; let b ← my a}[p a ∧ q a b] = c * Pr{let a ← mx}[p a] := by
  let : MeasurableSpace α := ⊤
  have hinner (a : α) : Pr{let b ← my a}[p a ∧ q a b] =
      {a | p a}.indicator (fun _ => c) a := by
    by_cases ha : p a
    · simpa only [ha, true_and, Set.indicator_of_mem (show a ∈ {a | p a} from ha)]
        using hq a ha
    · rw [Set.indicator_of_notMem (show a ∉ {a | p a} from ha)]
      exact prEvent_eq_zero_of_forall_not _ _ fun _ h => ha h.1
  have hbind := prEvent_bind_eq_lintegral_of_discrete mx
    (fun a => do let b ← my a; pure (p a ∧ q a b)) id
  have hbind' : Pr{let a ← mx; let b ← my a}[p a ∧ q a b] =
      ∫⁻ a, Pr{let b ← my a}[p a ∧ q a b] ∂𝒟[mx] := by
    simpa only [prEvent_norm, bind_assoc, pure_bind, id_eq] using hbind
  rw [hbind']
  simp_rw [hinner]
  rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
    prEvent_eq_evalDist_of_discrete]

set_option linter.constructorNameAsVariable false in
/-- A uniform permutation maps a fixed input to a nonzero scalar with chance `(2^256 - 2)/2^256`. -/
private theorem prEvent_perm_ne_zero (α : Bits256) :
    Pr{let π ← $ᵗ (Equiv.Perm Bits256)}[((π α).val : ZMod Fn.modulus) ≠ 0] =
      (((2 ^ 256 - 2 : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞)) := by
  classical
  set N : Nat := 2 ^ 256 with hN
  set b0 : Bits256 := ⟨0, by norm_num⟩ with hb0
  set bn : Bits256 := ⟨Fn.modulus, modulus_lt_two_pow⟩ with hbn
  set K : Nat := (Finset.univ.filter (fun π : Equiv.Perm Bits256 => π α = b0)).card with hK
  have fiber_eq : ∀ b : Bits256,
      (Finset.univ.filter (fun π : Equiv.Perm Bits256 => π α = b)).card = K := by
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
        show (Equiv.swap b0 b) (π α) = b
        rw [hπ]
        exact Equiv.swap_apply_left b0 b
      · ext y
        simp only [Equiv.trans_apply]
        rw [Equiv.swap_comm b0 b]
        exact congrArg Fin.val (Equiv.swap_apply_self b b0 (π y))
  have hcard : Fintype.card (Equiv.Perm Bits256) = N * K := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm Bits256)))
      (t := (Finset.univ : Finset Bits256)) (f := fun π => π α) (by simp)
    rw [Finset.card_univ] at h
    rw [h]
    simp_rw [fiber_eq]
    rw [Finset.sum_const, Finset.card_univ]
    simp [hN]
  have hnot : (Finset.univ.filter
        (fun π : Equiv.Perm Bits256 => ¬ ((π α).val : ZMod Fn.modulus) ≠ 0)).card =
      2 * K := by
    have hset : Finset.univ.filter
          (fun π : Equiv.Perm Bits256 => ¬ ((π α).val : ZMod Fn.modulus) ≠ 0) =
        Finset.univ.filter (fun π : Equiv.Perm Bits256 => π α = b0) ∪
          Finset.univ.filter (fun π : Equiv.Perm Bits256 => π α = bn) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_not]
      constructor
      · intro h
        have hdvd : Fn.modulus ∣ (π α).val :=
          (ZMod.natCast_eq_zero_iff (π α).val Fn.modulus).mp h
        obtain ⟨k, hk⟩ := hdvd
        have hlt : (π α).val < 2 * Fn.modulus := by
          have h1 : (π α).val < 2 ^ 256 := (π α).isLt
          have h2 : 2 ^ 256 < 2 * Fn.modulus := by
            have : Fn.modulus < 2 ^ 256 := modulus_lt_two_pow
            have h3 : 2 ^ 255 < Fn.modulus := by decide
            omega
          omega
        have hk2 : k < 2 := by
          by_contra hc
          have hc2 : 2 ≤ k := Nat.le_of_not_lt hc
          have hmpos : 0 < Fn.modulus := by decide
          rw [mul_comm] at hk
          have hle : 2 * Fn.modulus ≤ k * Fn.modulus := Nat.mul_le_mul_right _ hc2
          omega
        interval_cases k
        · left
          apply Fin.ext
          simp [hk, hb0]
        · right
          apply Fin.ext
          simp [hk, hbn]
      · rintro (h | h)
        · rw [h]; simp [hb0]
        · rw [h]; simp [hbn]
    rw [hset, Finset.card_union_of_disjoint]
    · rw [fiber_eq bn, ← hK]
      exact (two_mul K).symm
    · rw [Finset.disjoint_filter]
      intro π _ h1 h2
      have : b0 = bn := h1.symm.trans h2
      have hv := congrArg Fin.val this
      simp [hb0, hbn] at hv
      have h2 := two_lt_modulus
      omega
  have hfilter : (Finset.univ.filter
        (fun π : Equiv.Perm Bits256 => ((π α).val : ZMod Fn.modulus) ≠ 0)).card =
      (N - 2) * K := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm Bits256)))
      (p := fun π : Equiv.Perm Bits256 => ((π α).val : ZMod Fn.modulus) ≠ 0)
    rw [Finset.card_univ, hcard, hnot] at h
    have hsub : (N - 2) * K = N * K - 2 * K := Nat.sub_mul N 2 K
    omega
  rw [SampleableType.prEvent_uniformSample, hfilter, hcard]
  have hKpos : 0 < K := by
    rw [hK, Finset.card_pos]
    exact ⟨Equiv.swap α b0, by simp [hb0]⟩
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
  have h01 : (0 : ZMod Fn.modulus) ≠ -1 := by
    intro h
    have h1 : ((1 : Nat) : ZMod Fn.modulus) = 0 := by
      push_cast
      linear_combination h
    have hdvd : Fn.modulus ∣ 1 := (ZMod.natCast_eq_zero_iff 1 Fn.modulus).mp h1
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have h2 := two_lt_modulus
    omega
  have hfilter : (Finset.univ.filter
        (fun x : ZMod Fn.modulus => x ≠ 0 ∧ x ≠ -1)).card = Fn.modulus - 2 := by
    have hset : Finset.univ.filter (fun x : ZMod Fn.modulus => x ≠ 0 ∧ x ≠ -1) =
        Finset.univ \ {0, -1} := by
      ext x
      simp
    rw [hset, Finset.card_sdiff, Finset.card_univ, ZMod.card Fn.modulus,
      Finset.inter_univ, Finset.card_pair h01]
  rw [hfilter, ZMod.card Fn.modulus]

/-- On raw digests, the key-only forger wins with advantage `((n - 2)/n) * ((2^256 - 2)/2^256)`. -/
theorem forgeAdvantage_digestForger
    -- Take any bound on the nonces tried by a signing query.
    (fuel : Nat) :
    -- The forger wins on raw digests with advantage `((n - 2) / n) * ((2^256 - 2) / 2^256)`.
    forgeAdvantage (ecdsaScheme id) fuel digestForger =
      (((Fn.modulus - 2 : Nat) : ℝ≥0∞) / Fn.modulus) *
        ((((2 ^ 256 - 2 : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞))) := by
  have hexp : forgeAdvantage (ecdsaScheme id) fuel digestForger =
      Pr{let π ← $ᵗ (Equiv.Perm Bits256); let x ← $ᵗ (ZMod Fn.modulus)}[
        (x ≠ 0 ∧ x ≠ -1) ∧ digestForgerScalar π x ≠ 0] := by
    delta forgeAdvantage experiment
    simp only [prEvent_norm]
    refine prEvent_bind_congr_of_forall ($ᵗ (Equiv.Perm Bits256))
      (fun π => do
        let x ← $ᵗ (ZMod Fn.modulus)
        let p ← (simulateQ (impl (ecdsaScheme id) fuel π x)
          (digestForger.main (x • (ecdsaScheme id).g))).run []
        pure ((!signed p.2 p.1.1 &&
          Secp256k1.Security.verify (ecdsaScheme id) π (x • (ecdsaScheme id).g)
            p.1.1 p.1.2.1 p.1.2.2) = true))
      (fun π => do
        let x ← $ᵗ (ZMod Fn.modulus)
        pure ((x ≠ 0 ∧ x ≠ -1) ∧ digestForgerScalar π x ≠ 0))
      (fun _ b => b) (fun _ b => b) ?_
    intro π
    refine prEvent_bind_congr_of_forall ($ᵗ (ZMod Fn.modulus))
      (fun x => do
        let p ← (simulateQ (impl (ecdsaScheme id) fuel π x)
          (digestForger.main (x • (ecdsaScheme id).g))).run []
        pure ((!signed p.2 p.1.1 &&
          Secp256k1.Security.verify (ecdsaScheme id) π (x • (ecdsaScheme id).g)
            p.1.1 p.1.2.1 p.1.2.2) = true))
      (fun x => pure ((x ≠ 0 ∧ x ≠ -1) ∧ digestForgerScalar π x ≠ 0))
      (fun _ b => b) (fun _ b => b) ?_
    intro x
    rw [digestForger_run fuel π x]
    simp only [pure_bind, map_pure]
    exact congrArg prEvent (congrArg pure (propext (digestForger_win_iff π x)))
  rw [hexp, prEvent_bind_bind_swap_of_countable_left]
  have hfactor := prEvent_bind_and_eq_mul ($ᵗ (ZMod Fn.modulus))
    (fun _ => $ᵗ (Equiv.Perm Bits256))
    (fun x π => digestForgerScalar π x ≠ 0) (fun x => x ≠ 0 ∧ x ≠ -1)
    (c := (((2 ^ 256 - 2 : Nat) : ℝ≥0∞) / ((2 ^ 256 : Nat) : ℝ≥0∞)))
    (fun x _ => prEvent_perm_ne_zero _)
  rw [hfactor, prEvent_key_ne_zero_and_neg_one, mul_comm]

end EthLib.Cryptography.Secp256r1.Security
