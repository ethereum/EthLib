module

public import EthLib.Cryptography.Proofs.Sphincs.Unforgeability.Bridge.Bytes
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.Base.Prelude
public import EthLib.Cryptography.Proofs.SufCma

/-!
# Proofs: leanSPHINCS in the strong-unforgeability game

The game is the generic one, for one key, in the random oracle model.

The algorithms are EthLib's own key generation, signing and verification.

Their hash is a query to the random oracle, which is sampled lazily from an empty cache.

The adversary requests signatures of messages of its choice.

It wins with a pair that verifies and that no request returned, after at most `2^30` requests.
-/

@[expose] public section

namespace EthLib.Cryptography.Sphincs.Unforgeability.Bridge

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Sphincs
open EthLib.Cryptography.Sphincs.Constants
open HashSig (HashSpec OracleWorld)

/-- `H` in the game: a query to the random oracle. -/
abbrev H : ByteArray → OracleComp HashSpec (Vector UInt8 32) := queryH

/-- The game's hash makes one oracle call, on every path. -/
theorem isTotalQueryBound_H (x : ByteArray) : OracleComp.IsTotalQueryBound (H x) 1 :=
  (OracleComp.isQueryBound_map_iff _ _ _ _ _).2
    ((OracleComp.isQueryBound_query_iff _ _ _ _).2 Nat.one_pos)

/-- The signing oracle answers a message with a signature, or nothing when signing fails.

The signer is stateless and deterministic, so a request is the message alone. -/
abbrev SigningSpec := SufCma.SigningSpec Message Signature

/-- An adaptive adversary.

From the public key, it samples coins, queries `H`, requests signatures, and returns a forgery. -/
abbrev Adversary := SufCma.Adversary HashSpec Message Message PublicKey Signature

/-- The adversary made at most `2^30` signing requests. -/
def Valid (log : QueryLog SigningSpec) : Prop :=
  log.length ≤ SIGNATURE_LIMIT

instance (log : QueryLog SigningSpec) : Decidable (Valid log) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- `Sign(sk, m)`: a signature, or nothing when signing fails. -/
def signer (sk : SecretKey) (message : Message) : OracleComp OracleWorld (Option Signature) :=
  liftM (Except.toOption <$> signWith H sk message)

/-- `Sign(sk, m)` on each request, recorded with its answer. -/
def signingOracle (sk : SecretKey) :
    QueryImpl SigningSpec (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) :=
  QueryImpl.withLogging (signer sk)

/-- A uniform `SK.seed`: the bytes of a uniform 256-bit vector, which are uniform bytes. -/
noncomputable def sampleSeed : ProbComp Seed :=
  ofSeed <$> SphincsSecurity.sampleMasterSeed

/-- leanSPHINCS as EthLib computes it, with `H` the hash oracle.

Key generation samples `SK.seed` uniformly, and the signer keeps its key.

Its rule of use is at most `2^30` signing requests. -/
noncomputable def scheme :
    SufCma.Scheme HashSpec Message Message PublicKey SecretKey Signature where
  keyGen := liftM sampleSeed >>= fun seed => Prod.swap <$> liftM (keyGenWith H seed)
  sign sk message := (fun answer => (answer, sk)) <$> signer sk message
  verify pk message signature := liftM (verifyWith H pk message signature)
  message := id
  Admissible := Valid
  decidableAdmissible := inferInstance
  admissible_singleton _ := by
    unfold Valid SIGNATURE_LIMIT
    simp
  admissible_of_append_left log log' h := by
    unfold Valid at h ⊢
    rw [List.length_append] at h
    omega
  admissible_congr log log' h := by
    unfold Valid
    rw [← List.length_map (f := (·.1)) (as := log), ← List.length_map (f := (·.1)) (as := log'), h]

/-- The scheme's rule of use is at most `2^30` signing requests. -/
theorem scheme_admissible (log : QueryLog SigningSpec) : scheme.Admissible log ↔ Valid log :=
  Iff.rfl

/-- A request asks to sign itself. -/
theorem scheme_message (message : Message) : scheme.message message = message :=
  rfl

/-- The generic game of leanSPHINCS is EthLib's game.

That is key generation, the adversary with its oracles, then the check of its forgery. -/
theorem game_eq (adversary : Adversary) :
    SufCma.game scheme adversary = (do
      let seed ← liftM sampleSeed
      let (sk, pk) ← liftM (keyGenWith H seed)
      let ((forgery, log) : SufCma.Forgery Message Signature × QueryLog SigningSpec) ←
        (simulateQ (QueryImpl.ofLift OracleWorld
          (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) + signingOracle sk)
          (adversary.main pk)).run
      let verified ← liftM (verifyWith H pk forgery.message forgery.signature)
      return decide (Valid log ∧ ¬SufCma.Returned scheme log forgery) && verified) := by
  unfold SufCma.game
  simp only [scheme, bind_assoc, bind_map_left]
  refine bind_congr fun seed => bind_congr fun keys => ?_
  rcases keys with ⟨sk, pk⟩
  -- The signer keeps its key, so the game logs the answers of one signer.
  rw [SufCma.gameAfterKeys_of_sign_eq _ _ _ _ (signer sk) fun _ => rfl]
  rfl

/-! ## The adversary's own hash calls

A second budget counts only the adversary's own hash calls.

The calls of key generation, signing and verification then enter as a fixed additive constant. -/

/-- A query of the adversary that is a hash call, neither a coin nor a signing request. -/
def IsAdversaryHashCall : (OracleWorld + SigningSpec).Domain → Prop
  | .inl input => input.isRight = true
  | .inr _ => False

instance : DecidablePred IsAdversaryHashCall
  | .inl input => inferInstanceAs (Decidable (input.isRight = true))
  | .inr _ => inferInstanceAs (Decidable False)

/-- The game, which also returns the adversary's hash calls and its number of signing requests.

The adversary runs with a counter of its hash calls; the rest is the game above. -/
noncomputable def adversaryGameCore (adversary : Adversary) :
    OracleComp OracleWorld (Bool × Nat × Nat) := do
  let seed ← liftM sampleSeed
  let (sk, pk) ← liftM (keyGenWith H seed)
  let (((forgery, calls), log) : (SufCma.Forgery Message Signature × Nat) × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) + signingOracle sk)
      (HashSig.counted IsAdversaryHashCall (adversary.main pk))).run
  let verified ← liftM (verifyWith H pk forgery.message forgery.signature)
  return (decide (Valid log ∧ ¬SufCma.Returned scheme log forgery) && verified, calls, log.length)

/-- The game against one random oracle, from an empty cache, sampled lazily as above.

It returns the verdict, the adversary's hash calls and its number of signing requests. -/
noncomputable def adversaryExperiment (adversary : Adversary) : ProbComp (Bool × Nat × Nat) :=
  (simulateQ HashSpec.romImpl (adversaryGameCore adversary)).run' ∅

/-- In every run, the adversary makes at most `q` hash calls and `r` signing requests.

The calls of key generation, signing and verification do not count.

`r` is not capped: a run past `2^30` requests loses, but its signer calls still count. -/
def HasAdversaryQueryBound (adversary : Adversary) (q r : Nat) : Prop :=
  ∀ result ∈ support (adversaryExperiment adversary), result.2.1 ≤ q ∧ result.2.2 ≤ r

/-- The hash calls of key generation: `2 + (258 * 2^10 - 1)`. -/
def keyGenCalls : Nat := 264193

/-- A bound on the hash calls of one request: 470595 and three counter searches of `2^32`. -/
def signCalls : Nat := 470595 + 3 * MAX_COUNTER_TRIALS

/-- A bound on the hash calls of one verification: the digest, FORS and the three layers. -/
def verifyCalls : Nat := 491

/-- A bound on the scheme's calls in a run: key generation, `r` requests and one verification.

At the model's cap of 1,182,000,000 requests it is about `2^63.7`. -/
def schemeCalls (r : Nat) : Nat := keyGenCalls + r * signCalls + verifyCalls

/-- With `q` own hash calls and `r` requests, the forging probability is `<= (q + C) / 2^bits`.

`C` bounds the scheme's calls for `r` requests.

So the bound is never below `C / 2^bits`, about `2^-63.3` at 127 bits and 1,182,000,000 requests. -/
def HasAdversarySecurityBits (bits : Nat) : Prop :=
  ∀ q r adversary, HasAdversaryQueryBound adversary q r →
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) adversary ≤
      ((q + schemeCalls r : Nat) : ℝ≥0∞) / ((2 ^ bits : Nat) : ℝ≥0∞)

/-! ## The signer's long counter searches, charged apart -/

/-- The bound on a counter search that the third budget charges to every request: `2^22`. -/
def searchCap : Nat := 2 ^ 22

/-- A bound on the scheme's calls when every request but the last searches below `T`.

Key generation, `470595 + 3 T` per request, `3 * 2^32` for the last request, and verification. -/
def cappedCalls (T r : Nat) : Nat :=
  keyGenCalls + r * (470595 + 3 * T) + 3 * MAX_COUNTER_TRIALS + verifyCalls

/-- With `q` own hash calls and `r` requests, the forging probability is `<= (q + C + 1) / 2^bits`.

`C` charges each request its searches up to `2^22` counters, and one request all `2^32`.

The `1` covers the chance that some search runs past `2^22` counters.

At 127 bits and `2^30` requests, the bound is never below about `2^-73.4`. -/
def HasCappedSecurityBits (bits : Nat) : Prop :=
  ∀ q r adversary, HasAdversaryQueryBound adversary q r →
    SufCma.advantage scheme (SufCma.randomOracleModel HashSpec) adversary ≤
      ((q + cappedCalls searchCap r + 1 : Nat) : ℝ≥0∞) / ((2 ^ bits : Nat) : ℝ≥0∞)

/-! ## Signing inside the game -/

/-- The game up to its verdict: the forgery, the log of signing requests and the verification.

The game above is the verdict on this run. -/
noncomputable def gameRun (adversary : Adversary) :
    OracleComp OracleWorld (SufCma.Forgery Message Signature × QueryLog SigningSpec × Bool) := do
  let seed ← liftM sampleSeed
  let (sk, pk) ← liftM (keyGenWith H seed)
  let ((forgery, log) : SufCma.Forgery Message Signature × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) + signingOracle sk)
      (adversary.main pk)).run
  let verified ← liftM (verifyWith H pk forgery.message forgery.signature)
  return (forgery, log, verified)

/-- The probability that some signing request of the game gets no signature.

The game runs against one random oracle, from an empty cache, as above but with no cost. -/
noncomputable def signingFailure (adversary : Adversary) : ℝ≥0∞ :=
  Pr{let result ← (simulateQ HashSpec.romImpl (gameRun adversary)).run' ∅}[
    ∃ entry ∈ result.2.1, entry.2 = none]

/-- The cap on signing requests is within the model's cap of 1,182,000,000. -/
theorem signatureLimit_le : SIGNATURE_LIMIT ≤ SphincsSecurity.signatureLimit := by
  decide

end EthLib.Cryptography.Sphincs.Unforgeability.Bridge
