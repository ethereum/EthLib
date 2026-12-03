module

public import VCVio.CryptoFoundations.SignatureAlg.RomQueryCount
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.OracleComp.StatefulOracle.Basic

/-!
# Proofs: strong unforgeability of a stateful signature scheme

The game follows the leanXMSS specification draft, section "Security"; leanXMSS is one instance.

The game has one key, and the caller chooses each request, such as a message and a leaf index.

The signer keeps its key across requests and may fail, which the adversary sees.

The adversary wins with a pair that verifies and that the signer never returned.

A run whose requests break the scheme's rule of use, such as a leaf index used twice, loses.

The oracles are coins and a hash oracle, such as a random oracle.

A model answers them.

One bound charges the adversary's own hash calls, and the other every hash call of the game.
-/

@[expose] public section

namespace EthLib.Cryptography.SufCma

open OracleComp OracleSpec ENNReal

variable {ι : Type} {hs : OracleSpec ι}
  {Request Message PublicKey SecretKey Signature : Type}

/-! ## The scheme and the adversary -/

/-- The signing oracle answers a request with a signature, or nothing when signing fails. -/
abbrev SigningSpec (Request Signature : Type) := Request →ₒ Option Signature

/-- A claimed forgery: a message and a signature.

The game fixes the freshness check on this pair, so no scheme can redefine it. -/
structure Forgery (Message Signature : Type) where
  message : Message
  signature : Signature
  deriving DecidableEq

/-- A stateful signature scheme whose algorithms make coin and hash queries.

Its rule of use is the caller's duty on its requests, read on the log of a run.

The rule reads the requests only, accepts every single request, and every prefix it accepts.

These conditions keep the game winnable.

A bound on an instance holds for runs that keep its rule, so it reads with that rule. -/
structure Scheme (hs : OracleSpec ι) (Request Message PublicKey SecretKey Signature : Type) where
  /-- Key generation. -/
  keyGen : OracleComp (unifSpec + hs) (PublicKey × SecretKey)
  /-- A signature or nothing for a request, and the next key. -/
  sign : SecretKey → Request → OracleComp (unifSpec + hs) (Option Signature × SecretKey)
  /-- Verification of a signature on a message. -/
  verify : PublicKey → Message → Signature → OracleComp (unifSpec + hs) Bool
  /-- The message a request asks to sign. -/
  message : Request → Message
  /-- The rule of use, on the requests of a run with their answers, in order. -/
  Admissible : QueryLog (SigningSpec Request Signature) → Prop
  /-- The rule is decidable. -/
  decidableAdmissible : DecidablePred Admissible
  /-- One request alone keeps the rule. -/
  admissible_singleton : ∀ entry, Admissible [entry]
  /-- A prefix of a log that keeps the rule keeps it. -/
  admissible_of_append_left : ∀ log log', Admissible (log ++ log') → Admissible log
  /-- The rule reads the requests, not the signer's answers. -/
  admissible_congr : ∀ log log', log.map (·.1) = log'.map (·.1) →
    (Admissible log ↔ Admissible log')

attribute [instance] Scheme.decidableAdmissible

/-- An adaptive adversary.

From the public key, it samples coins, queries the hash, requests signatures, and returns a forgery.

It sees whether each request failed. -/
structure Adversary (hs : OracleSpec ι) (Request Message PublicKey Signature : Type) where
  main : PublicKey →
    OracleComp ((unifSpec + hs) + SigningSpec Request Signature) (Forgery Message Signature)

/-- A query of the adversary that is a hash call, neither a coin nor a request. -/
abbrev IsAdversaryHash (hs : OracleSpec ι) (Request Signature : Type) :=
  SignatureAlg.IsHashQuery (hs := hs) (M := Request) (S := Option Signature)

/-- A query of the adversary that is a signing request. -/
abbrev IsAdversaryRequest (hs : OracleSpec ι) (Request Signature : Type) :=
  SignatureAlg.IsSignQuery (hs := hs) (M := Request) (S := Option Signature)

variable (scheme : Scheme hs Request Message PublicKey SecretKey Signature)

/-- Some request for the forgery's message was answered with the forgery's signature.

Any other signature of a signed message is a strong forgery.

A request is not a message, so this reads the message of each request. -/
def Returned (log : QueryLog (SigningSpec Request Signature))
    (forgery : Forgery Message Signature) : Prop :=
  ∃ entry ∈ log, scheme.message entry.1 = forgery.message ∧ entry.2 = some forgery.signature

instance [DecidableEq Message] [DecidableEq Signature]
    (log : QueryLog (SigningSpec Request Signature)) (forgery : Forgery Message Signature) :
    Decidable (Returned scheme log forgery) :=
  inferInstanceAs (Decidable (∃ entry ∈ log, _ ∧ _))

/-! ## The game -/

/-- The signer on each request, with the key the request before it returned.

The oracle keeps the new key, and logs the request with its answer. -/
def signingOracle : QueryImpl (SigningSpec Request Signature)
    (StateT SecretKey (WriterT (QueryLog (SigningSpec Request Signature))
      (OracleComp (unifSpec + hs)))) where
  toFun request := StateT.mk fun sk => WriterT.mk
    ((fun result => (result, [⟨request, result.1⟩])) <$> scheme.sign sk request)

variable [DecidableEq Message] [DecidableEq Signature]

/-- The check of a forgery, once the adversary returned it with the log of its requests.

It wins when the forgery verifies, the log keeps the rule, and the signer never returned it. -/
def checkForgery (pk : PublicKey)
    (y : Forgery Message Signature × QueryLog (SigningSpec Request Signature)) :
    OracleComp (unifSpec + hs) Bool :=
  scheme.verify pk y.1.message y.1.signature >>= fun verified =>
    pure (decide (scheme.Admissible y.2 ∧ ¬Returned scheme y.2 y.1) && verified)

/-- The game once the keys exist: the adversary with its oracles, then the check of its forgery.

Coins and hash queries pass through, and a request goes to the signer. -/
def gameAfterKeys (adversary : Adversary hs Request Message PublicKey Signature)
    (pk : PublicKey) (sk : SecretKey) : OracleComp (unifSpec + hs) Bool :=
  ((simulateQ (QueryImpl.ofLift (unifSpec + hs)
      (StateT SecretKey (WriterT (QueryLog (SigningSpec Request Signature))
        (OracleComp (unifSpec + hs)))) + signingOracle scheme) (adversary.main pk)).run sk).run >>=
    fun x => checkForgery scheme pk (x.1.1, x.2)

/-- The game: key generation, the adversary with its oracles, then the check of its forgery.

It has one key. -/
def game (adversary : Adversary hs Request Message PublicKey Signature) :
    OracleComp (unifSpec + hs) Bool :=
  scheme.keyGen >>= fun keys => gameAfterKeys scheme adversary keys.1 keys.2

/-! ## The models -/

/-- A model of the oracles: a state, drawn once, and the answers to coins and hash queries.

The game uses the initial state and the answers supplied by the stateful oracle. -/
abbrev Model (hs : OracleSpec ι) := StatefulOracle unifSpec (unifSpec + hs)

/-- The random oracle model: coins pass through, and the hash is lazy from the empty cache. -/
noncomputable def randomOracleModel (hs : OracleSpec ι) [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] : Model hs where
  State := hs.QueryCache
  init := pure ∅
  impl := hs.romImpl

/-- The game against a model: its state is drawn, then the game runs on its answers. -/
noncomputable def runIn (model : Model hs) {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    ProbComp α :=
  model.init >>= fun state => (simulateQ model.impl oa).run' state

/-- The probability that the adversary forges against a model. -/
noncomputable def advantage (model : Model hs)
    (adversary : Adversary hs Request Message PublicKey Signature) : ℝ≥0∞ :=
  Pr{let b ← runIn model (game scheme adversary)}[b = true]

/-! ## The adversary's own calls -/

/-- **`bits` bits of strong unforgeability against a model, up to `maxSignings` requests.**

Take an adversary that itself makes at most `q` hash calls and `maxSignings` requests.

Both bounds hold on every path and for every public key.

It forges with probability at most `(q + slack) * 2^-bits`. -/
def StronglyUnforgeable (model : Model hs) (maxSignings slack bits : ℕ) : Prop :=
  -- Key generation, the signer and the final verification are not charged to `q`.
  ∀ q (adversary : Adversary hs Request Message PublicKey Signature),
    (∀ pk, IsQueryBoundP (adversary.main pk) (IsAdversaryHash hs Request Signature) q) →
    (∀ pk, IsQueryBoundP (adversary.main pk) (IsAdversaryRequest hs Request Signature)
      maxSignings) →
      advantage scheme model adversary ≤ ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits

/-! ## Every call of the game -/

/-- A query of the game that is a hash call, not a coin. -/
def IsHashCall (hs : OracleSpec ι) (t : (unifSpec + hs).Domain) : Prop :=
  t.isRight = true

instance : DecidablePred (IsHashCall hs) := fun t =>
  inferInstanceAs (Decidable (t.isRight = true))

/-- The charge of a query: `c t` for a hash call on `t`, nothing for a coin. -/
@[simp] def hashCharge (c : ι → ℕ) : (unifSpec + hs).Domain → ℕ
  | .inl _ => 0
  | .inr t => c t

/-- A hash query costs one, and a coin nothing. -/
def hashCost : (unifSpec + hs).Domain → ℕ :=
  hashCharge fun _ => 1

/-- A coin is not a hash call. -/
@[simp] theorem not_isHashCall_inl (n : unifSpec.Domain) : ¬IsHashCall hs (.inl n) := by
  simp [IsHashCall]

/-- A query of the hash oracle is a hash call. -/
@[simp] theorem isHashCall_inr (t : ι) : IsHashCall hs (.inr t) := rfl

/-- A coin costs nothing. -/
@[simp] theorem hashCost_inl (n : unifSpec.Domain) : hashCost (hs := hs) (.inl n) = 0 := rfl

/-- A hash call costs one. -/
@[simp] theorem hashCost_inr (t : ι) : hashCost (hs := hs) (.inr t) = 1 := rfl

/-- A query costs one exactly when it is a hash call. -/
theorem hashCost_eq_ite (t : (unifSpec + hs).Domain) :
    hashCost t = if IsHashCall hs t then 1 else 0 := by
  cases t <;> rfl

/-- A bound on the hash calls is a charge bound with one per hash call. -/
theorem isQueryBoundP_isHashCall_iff {β : Type} (ob : OracleComp (unifSpec + hs) β) (n : ℕ) :
    IsQueryBoundP ob (IsHashCall hs) n ↔
      PFunctor.FreeM.IsChargeBound ob (hashCost (hs := hs)) n := by
  rw [isQueryBoundP_iff_isChargeBound]
  rw [show (fun t => if IsHashCall hs t then 1 else 0) = hashCost from
    funext fun t => (hashCost_eq_ite t).symm]

/-- Coins cost nothing under the charge of hash calls. -/
theorem isChargeBound_hashCharge_liftM (c : ι → ℕ) {α : Type} (oa : ProbComp α) :
    PFunctor.FreeM.IsChargeBound (liftM oa : OracleComp (unifSpec + hs) α)
      (hashCharge (hs := hs) c) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact PFunctor.FreeM.isChargeBound_pure a
  | query_bind n k ih =>
    rw [_root_.liftM_bind]
    exact ⟨le_rfl, ih⟩

/-- A computation against a model, with the count of its hash calls.

A repeated input counts again. -/
noncomputable def countedRunIn (model : Model hs) {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    ProbComp (α × ℕ) :=
  model.init >>= fun state =>
    (simulateQ (model.impl.withAddCost hashCost) oa).run.run' state

/-- Every run of the game makes at most `q` hash calls.

It counts key generation, signing, the adversary's queries and the final verification. -/
def IsGameQueryBound (model : Model hs)
    (adversary : Adversary hs Request Message PublicKey Signature) (q : ℕ) : Prop :=
  ∀ result ∈ support (countedRunIn model (game scheme adversary)), result.2 ≤ q

/-- **`bits` bits of strong unforgeability when every hash call of the game is charged.**

An adversary whose game makes at most `q` hash calls forges with probability `<= q * 2^-bits`.

The number of requests is not bounded.

The bound is claimed for `q >= 1` only.

A game whose key generation hashes has no run with `q = 0`. -/
def StronglyUnforgeableAllCalls (model : Model hs) (bits : ℕ) : Prop :=
  ∀ q, 1 ≤ q → ∀ adversary : Adversary hs Request Message PublicKey Signature,
    IsGameQueryBound scheme model adversary q →
      advantage scheme model adversary ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ bits

/-! ## Lemmas -/

/-- A bound `x * 2^-bits` is the bound `x / 2^bits`. -/
theorem mul_inv_two_pow (x : ℝ≥0∞) (bits : ℕ) :
    x * (2 : ℝ≥0∞)⁻¹ ^ bits = x / ((2 ^ bits : ℕ) : ℝ≥0∞) := by
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

/-- Against the random oracle, the game runs from the empty cache. -/
theorem runIn_randomOracleModel [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] {α : Type}
    (oa : OracleComp (unifSpec + hs) α) :
    runIn (randomOracleModel hs) oa = (simulateQ hs.romImpl oa).run' ∅ :=
  pure_bind _ _

/-- Against the random oracle, the counted run starts from the empty cache. -/
theorem countedRunIn_randomOracleModel [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
    {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    countedRunIn (randomOracleModel hs) oa =
      (simulateQ (hs.romImpl.withAddCost hashCost) oa).run.run' ∅ :=
  pure_bind _ _

/-- The count of hash calls does not change a computation's result. -/
theorem fst_map_countedRunIn (model : Model hs) {α : Type} (oa : OracleComp (unifSpec + hs) α) :
    Prod.fst <$> countedRunIn model oa = runIn model oa := by
  -- The count is a multiplicative writer of natural numbers.
  change Prod.fst <$> (model.init >>= fun state =>
      ((simulateQ (model.impl.withAddCost hashCost) oa).run.run' state :
        ProbComp (α × Multiplicative ℕ))) = _
  rw [map_bind]
  refine bind_congr fun state => ?_
  rw [← QueryImpl.fst_map_run_simulateQ_withAddCost model.impl hashCost, StateT.run'_eq,
    StateT.run'_eq, StateT.run_map, Functor.map_map, Functor.map_map]

/-- An event of a computation's result has the same probability with the count as without. -/
theorem prEvent_countedRunIn (model : Model hs) {α : Type} (oa : OracleComp (unifSpec + hs) α)
    (P : α → Prop) :
    Pr{let result ← countedRunIn model oa}[P result.1] = Pr{let x ← runIn model oa}[P x] := by
  rw [← fst_map_countedRunIn, prEvent_map]

/-! ## A pair the signer returned never wins -/

/-- A forgery whose pair some request returned loses, whatever the verification says.

So replaying an answer of the signer never wins. -/
theorem checkForgery_eq_false_of_returned (pk : PublicKey)
    (y : Forgery Message Signature × QueryLog (SigningSpec Request Signature))
    (h : Returned scheme y.2 y.1) :
    ∀ b ∈ support (checkForgery scheme pk y), b = false := by
  intro b hb
  simp only [checkForgery, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff]
    at hb
  obtain ⟨_, _, rfl⟩ := hb
  simp [h]

/-! ## A signer whose key keeps an invariant -/

omit [DecidableEq Message] [DecidableEq Signature] in
/-- A signer whose key keeps an invariant answers each request as one logged signer.

From a key with the invariant, one computation gives the answer of both and the next key.

One computation gives both: mapped, it is the scheme's step, and its first part the signer's answer.

The next key has the invariant too.

The final key is read only through a map that is constant on keys with the invariant.

A map to a single point drops the final key. -/
theorem run_simulateQ_signingOracle_of_invariant (P : SecretKey → Prop)
    (signer : Request → OracleComp (unifSpec + hs) (Option Signature))
    (hsign : ∀ sk, P sk → ∀ request,
      ∃ c : OracleComp (unifSpec + hs) (Option Signature × {sk' // P sk'}),
        scheme.sign sk request = (fun x => (x.1, x.2.1)) <$> c ∧
          signer request = Prod.fst <$> c)
    {β : Type} (g : SecretKey → β) (b : β) (hg : ∀ sk, P sk → g sk = b)
    {α : Type} (oa : OracleComp ((unifSpec + hs) + SigningSpec Request Signature) α)
    (sk : SecretKey) (hsk : P sk) :
    (fun p => ((p.1.1, g p.1.2), p.2)) <$> ((simulateQ (QueryImpl.ofLift (unifSpec + hs)
      (StateT SecretKey (WriterT (QueryLog (SigningSpec Request Signature))
        (OracleComp (unifSpec + hs)))) + signingOracle scheme) oa).run sk).run =
      (fun p => ((p.1, b), p.2)) <$> (simulateQ (QueryImpl.ofLift (unifSpec + hs)
        (WriterT (QueryLog (SigningSpec Request Signature)) (OracleComp (unifSpec + hs))) +
          QueryImpl.withLogging ⟨signer⟩) oa).run := by
  induction oa using OracleComp.inductionOn generalizing sk with
  | pure a => simp [hg sk hsk]
  | query_bind t k ih =>
    rcases t with t | request
    · -- A coin or a hash passes through, and the key stays.
      simp
      exact bind_congr fun x => by
        simpa [Functor.map_map] using congrArg (fun z => (fun q => (q.1, x.2 ++ q.2)) <$> z)
          (ih x.1 sk hsk)
    · -- A request runs the shared computation, and the next key keeps the invariant.
      obtain ⟨c, hc, hsigner⟩ := hsign sk hsk request
      simp [signingOracle, hc, hsigner]
      exact bind_congr fun x => by
        simpa [Functor.map_map, signingOracle] using
          congrArg (fun z => (fun q : (α × β) × QueryLog (SigningSpec Request Signature) =>
            (q.1, ⟨request, x.1⟩ :: q.2)) <$> z) (ih x.1 x.2.1 x.2.2)

/-- After key generation, a signer whose key keeps an invariant logs one signer's answers.

The key that the game starts from has the invariant. -/
theorem gameAfterKeys_of_invariant
    (adversary : Adversary hs Request Message PublicKey Signature) (pk : PublicKey)
    (P : SecretKey → Prop) (signer : Request → OracleComp (unifSpec + hs) (Option Signature))
    (hsign : ∀ sk, P sk → ∀ request,
      ∃ c : OracleComp (unifSpec + hs) (Option Signature × {sk' // P sk'}),
        scheme.sign sk request = (fun x => (x.1, x.2.1)) <$> c ∧
          signer request = Prod.fst <$> c)
    (sk : SecretKey) (hsk : P sk) :
    gameAfterKeys scheme adversary pk sk =
      (simulateQ (QueryImpl.ofLift (unifSpec + hs)
        (WriterT (QueryLog (SigningSpec Request Signature)) (OracleComp (unifSpec + hs))) +
          QueryImpl.withLogging ⟨signer⟩) (adversary.main pk)).run >>= checkForgery scheme pk := by
  have h := run_simulateQ_signingOracle_of_invariant scheme P signer hsign (fun _ => ()) ()
    (fun _ _ => rfl) (adversary.main pk) sk hsk
  exact (bind_map_left _ _ fun y => checkForgery scheme pk (y.1.1, y.2)).symm.trans
    ((congrArg (· >>= _) h).trans (bind_map_left _ _ _))

/-! ## A signer that keeps its key -/

omit [DecidableEq Message] [DecidableEq Signature] in
/-- A signer that keeps its key answers each request as one logged signer.

So the game of a stateless scheme is the game with that signer alone. -/
theorem run_simulateQ_signingOracle_of_sign_eq (sk : SecretKey)
    (signer : Request → OracleComp (unifSpec + hs) (Option Signature))
    (hsign : ∀ request, scheme.sign sk request = (fun s => (s, sk)) <$> signer request)
    {α : Type} (oa : OracleComp ((unifSpec + hs) + SigningSpec Request Signature) α) :
    ((simulateQ (QueryImpl.ofLift (unifSpec + hs)
      (StateT SecretKey (WriterT (QueryLog (SigningSpec Request Signature))
        (OracleComp (unifSpec + hs)))) + signingOracle scheme) oa).run sk).run =
      (fun p => ((p.1, sk), p.2)) <$> (simulateQ (QueryImpl.ofLift (unifSpec + hs)
        (WriterT (QueryLog (SigningSpec Request Signature)) (OracleComp (unifSpec + hs))) +
          QueryImpl.withLogging ⟨signer⟩) oa).run := by
  -- The key is the invariant, and the signer's step returns it unchanged.
  have h := run_simulateQ_signingOracle_of_invariant scheme (· = sk) signer
    (fun _ h request => ⟨(fun s => (s, ⟨sk, rfl⟩)) <$> signer request,
      by rw [h, hsign, Functor.map_map], by rw [Functor.map_map, id_map']⟩)
    id sk (fun _ => id) oa sk rfl
  simpa using h

/-- After key generation, the game of a signer that keeps its key logs one signer's answers. -/
theorem gameAfterKeys_of_sign_eq
    (adversary : Adversary hs Request Message PublicKey Signature) (pk : PublicKey)
    (sk : SecretKey) (signer : Request → OracleComp (unifSpec + hs) (Option Signature))
    (hsign : ∀ request, scheme.sign sk request = (fun s => (s, sk)) <$> signer request) :
    gameAfterKeys scheme adversary pk sk =
      (simulateQ (QueryImpl.ofLift (unifSpec + hs)
        (WriterT (QueryLog (SigningSpec Request Signature)) (OracleComp (unifSpec + hs))) +
          QueryImpl.withLogging ⟨signer⟩) (adversary.main pk)).run >>= checkForgery scheme pk :=
  gameAfterKeys_of_invariant scheme adversary pk (· = sk) signer
    (fun _ h request => ⟨(fun s => (s, ⟨sk, rfl⟩)) <$> signer request,
      by rw [h, hsign, Functor.map_map], by rw [Functor.map_map, id_map']⟩) sk rfl

/-! ## A larger slack -/

/-- A bound with a slack holds with any larger slack. -/
theorem StronglyUnforgeable.of_slack_le {model : Model hs} {maxSignings slack slack' bits : ℕ}
    (h : StronglyUnforgeable scheme model maxSignings slack bits) (hslack : slack ≤ slack') :
    StronglyUnforgeable scheme model maxSignings slack' bits := fun q adversary hq hn =>
  (h q adversary hq hn).trans (by gcongr)

end EthLib.Cryptography.SufCma
