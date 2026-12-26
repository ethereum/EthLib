module

public import EthLib.Cryptography.Proofs.Bls.Security.PopBound
public import EthLib.Cryptography.Proofs.Bls.Security.MultiKey
import EthLib.Base.Proofs.MapM

/-!
# Proofs: BLS aggregates with proofs of possession against several honest keys

Against `n` honest keys with proofs, a forger wins at most `n` times as often as its guess.

The guess is a forger against one key, built from it.

Each key is that of the proof-of-possession scheme of the BLS draft, §3.3.

<https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-04#section-3.3>

The draft has no game; the order of the honest key hashes is a choice of this model.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security.Pop

open OracleComp OracleSpec ENNReal

variable {F G₁ G₂ M : Type} {n : ℕ}

/-- The oracles against `n` keys: coins, the message hash, signing by a key, the key hash. -/
abbrev MultiSpec (n : ℕ) (M G₁ G₂ : Type) :=
  unifSpec + (((M →ₒ G₂) + ((Fin n × M) →ₒ G₂)) + (G₁ →ₒ G₂))

/-- An adversary against `n` honest keys.

It receives the honest keys and their proofs, and asks for signatures under any honest key.

It returns pairs of a key and a proof, a message, and an aggregate signature. -/
structure MultiAdversary (n : ℕ) (G₁ G₂ M : Type) where
  /-- The adversary's run, with access to the oracles. -/
  main : (Fin n → G₁) → (Fin n → G₂) →
    OracleComp (MultiSpec n M G₁ G₂) (List (G₁ × G₂) × M × G₂)

/-- The state of the game against `n` keys. -/
structure MultiState (n : ℕ) (F G₁ M : Type) where
  /-- The state of the message hash and of signing, with the key of each request. -/
  msg : Security.MultiState n F M
  /-- The state of the key hash, as in the game for one key. -/
  key : Security.State F G₁

/-- The empty state, at the start of the game. -/
def MultiState.init : MultiState n F G₁ M := ⟨Security.MultiState.init, Security.State.init⟩

variable [DecidableEq M] [DecidableEq G₁] [CommRing F] [SampleableType F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]

/-- The key hash on the key part of the state. -/
def multiKeyHash (g₂ : G₂) (x : G₁) : StateT (MultiState n F G₁ M) ProbComp G₂ := fun st =>
  (fun z => (z.1, { st with key := z.2 })) <$> hash g₂ x st.key

/-- Run one oracle of the message part on the message part of the state. -/
def multiOnMsg {α : Type} (step : StateT (Security.MultiState n F M) ProbComp α) :
    StateT (MultiState n F G₁ M) ProbComp α := fun st =>
  (fun z => (z.1, { st with msg := z.2 })) <$> step st.msg

/-- The oracles of the game under the secret keys `a`. -/
def multiImpl (g₂ : G₂) (a : Fin n → F) :
    QueryImpl (MultiSpec n M G₁ G₂) (StateT (MultiState n F G₁ M) ProbComp) where
  -- Coins pass through, and the state is unchanged by them.
  toFun
    | .inl k => fun st => (·, st) <$> (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))
    | .inr (.inl (.inl m)) =>
      (multiOnMsg (multiHash g₂ m) : StateT (MultiState n F G₁ M) ProbComp G₂)
    | .inr (.inl (.inr request)) =>
      (multiOnMsg (multiSign g₂ a request) : StateT (MultiState n F G₁ M) ProbComp G₂)
    | .inr (.inr x) => (multiKeyHash g₂ x : StateT (MultiState n F G₁ M) ProbComp G₂)

/-- The adversary's run, then the hash calls that verification makes.

It returns the output, the hash of the message, and the key hash of each key in order. -/
def multiRun (adversary : MultiAdversary n G₁ G₂ M) (pks : Fin n → G₁) (proofs : Fin n → G₂) :
    OracleComp (MultiSpec n M G₁ G₂) ((List (G₁ × G₂) × M × G₂) × G₂ × List G₂) := do
  let out ← adversary.main pks proofs
  let h ← query (spec := MultiSpec n M G₁ G₂) (.inr (.inl (.inl out.2.1)))
  let hs ← out.1.mapM fun k => query (spec := MultiSpec n M G₁ G₂) (.inr (.inr k.1))
  return (out, h, hs)

/-- The proofs of the honest keys, from the key hash called on each key in order. -/
def honestProofs (g₁ : G₁) (a : Fin n → F) : OracleComp (MultiSpec n M G₁ G₂) (Fin n → G₂) :=
  -- A proof of possession of the key `a j • g1` is `a j • H'(a j • g1)`.
  (fun hs (j : Fin n) => hs[j.val]?.getD 0) <$> (List.finRange n).mapM fun j =>
    (fun z : G₂ => a j • z) <$> query (spec := MultiSpec n M G₁ G₂) (.inr (.inr (a j • g₁)))

/-- The run of the game under the secret keys `a`, from the empty state.

It hashes the honest keys in order for their proofs, then runs the adversary and verification. -/
def multiRunAt (scheme : Scheme G₁ G₂) (adversary : MultiAdversary n G₁ G₂ M) (a : Fin n → F) :
    ProbComp (((List (G₁ × G₂) × M × G₂) × G₂ × List G₂) × MultiState n F G₁ M) :=
  (simulateQ (multiImpl scheme.g₂ a) (honestProofs (M := M) scheme.g₁ a >>=
    multiRun adversary fun j => a j • scheme.g₁)).run MultiState.init

/-- The messages that key `j` was asked to sign. -/
def MultiState.signedBy (st : MultiState n F G₁ M) (j : Fin n) : List M :=
  (st.msg.signed.filter (·.1 = j)).map Prod.snd

/-- Whether the output wins against some honest key: the one-key condition for that key. -/
def multiWins (scheme : Scheme G₁ G₂) (a : Fin n → F) (st : MultiState n F G₁ M)
    (z : (List (G₁ × G₂) × M × G₂) × G₂ × List G₂) : Prop :=
  ∃ j, wins scheme (a j • scheme.g₁) (st.signedBy j) z = true

variable (F)

/-- The probability that the adversary forges against one of the `n` honest keys. -/
noncomputable def multiForgeAdvantage (scheme : Scheme G₁ G₂)
    (adversary : MultiAdversary n G₁ G₂ M) : ℝ≥0∞ :=
  Pr{let a ← $ᵗ (Fin n → F); let w ← multiRunAt scheme adversary a}[multiWins scheme a w.2 w.1]

/-- Every run makes at most `q` message hash calls and `qK` key hash calls.

The counts include signing, the honest proofs and verification. -/
def MultiHashCallBound (scheme : Scheme G₁ G₂) (adversary : MultiAdversary n G₁ G₂ M)
    (q qK : ℕ) : Prop :=
  ∀ a, ∀ w ∈ support (multiRunAt (F := F) scheme adversary a),
    w.2.msg.calls ≤ q ∧ w.2.key.calls ≤ qK

/-! ## The guess of the key -/

variable {F}

/-- The state of the game against key `i` alone: the same hashes, and the requests to `i`. -/
def MultiState.toState (i : Fin n) (st : MultiState n F G₁ M) : State F G₁ M :=
  ⟨st.msg.toState i, st.key⟩

/-- Answer the oracles against `n` keys with those of key `i` alone and known keys `b`. -/
def guessImpl (i : Fin n) (b : Fin n → F) :
    QueryImpl (MultiSpec n M G₁ G₂) (OracleComp (Spec M G₁ G₂)) where
  toFun
    | .inl k => query (spec := Spec M G₁ G₂) (.inl k)
    | .inr (.inl (.inl m)) => query (spec := Spec M G₁ G₂) (.inr (.inl (.inl m)))
    | .inr (.inl (.inr (j, m))) =>
      -- A request to key `i` goes to its signing oracle; key `j` signs as `b j • H(m)` from a hash.
      if j = i then query (spec := Spec M G₁ G₂) (.inr (.inl (.inr m)))
      else (b j • · : G₂ → G₂) <$> query (spec := Spec M G₁ G₂) (.inr (.inl (.inl m)))
    | .inr (.inr x) => query (spec := Spec M G₁ G₂) (.inr (.inr x))

/-- The proofs of the guess: key `i` keeps `proof`, and each other key `j` proves with `b j`.

The other keys are hashed in their order, as the game would hash them. -/
def guessProofs (g₁ : G₁) (i : Fin n) (b : Fin n → F) (proof : G₂) :
    OracleComp (MultiSpec n M G₁ G₂) (Fin n → G₂) :=
  (fun hs (j : Fin n) => hs[j.val]?.getD 0) <$> (List.finRange n).mapM fun j =>
    if j = i then pure proof
    else (fun z : G₂ => b j • z) <$> query (spec := MultiSpec n M G₁ G₂) (.inr (.inr (b j • g₁)))

variable (F) [NeZero n]

/-- The forger against one key: it guesses the honest key that the aggregate leaves unsigned.

It draws the other keys, and makes their proofs from the key hash in the order of the keys. -/
def MultiAdversary.guess (g₁ : G₁) (adversary : MultiAdversary n G₁ G₂ M) :
    Adversary G₁ G₂ M where
  main pk proof := do
    -- The guess `i` is uniform and independent of the adversary's view.
    let i ← (liftM ($ᵗ (Fin n)) : OracleComp (Spec M G₁ G₂) (Fin n))
    let b ← (liftM ($ᵗ (Fin n → F)) : OracleComp (Spec M G₁ G₂) (Fin n → F))
    simulateQ (guessImpl i b) (guessProofs g₁ i b proof >>=
      adversary.main (Function.update (fun j => b j • g₁) i pk))

variable {F}

omit [DecidableEq M] [DecidableEq G₁] [CommRing F] [SampleableType F] [AddCommGroup G₁]
  [Module F G₁] [NeZero n] in
/-- An oracle of the message part against `n` keys, read for key `i`, keeps the key part. -/
private theorem map_toState_multiOnMsg {α : Type} (i : Fin n)
    (step : StateT (Security.MultiState n F M) ProbComp α) (st : MultiState n F G₁ M) :
    Prod.map id (MultiState.toState i) <$> multiOnMsg step st =
      (fun z => (z.1, { st.toState i with msg := z.2 })) <$>
        (Prod.map id (Security.MultiState.toState i) <$> step st.msg) := by
  simp only [multiOnMsg, Functor.map_map]
  rfl

omit [NeZero n] [AddCommGroup G₁] [Module F G₁] in
/-- Each oracle against `n` keys, read for key `i`, is the guess's oracle against key `i`. -/
private theorem map_toState_multiImpl (g₂ : G₂) (a : F) (i : Fin n) (b : Fin n → F)
    (q : (MultiSpec n M G₁ G₂).Domain) (st : MultiState n F G₁ M) :
    Prod.map id (MultiState.toState i) <$>
        (multiImpl g₂ (Function.update b i a) q).run st =
      (simulateQ (impl g₂ a) (guessImpl i b q)).run (st.toState i) := by
  rcases q with k | ((m | ⟨j, m⟩) | x)
  · simp only [guessImpl, simulateQ_HasQuery_query]
    change Prod.map id (MultiState.toState i) <$>
        ((·, st) <$> (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))) =
      (·, st.toState i) <$> (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))
    rw [Functor.map_map]
    rfl
  · simp only [guessImpl, simulateQ_HasQuery_query]
    change Prod.map id (MultiState.toState i) <$> multiOnMsg (multiHash g₂ m) st = _
    rw [map_toState_multiOnMsg, Security.map_toState_multiHash]
    rfl
  · by_cases hj : j = i
    · subst hj
      simp only [guessImpl, ↓reduceIte, simulateQ_HasQuery_query]
      change Prod.map id (MultiState.toState j) <$>
          multiOnMsg (multiSign g₂ (Function.update b j a) (j, m)) st = _
      rw [map_toState_multiOnMsg, Security.map_toState_multiSign_self, Function.update_self]
      rfl
    · simp only [guessImpl, hj, ↓reduceIte, simulateQ_map, simulateQ_HasQuery_query, StateT.run_map]
      change Prod.map id (MultiState.toState i) <$>
          multiOnMsg (multiSign g₂ (Function.update b i a) (j, m)) st =
        (fun p => (b j • p.1, p.2)) <$>
          ((fun z => (z.1, { st.toState i with msg := z.2 })) <$> hash g₂ m (st.msg.toState i))
      rw [map_toState_multiOnMsg, Security.map_toState_multiSign_of_ne _ _ hj,
        Function.update_of_ne hj]
      simp only [Functor.map_map]
  · -- The key hash runs on the key part, which the reading for key `i` keeps.
    simp only [guessImpl, simulateQ_HasQuery_query]
    change Prod.map id (MultiState.toState i) <$>
        ((fun z => (z.1, { st with key := z.2 })) <$> hash g₂ x st.key) =
      (fun z => (z.1, { st.toState i with key := z.2 })) <$> hash g₂ x st.key
    rw [Functor.map_map]
    rfl

omit [NeZero n] [AddCommGroup G₁] [Module F G₁] in
/-- A run against `n` keys, read for key `i`, is the guess's run against key `i`. -/
private theorem map_toState_run (g₂ : G₂) (a : F) (i : Fin n) (b : Fin n → F)
    {α : Type} (oa : OracleComp (MultiSpec n M G₁ G₂) α) (st : MultiState n F G₁ M) :
    Prod.map id (MultiState.toState i) <$>
        (simulateQ (multiImpl g₂ (Function.update b i a)) oa).run st =
      (simulateQ (impl g₂ a) (simulateQ (guessImpl i b) oa)).run (st.toState i) := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ _
    (map_toState_multiImpl g₂ a i b) oa st

omit [DecidableEq M] [DecidableEq G₁] in
/-- The run of the guess draws `i` and `b`, then runs the game under the guess's oracles. -/
private theorem run_guess (g₁ : G₁) (adversary : MultiAdversary n G₁ G₂ M) (pk : G₁)
    (proof : G₂) :
    run (adversary.guess F g₁) pk proof =
      (liftM ($ᵗ (Fin n)) : OracleComp (Spec M G₁ G₂) (Fin n)) >>= fun i =>
        (liftM ($ᵗ (Fin n → F)) : OracleComp (Spec M G₁ G₂) (Fin n → F)) >>= fun b =>
          simulateQ (guessImpl i b) (guessProofs g₁ i b proof >>=
            multiRun adversary (Function.update (fun j => b j • g₁) i pk)) := by
  simp only [run, MultiAdversary.guess, multiRun, bind_assoc, simulateQ_bind]
  refine bind_congr fun i => bind_congr fun b => bind_congr fun proofs =>
    bind_congr fun out => ?_
  rw [simulateQ_list_mapM]
  simp [guessImpl, simulateQ_pure]

/-- Running the guess after the game's key hash runs the game against `n` keys, read for `i`. -/
private theorem run_impl_guess
    -- The base points, an adversary against `n` keys, the honest secret `a` and its scalar `t`.
    (g₁ : G₁) (g₂ : G₂) (adversary : MultiAdversary n G₁ G₂ M)
    (a t : F) :
    -- The guess on the honest key `a g1` and its proof, after that key's hash, runs as follows.
    (simulateQ (impl g₂ a) (run (adversary.guess F g₁) (a • g₁) (a • t • g₂))).run
        (State.withKey (a • g₁) t) =
      -- It draws a guess `i` and scalars `b`.
      $ᵗ (Fin n) >>= fun i => $ᵗ (Fin n → F) >>= fun b =>
        -- It reads for key `i` the game against `n` keys, with the secret `a` at `i`.
        Prod.map id (MultiState.toState i) <$>
          (simulateQ (multiImpl g₂ (Function.update b i a))
            (guessProofs g₁ i b (a • t • g₂) >>=
              multiRun adversary fun j => Function.update b i a j • g₁)).run
            -- The key part starts with the honest key `a g1` and its scalar `t`, after one call.
            ⟨Security.MultiState.init, ⟨[(a • g₁, t)], [], 1⟩⟩ := by
  have hcoins := fun {α : Type} (p : ProbComp α) =>
    Security.run_simulateQ_liftM_of_coins (impl (M := M) (G₁ := G₁) g₂ a) (fun _ _ => rfl) p
  have hpk : ∀ i (b : Fin n → F), Function.update (fun j => b j • g₁) i (a • g₁) =
      fun j => Function.update b i a j • g₁ := fun i b =>
    (Function.comp_update (· • g₁) b i a).symm
  rw [run_guess, simulateQ_bind, StateT.run_bind, hcoins, bind_map_left]
  refine bind_congr fun i => ?_
  rw [simulateQ_bind, StateT.run_bind, hcoins, bind_map_left]
  refine bind_congr fun b => ?_
  rw [hpk, map_toState_run]
  rfl

/-- The state of the game, with the key hash table read as a map. -/
private abbrev ViewState (n : ℕ) (F G₁ M : Type) :=
  Security.MultiState n F M × ((G₁ → Option F) × ℕ)

/-- The state of the game, read with the key hash table as a map. -/
private def MultiState.view (st : MultiState n F G₁ M) : ViewState n F G₁ M :=
  (st.msg, State.view st.key)

/-- The oracles of the game under the secret keys `a`, with the key hash on the map. -/
private def viewImpl (g₂ : G₂) (a : Fin n → F) :
    QueryImpl (MultiSpec n M G₁ G₂) (StateT (ViewState n F G₁ M) ProbComp) where
  toFun
    | .inl k => fun s => (·, s) <$> (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))
    | .inr (.inl (.inl m)) => fun s => (fun z => (z.1, (z.2, s.2))) <$> multiHash g₂ m s.1
    | .inr (.inl (.inr request)) => fun s =>
      (fun z => (z.1, (z.2, s.2))) <$> multiSign g₂ a request s.1
    | .inr (.inr x) => fun s => (fun z => (z.1, (s.1, z.2))) <$> State.viewHash g₂ x s.2

omit [AddCommGroup G₁] [Module F G₁] [NeZero n] in
/-- Each oracle of the game, read with the key hash table as a map, is the oracle on the map. -/
private theorem map_view_multiImpl (g₂ : G₂) (a : Fin n → F) (q : (MultiSpec n M G₁ G₂).Domain)
    (st : MultiState n F G₁ M) :
    Prod.map id MultiState.view <$> (multiImpl g₂ a q).run st = (viewImpl g₂ a q).run st.view := by
  rcases q with k | ((m | request) | x)
  · change Prod.map id MultiState.view <$>
        ((·, st) <$> (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))) =
      (·, st.view) <$> (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))
    rw [Functor.map_map]
    rfl
  · change Prod.map id MultiState.view <$>
        ((fun z => (z.1, { st with msg := z.2 })) <$> multiHash g₂ m st.msg) =
      (fun z => (z.1, (z.2, State.view st.key))) <$> multiHash g₂ m st.msg
    rw [Functor.map_map]
    rfl
  · change Prod.map id MultiState.view <$>
        ((fun z => (z.1, { st with msg := z.2 })) <$> multiSign g₂ a request st.msg) =
      (fun z => (z.1, (z.2, State.view st.key))) <$> multiSign g₂ a request st.msg
    rw [Functor.map_map]
    rfl
  · change Prod.map id MultiState.view <$>
        ((fun z => (z.1, { st with key := z.2 })) <$> hash g₂ x st.key) =
      (fun z => (z.1, (st.msg, z.2))) <$> State.viewHash g₂ x (State.view st.key)
    rw [← State.map_view_hash, Functor.map_map, Functor.map_map]
    rfl

omit [AddCommGroup G₁] [Module F G₁] [NeZero n] in
/-- A run of the game, read with the key hash table as a map, is the run on the map. -/
private theorem map_view_run (g₂ : G₂) (a : Fin n → F) {α : Type}
    (oa : OracleComp (MultiSpec n M G₁ G₂) α) (st : MultiState n F G₁ M) :
    Prod.map id MultiState.view <$> (simulateQ (multiImpl g₂ a) oa).run st =
      (simulateQ (viewImpl g₂ a) oa).run st.view :=
  OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ _ (map_view_multiImpl g₂ a) oa st

omit [AddCommGroup G₁] [Module F G₁] [NeZero n] in
/-- A key query on the map is the hash on the map, and keeps the message part. -/
private theorem run_viewImpl_keyQuery (g₂ : G₂) (a : Fin n → F) (x : G₁)
    (s : ViewState n F G₁ M) :
    (simulateQ (viewImpl g₂ a) (query (spec := MultiSpec n M G₁ G₂) (.inr (.inr x)))).run s =
      (fun w => (w.1, (s.1, w.2))) <$> State.viewHash g₂ x s.2 := by
  simp only [simulateQ_HasQuery_query]
  rfl

omit [AddCommGroup G₁] [Module F G₁] [NeZero n] in
/-- Two key hashes on the map, then any continuation, give the same law in either order. -/
private theorem run_viewImpl_query_comm
    -- The base point, the secret scalars `a`, two keys `x` and `y`, and a result type.
    (g₂ : G₂) (a : Fin n → F) (x y : G₁) {β : Type}
    -- A continuation `k` on the two hashes, and a state `s` with the key table as a map.
    (k : G₂ → G₂ → OracleComp (MultiSpec n M G₁ G₂) β) (s : ViewState n F G₁ M) :
    -- The first run, from `s`, hashes `x`, then `y`, then runs `k` on the two hashes.
    (simulateQ (viewImpl g₂ a) (do
      let p ← query (spec := MultiSpec n M G₁ G₂) (.inr (.inr x))
      let q ← query (spec := MultiSpec n M G₁ G₂) (.inr (.inr y))
      k p q)).run s =ᵈ
    -- It has the law of the second run, from `s`, in the other order.
    (simulateQ (viewImpl g₂ a) (do
      -- This run hashes `y` first.
      let q ← query (spec := MultiSpec n M G₁ G₂) (.inr (.inr y))
      -- This run then hashes `x`, and runs `k` on the hash of `x`, then that of `y`.
      let p ← query (spec := MultiSpec n M G₁ G₂) (.inr (.inr x))
      k p q)).run s := by
  simp only [simulateQ_bind, StateT.run_bind, run_viewImpl_keyQuery, bind_map_left]
  have e := EvalDistEq.bind_left (State.viewHash_comm g₂ x y s.2)
    fun r => (simulateQ (viewImpl g₂ a) (k r.1.1 r.1.2)).run (s.1, r.2)
  simpa only [bind_assoc, pure_bind] using e

omit [AddCommGroup G₁] [Module F G₁] [NeZero n] in
/-- A key hash moves before a list of key hashes, keeping the law of the run. -/
private theorem run_viewImpl_mapM_query_comm
    -- The base point, the secret scalars `a`, a key `x`, an index type and a result type.
    (g₂ : G₂) (a : Fin n → F) (x : G₁) {ι β : Type}
    -- A scalar `c j` and a key `y j` for each index `j`.
    (c : ι → F) (y : ι → G₁) :
    -- For every list `pre` of indices, continuation `k` and state `s`, it holds.
    ∀ (pre : List ι) (k : List G₂ → G₂ → OracleComp (MultiSpec n M G₁ G₂) β)
      (s : ViewState n F G₁ M),
    -- The first run, from `s`, hashes the keys of `pre`, then `x`, then runs `k`.
    (simulateQ (viewImpl g₂ a) (do
      -- This run hashes each `y j` of `pre` in order and scales the hash by `c j`.
      let hs ← pre.mapM fun j =>
        (fun z : G₂ => c j • z) <$> query (spec := MultiSpec n M G₁ G₂) (.inr (.inr (y j)))
      -- This run then hashes `x`, and runs `k` on the scaled hashes and the hash of `x`.
      let h ← query (spec := MultiSpec n M G₁ G₂) (.inr (.inr x))
      k hs h)).run s =ᵈ
    -- It has the law of the second run, from `s`, that hashes `x` first.
    (simulateQ (viewImpl g₂ a) (do
      -- This run hashes `x` first.
      let h ← query (spec := MultiSpec n M G₁ G₂) (.inr (.inr x))
      -- This run then hashes each `y j` of `pre` in order, scales it by `c j`, and runs `k`.
      let hs ← pre.mapM fun j =>
        (fun z : G₂ => c j • z) <$> query (spec := MultiSpec n M G₁ G₂) (.inr (.inr (y j)))
      k hs h)).run s
  | [], k, s => by
    simp only [List.mapM_nil, pure_bind]
    exact EvalDistEq.refl _
  | j :: rest, k, s => by
    simp only [List.mapM_cons, bind_assoc, pure_bind, bind_map_left]
    -- Move the hash of `x` past the rest, then past the hash of `y j`.
    refine EvalDistEq.trans (my := (simulateQ (viewImpl g₂ a) (do
        let q : G₂ ← query (spec := MultiSpec n M G₁ G₂) (.inr (.inr (y j)))
        let h ← query (spec := MultiSpec n M G₁ G₂) (.inr (.inr x))
        let bs ← rest.mapM fun j =>
          (fun z : G₂ => c j • z) <$> query (spec := MultiSpec n M G₁ G₂) (.inr (.inr (y j)))
        k (c j • q :: bs) h)).run s) ?_ ?_
    · exact run_simulateQ_bind_evalDistEq _ _ (fun q s' =>
        run_viewImpl_mapM_query_comm g₂ a x c y rest (fun bs h => k (c j • q :: bs) h) s') s
    · exact run_viewImpl_query_comm g₂ a (y j) x (fun q h => do
        let bs ← rest.mapM fun j =>
          (fun z : G₂ => c j • z) <$> query (spec := MultiSpec n M G₁ G₂) (.inr (.inr (y j)))
        k (c j • q :: bs) h) s

omit [DecidableEq M] [DecidableEq G₁] [SampleableType F] [NeZero n] in
/-- Away from key `i`, the guess's proofs are the game's under the keys with `a` at `i`. -/
private theorem guessProofs_mapM_of_ne (g₁ : G₁) (i : Fin n) (b : Fin n → F) (a : F)
    (l : List (Fin n)) (hl : ∀ j ∈ l, j ≠ i) (proof : G₂) :
    (l.mapM (m := OracleComp (MultiSpec n M G₁ G₂)) fun j => if j = i then pure proof
      else (fun z : G₂ => b j • z) <$>
        query (spec := MultiSpec n M G₁ G₂) (.inr (.inr (b j • g₁)))) =
    l.mapM fun j => (fun z : G₂ => Function.update b i a j • z) <$>
      query (spec := MultiSpec n M G₁ G₂) (.inr (.inr (Function.update b i a j • g₁))) := by
  refine Base.mapM_congr fun j hj => ?_
  simp only [hl j hj, ↓reduceIte]
  rw [Function.update_of_ne (hl j hj)]

omit [NeZero n] in
/-- After the game's hash of key `i`, the guess's setup has the law of the game's setup. -/
private theorem setup_evalDistEq
    -- The base points, a guess `i`, scalars `b` and the honest secret `a`.
    (g₁ : G₁) (g₂ : G₂) (i : Fin n) (b : Fin n → F) (a : F)
    -- A continuation `K` on the proofs of the keys.
    {β : Type} (K : (Fin n → G₂) → OracleComp (MultiSpec n M G₁ G₂) β) :
    -- The guess draws `t`, makes its proofs with `a t g2` for key `i`, then runs `K`.
    ($ᵗ F >>= fun t => (simulateQ (viewImpl g₂ (Function.update b i a))
        (guessProofs g₁ i b (a • t • g₂) >>= K)).run
        -- It starts from a key map that sends `a g1` to `t`, after one call.
        (Security.MultiState.init, (Function.update (fun _ => none) (a • g₁) (some t), 1))) =ᵈ
      -- It has the law of the game's proofs, with the secret `a` at `i`, then `K`.
      (simulateQ (viewImpl g₂ (Function.update b i a))
        (honestProofs g₁ (Function.update b i a) >>= K)).run
        -- The game starts from the empty key map and no call.
        (Security.MultiState.init, (fun _ => none, 0)) := by
  -- The guess proves key `i` with the hash of its key, drawn first.
  --
  -- The game hashes the keys in order.

  -- The game's hash of `a • g1` draws the scalar `t`.
  have h1 : (simulateQ (viewImpl g₂ (Function.update b i a))
      (query (spec := MultiSpec n M G₁ G₂) (.inr (.inr (a • g₁))) >>= fun h : G₂ =>
        guessProofs g₁ i b (a • h) >>= K)).run (Security.MultiState.init, (fun _ => none, 0)) =
      $ᵗ F >>= fun t => (simulateQ (viewImpl g₂ (Function.update b i a))
        (guessProofs g₁ i b (a • t • g₂) >>= K)).run
        (Security.MultiState.init, (Function.update (fun _ => none) (a • g₁) (some t), 1)) := by
    rw [simulateQ_bind, StateT.run_bind, run_viewImpl_keyQuery]
    simp only [State.viewHash, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  rw [← h1]
  -- Split the keys at `i`; every other key proves in the guess as it does in the game.
  obtain ⟨pre, post, hL⟩ := List.append_of_mem (List.mem_finRange i)
  have hnd := List.nodup_finRange n
  rw [hL, List.nodup_append, List.nodup_cons] at hnd
  have hpre : ∀ j ∈ pre, j ≠ i := fun j hj => hnd.2.2 j hj i (by simp)
  have hpost : ∀ j ∈ post, j ≠ i := fun j hj h => hnd.2.1.1 (h ▸ hj)
  simp only [guessProofs, honestProofs, hL, List.mapM_append, List.mapM_cons,
    ↓reduceIte, Function.update_self, guessProofs_mapM_of_ne g₁ i b a pre hpre,
    guessProofs_mapM_of_ne g₁ i b a post hpost, bind_map_left, map_bind, bind_assoc, pure_bind]
  rw [Function.update_self]
  -- The hash of `a • g1` moves past the keys before `i`.
  exact (run_viewImpl_mapM_query_comm g₂ (Function.update b i a) (a • g₁)
    (Function.update b i a) (fun j => Function.update b i a j • g₁) pre _ _).symm

/-! ## The bound against `n` keys -/

/-- What a run of the game for one key shows: the output, the signed messages, both counts. -/
private def oneShow (w : Output G₁ G₂ M × State F G₁ M) : Output G₁ G₂ M × List M × ℕ × ℕ :=
  (w.1, w.2.msg.signed, w.2.msg.calls, w.2.key.calls)

/-- What a run of the game against `n` keys shows for key `i`. -/
private def multiShow (i : Fin n) (y : Output G₁ G₂ M × MultiState n F G₁ M) :
    Output G₁ G₂ M × List M × ℕ × ℕ :=
  (y.1, y.2.signedBy i, y.2.msg.calls, y.2.key.calls)

/-- What a run on the map shows for key `i`. -/
private def viewShow (i : Fin n) (w : Output G₁ G₂ M × ViewState n F G₁ M) :
    Output G₁ G₂ M × List M × ℕ × ℕ :=
  (w.1, (w.2.1.signed.filter (·.1 = i)).map Prod.snd, w.2.1.calls, w.2.2.2)

variable (F) in
/-- The run of the guess against the key `a • g1`, after the game's hash of that key. -/
private def guessRunAt (scheme : Scheme G₁ G₂) (adversary : MultiAdversary n G₁ G₂ M) (a : F) :
    ProbComp (Output G₁ G₂ M × List M × ℕ × ℕ) :=
  $ᵗ F >>= fun t => oneShow <$> (simulateQ (impl scheme.g₂ a)
    (run (adversary.guess F scheme.g₁) (a • scheme.g₁) (a • (t • scheme.g₂)))).run
      (State.withKey (a • scheme.g₁) t)

/-- The run of the guess has the law of the game against `n` keys, read for a uniform key `i`.

Key `i` has the secret `a`, and the other keys uniform secrets. -/
private theorem guessRunAt_evalDistEq (scheme : Scheme G₁ G₂)
    (adversary : MultiAdversary n G₁ G₂ M) (a : F) :
    guessRunAt F scheme adversary a =ᵈ ($ᵗ (Fin n) >>= fun i => $ᵗ (Fin n → F) >>= fun b =>
      multiShow i <$> multiRunAt scheme adversary (Function.update b i a)) := by
  -- The guess's run is the game's run on the map, after the draw of the honest key's scalar.
  have e1 : guessRunAt F scheme adversary a = $ᵗ F >>= fun t => $ᵗ (Fin n) >>= fun i =>
      $ᵗ (Fin n → F) >>= fun b => viewShow i <$>
        (simulateQ (viewImpl scheme.g₂ (Function.update b i a))
          (guessProofs scheme.g₁ i b (a • t • scheme.g₂) >>=
            multiRun adversary fun j => Function.update b i a j • scheme.g₁)).run
          (Security.MultiState.init,
            (Function.update (fun _ => none) (a • scheme.g₁) (some t), 1)) := by
    unfold guessRunAt
    refine bind_congr fun t => ?_
    rw [run_impl_guess, map_bind]
    refine bind_congr fun i => ?_
    rw [map_bind]
    refine bind_congr fun b => ?_
    rw [Functor.map_map, ← State.view_singleton]
    change (viewShow i ∘ Prod.map id MultiState.view) <$> _ = _
    rw [comp_map, map_view_run]
    rfl
  rw [e1]
  -- Draw the guess and the other keys before the scalar.
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun i => ?_)
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun b => ?_)
  have e2 : multiShow i <$> multiRunAt scheme adversary (Function.update b i a) =
      viewShow i <$> (simulateQ (viewImpl scheme.g₂ (Function.update b i a))
        (honestProofs scheme.g₁ (Function.update b i a) >>=
          multiRun adversary fun j => Function.update b i a j • scheme.g₁)).run
        (Security.MultiState.init, (fun _ => none, 0)) := by
    unfold multiRunAt
    change (viewShow i ∘ Prod.map id MultiState.view) <$> _ = _
    rw [comp_map, map_view_run]
    rfl
  have h3 := EvalDistEq.map_congr (viewShow i) (setup_evalDistEq scheme.g₁ scheme.g₂ i b a
    (multiRun adversary fun j => Function.update b i a j • scheme.g₁))
  rw [map_bind] at h3
  rw [e2]
  exact h3

variable (F)

/-- A forger against `n` keys wins at most `n` times as often as its guess against one key. -/
theorem multiForgeAdvantage_le (scheme : Scheme G₁ G₂) (adversary : MultiAdversary n G₁ G₂ M) :
    multiForgeAdvantage F scheme adversary ≤
      n * forgeAdvantage F scheme (adversary.guess F scheme.g₁) := by
  have hforge : forgeAdvantage F scheme (adversary.guess F scheme.g₁) =
      prEvent ($ᵗ F >>= fun a => (fun z => wins scheme (a • scheme.g₁) z.2.1 z.1 = true) <$>
        guessRunAt F scheme adversary a) := by
    let : MeasurableSpace F := ⊤
    rw [forgeAdvantage_eq_lintegral, prEvent_bind_of_discrete]
    refine MeasureTheory.lintegral_congr fun a => ?_
    rw [guessRunAt, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr fun t => ?_
    rw [Functor.map_map]
    rfl
  rw [hforge]
  exact Security.prEvent_multi_le_mul_guess_of_evalDistEq (multiRunAt scheme adversary)
    (guessRunAt F scheme adversary) multiShow (guessRunAt_evalDistEq scheme adversary)
    (fun k y => multiWins scheme k y.2 y.1)
    (fun a z => wins scheme (a • scheme.g₁) z.2.1 z.1 = true) fun _ _ hy => hy

/-- The guess makes as many hash calls as the forger against `n` keys. -/
theorem hashCallBound_guess (scheme : Scheme G₁ G₂) (adversary : MultiAdversary n G₁ G₂ M)
    {q qK : ℕ} (hq : MultiHashCallBound F scheme adversary q qK) :
    HashCallBound F scheme (adversary.guess F scheme.g₁) q qK := by
  intro z hz
  unfold experiment at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨a, -, hz⟩ := hz
  rw [mem_support_bind_iff, StateT.run_bind, keyHash_run_init, bind_map_left] at hz
  obtain ⟨⟨w, st⟩, hp, hz⟩ := hz
  rw [mem_support_bind_iff] at hp
  obtain ⟨t, -, hp⟩ := hp
  simp only [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  show st.msg.calls ≤ q ∧ st.key.calls ≤ qK
  -- The run shows its counts, which a run against `n` keys also shows.
  have hshow : oneShow (w, st) ∈ support (guessRunAt F scheme adversary a) := by
    rw [guessRunAt, mem_support_bind_iff]
    exact ⟨t, by simp, by rw [support_map]; exact ⟨(w, st), hp, rfl⟩⟩
  rw [support_eq_of_evalDistEq (guessRunAt_evalDistEq scheme adversary a)] at hshow
  simp only [mem_support_bind_iff, support_map, Set.mem_image] at hshow
  obtain ⟨i, -, b, -, y, hy, hyz⟩ := hshow
  obtain ⟨h1, h2⟩ := hq _ y hy
  simp only [multiShow, oneShow, Prod.mk.injEq] at hyz
  exact ⟨by rw [← hyz.2.2.1]; exact h1, by rw [← hyz.2.2.2]; exact h2⟩

/-- **Unforgeability of BLS aggregates with proofs of possession against `n` honest keys.** -/
theorem multiForgeAdvantage_le_coCdhAdvantage
    -- A field of scalars, acting on both groups.
    {F : Type} [Field F] [SampleableType F]
    [Module F G₁] [Module F G₂] [DecidableEq G₂]
    -- The scheme is sound: its test decides co-Diffie-Hellman tuples.
    (scheme : Scheme G₁ G₂) (hsound : scheme.Sound F)
    -- Every element of `G1` is a multiple of `g1`.
    (hgen : ∀ x : G₁, ∃ sk : F, x = sk • scheme.g₁)
    -- An adversary against `n` honest keys.
    (adversary : MultiAdversary n G₁ G₂ M)
    -- The budget `q` of message hash calls is at least 1.
    {q qK : ℕ} (hq0 : 0 < q)
    -- The budget `qK` of key hash calls is at most the characteristic of `F`.
    (hchar : qK ≤ ringChar F)
    -- With signing, honest proofs and verification: at most `q` message and `qK` key hash calls.
    (hq : MultiHashCallBound F scheme adversary q qK) :
    -- The forging advantage is at most `n` times the one-key bound of the guess.
    multiForgeAdvantage F scheme adversary ≤
      -- That one-key bound is `q` times the co-CDH advantage of the reduction on the guess.
      n * (q * coCdhAdvantage F scheme.g₁ scheme.g₂
          (reduction (F := F) scheme.g₂ (adversary.guess F scheme.g₁) q) +
        -- Plus `(q + qK - 1) / |F|`.
        ((q + qK - 1 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹) :=
  (multiForgeAdvantage_le F scheme adversary).trans
    (mul_le_mul_right (forgeAdvantage_le scheme hsound hgen _ hq0 hchar
      (hashCallBound_guess F scheme adversary hq)) _)

end EthLib.Cryptography.Bls.Security.Pop
