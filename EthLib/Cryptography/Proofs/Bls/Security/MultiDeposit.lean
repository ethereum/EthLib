module

public import EthLib.Cryptography.Proofs.Bls.Security.DepositBound
public import EthLib.Cryptography.Proofs.Bls.Security.MultiKey

/-!
# Proofs: BLS aggregates registered by deposits against several honest keys

Against `n` honest keys, a deposit-signature aggregate forger loses at most a factor `n`.

The adversary wins if some honest key appears in the aggregate and never signed its message.

Every key in the aggregate still carries a valid deposit signature on its `(key, extra)` pair.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security.Deposit

open OracleComp OracleSpec ENNReal

variable {F G₁ G₂ M D : Type} {n : ℕ}

/-- The oracles against `n` keys: coins, one shared hash on messages and deposits, and signing.

Key `j` signs any message, and any deposit for its own key. -/
abbrev MultiSpec (n : ℕ) (M G₁ D G₂ : Type) :=
  unifSpec + (((Sum M (G₁ × D)) →ₒ G₂) + ((Fin n × Sum M D) →ₒ G₂))

/-- An adversary against aggregates registered by deposits, with `n` honest keys.

It receives all `n` honest keys and returns deposit triples, a message and an aggregate. -/
structure MultiAdversary (n : ℕ) (G₁ G₂ M D : Type) where
  /-- The adversary's run, with access to the oracles. -/
  main : (Fin n → G₁) → OracleComp (MultiSpec n M G₁ D G₂) (List (G₁ × D × G₂) × M × G₂)

/-- The state of the deposit-signature game against `n` honest keys. -/
structure MultiState (n : ℕ) (F G₁ D M : Type) where
  /-- The non-deposit message hash table, signing log across all `n` keys, and call count. -/
  msg : Security.MultiState n F M
  /-- Each hashed deposit pair once, in order of its first hash call, with its scalar. -/
  depTable : List ((G₁ × D) × F)
  /-- The number of deposit hash calls so far, repeated pairs included. -/
  depCalls : ℕ

/-- The empty state, at the start of the game. -/
def MultiState.init : MultiState n F G₁ D M := ⟨Security.MultiState.init, [], 0⟩

/-- The state of the game against key `i` alone: the same hashes, and the requests to `i`. -/
def MultiState.toState (i : Fin n) (st : MultiState n F G₁ D M) : State F G₁ D M :=
  ⟨st.msg.toState i, st.depTable, st.depCalls⟩

variable [DecidableEq M] [DecidableEq G₁] [DecidableEq D] [CommRing F] [SampleableType F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]

/-- Run one non-deposit multi-key oracle on the message part of the state. -/
def multiOnMsg {α : Type} (step : StateT (Security.MultiState n F M) ProbComp α) :
    StateT (MultiState n F G₁ D M) ProbComp α := fun st =>
  (fun z => (z.1, { st with msg := z.2 })) <$> step st.msg

/-- The deposit half of the shared random oracle on the multi-key state. -/
def multiDepHash (g₂ : G₂) (p : G₁ × D) : StateT (MultiState n F G₁ D M) ProbComp G₂ := fun st =>
  (fun z => (z.1, { st with depTable := z.2.depTable, depCalls := z.2.depCalls })) <$>
    depHash (M := M) g₂ p ⟨Security.State.init, st.depTable, st.depCalls⟩

/-- The deposit signing oracle for `n` keys: key `j` returns `a j • H(pks j, d)`. -/
def multiDepSign (g₂ : G₂) (a : Fin n → F) (pks : Fin n → G₁) (j : Fin n) (d : D) :
    StateT (MultiState n F G₁ D M) ProbComp G₂ := fun st =>
  (fun z => (a j • z.1, z.2)) <$> multiDepHash g₂ (pks j, d) st

/-- The oracles of the deposit-signature game under secret keys `a` and public keys `pks`. -/
def multiImpl (g₂ : G₂) (a : Fin n → F) (pks : Fin n → G₁) :
    QueryImpl (MultiSpec n M G₁ D G₂) (StateT (MultiState n F G₁ D M) ProbComp)
  | .inl k => fun st => (·, st) <$> (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))
  | .inr (.inl (.inl m)) =>
      (multiOnMsg (multiHash g₂ m) : StateT (MultiState n F G₁ D M) ProbComp G₂)
  | .inr (.inl (.inr p)) =>
      (multiDepHash g₂ p : StateT (MultiState n F G₁ D M) ProbComp G₂)
  | .inr (.inr (j, .inl m)) =>
      (multiOnMsg (multiSign g₂ a (j, m)) : StateT (MultiState n F G₁ D M) ProbComp G₂)
  | .inr (.inr (j, .inr d)) =>
      (multiDepSign g₂ a pks j d : StateT (MultiState n F G₁ D M) ProbComp G₂)

/-- The adversary's run, then the deposit and message hash calls of verification. -/
def multiRun (adversary : MultiAdversary n G₁ G₂ M D) (pks : Fin n → G₁) :
    OracleComp (MultiSpec n M G₁ D G₂) ((List (G₁ × D × G₂) × M × G₂) × G₂ × List G₂) := do
  let out ← adversary.main pks
  let hs ← out.1.mapM fun k =>
    query (spec := MultiSpec n M G₁ D G₂) (.inr (.inl (.inr (k.1, k.2.1))))
  let h ← query (spec := MultiSpec n M G₁ D G₂) (.inr (.inl (.inl out.2.1)))
  return (out, h, hs)

/-- Whether an output wins against `n` honest keys, given the verification hashes.

Some honest key appears among the keys and never signed the message.

Every deposit signature verifies on its pair's hash, and the aggregate verifies on the sum. -/
def multiWins (scheme : Scheme G₁ G₂) (pks : Fin n → G₁) (signed : List (Fin n × M))
    (z : (List (G₁ × D × G₂) × M × G₂) × G₂ × List G₂) : Bool :=
  let ((keys, m, σ), h, hs) := z
  (List.finRange n).any (fun j => decide (pks j ∈ keys.map (·.1)) && decide ((j, m) ∉ signed)) &&
    decide (hs.length = keys.length) &&
    (keys.zip hs).all (fun (k, h') => scheme.isDh k.1 h' k.2.2) &&
    scheme.isDh (keys.map (·.1)).sum h σ

/-- The deposit-signature game against `n` honest keys. -/
def multiExperiment (scheme : Scheme G₁ G₂) (adversary : MultiAdversary n G₁ G₂ M D) :
    ProbComp (Bool × MultiState n F G₁ D M) := do
  let a ← $ᵗ (Fin n → F)
  let pks := fun j => a j • scheme.g₁
  let (z, st) ← (simulateQ (multiImpl scheme.g₂ a pks) (multiRun adversary pks)).run
    MultiState.init
  return (multiWins scheme pks st.msg.signed z, st)

variable (F)

/-- The probability that the adversary forges an aggregate against `n` honest keys. -/
noncomputable def multiForgeAdvantage (scheme : Scheme G₁ G₂)
    (adversary : MultiAdversary n G₁ G₂ M D) : ℝ≥0∞ :=
  Pr{let z ← multiExperiment (F := F) scheme adversary}[z.1 = true]

/-- Every run makes at most `q` non-deposit hash calls and `qD` deposit hash calls. -/
def MultiHashCallBound (scheme : Scheme G₁ G₂) (adversary : MultiAdversary n G₁ G₂ M D)
    (q qD : ℕ) : Prop :=
  ∀ z ∈ support (multiExperiment (F := F) scheme adversary),
    z.2.msg.calls ≤ q ∧ z.2.depCalls ≤ qD

/-! ## The guess of the key -/

variable {F}

/-- Answer the `n`-key deposit oracles using the one-key oracles for key `i` and known keys `b`. -/
def guessImpl (g₁ : G₁) (i : Fin n) (b : Fin n → F) :
    QueryImpl (MultiSpec n M G₁ D G₂) (OracleComp (Spec M G₁ D G₂))
  | .inl k => query (spec := Spec M G₁ D G₂) (.inl k)
  | .inr (.inl p) => query (spec := Spec M G₁ D G₂) (.inr (.inl p))
  | .inr (.inr (j, .inl m)) =>
    if j = i then query (spec := Spec M G₁ D G₂) (.inr (.inr (.inl m)))
    else (b j • · : G₂ → G₂) <$> query (spec := Spec M G₁ D G₂) (.inr (.inl (.inl m)))
  | .inr (.inr (j, .inr d)) =>
    if j = i then query (spec := Spec M G₁ D G₂) (.inr (.inr (.inr d)))
    else (b j • · : G₂ → G₂) <$> query (spec := Spec M G₁ D G₂) (.inr (.inl (.inr (b j • g₁, d))))

variable (F) [NeZero n]

/-- The one-key forger built by guessing which honest key appears unsigned in the aggregate. -/
def MultiAdversary.guess (g₁ : G₁) (adversary : MultiAdversary n G₁ G₂ M D) :
    Adversary G₁ G₂ M D where
  main pk := do
    let i ← (liftM ($ᵗ (Fin n)) : OracleComp (Spec M G₁ D G₂) (Fin n))
    let b ← (liftM ($ᵗ (Fin n → F)) : OracleComp (Spec M G₁ D G₂) (Fin n → F))
    simulateQ (guessImpl g₁ i b)
      (adversary.main (Function.update (fun j => b j • g₁) i pk))

variable {F}

omit [DecidableEq M] [AddCommGroup G₁] [Module F G₁] [NeZero n] in
/-- A deposit hash reads and writes only the deposit table and count, leaving `msg` alone. -/
private theorem depHash_mk (g₂ : G₂) (p : G₁ × D) (msg : Security.State F M)
    (T : List ((G₁ × D) × F)) (c : ℕ) :
    depHash g₂ p (⟨msg, T, c⟩ : State F G₁ D M) =
      (fun z => (z.1, { z.2 with msg := msg })) <$>
        depHash (M := M) g₂ p ⟨Security.State.init, T, c⟩ := by
  cases h : lookup p T with
  | some x =>
    rw [depHash_of_lookup_some (st := ⟨msg, T, c⟩) h,
      depHash_of_lookup_some (st := ⟨Security.State.init, T, c⟩) h]
    rfl
  | none =>
    rw [depHash_of_lookup_none (st := ⟨msg, T, c⟩) h,
      depHash_of_lookup_none (st := ⟨Security.State.init, T, c⟩) h, Functor.map_map]

omit [NeZero n] in
/-- Each `n`-key oracle, projected to key `i`, matches the guess's oracle on key `i`. -/
private theorem map_toState_multiImpl (g₁ : G₁) (g₂ : G₂) (a : F) (i : Fin n) (b : Fin n → F)
    (q : (MultiSpec n M G₁ D G₂).Domain) (st : MultiState n F G₁ D M) :
    Prod.map id (MultiState.toState i) <$>
        (multiImpl g₂ (Function.update b i a) (fun j => Function.update b i a j • g₁) q).run st =
      (simulateQ (impl g₂ a (a • g₁)) (guessImpl g₁ i b q)).run (st.toState i) := by
  rcases q with k | (m | p) | ⟨j, m | d⟩
  · simp only [guessImpl, simulateQ_HasQuery_query]
    change Prod.map id (MultiState.toState i) <$>
        ((·, st) <$> (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))) =
      (·, st.toState i) <$> (query (spec := unifSpec) k : ProbComp (Fin (k + 1)))
    rw [Functor.map_map]
    rfl
  · simp only [guessImpl, simulateQ_HasQuery_query]
    change Prod.map id (MultiState.toState i) <$>
        ((fun z => (z.1, { st with msg := z.2 })) <$>
          ((fun z => (z.1, { st.msg with table := z.2.table, calls := z.2.calls })) <$>
            hash g₂ m (⟨st.msg.table, [], st.msg.calls⟩ : Security.State F M))) =
      (fun z => (z.1, { st.toState i with msg := z.2 })) <$>
        hash g₂ m ⟨st.msg.table, (st.msg.signed.filter (·.1 = i)).map Prod.snd, st.msg.calls⟩
    conv_rhs => rw [Security.hash_mk]
    simp only [Functor.map_map]
    rfl
  · simp only [guessImpl, simulateQ_HasQuery_query]
    change Prod.map id (MultiState.toState i) <$>
        ((fun z => (z.1, { st with depTable := z.2.depTable, depCalls := z.2.depCalls })) <$>
          depHash (M := M) g₂ p ⟨Security.State.init, st.depTable, st.depCalls⟩) =
      depHash g₂ p ⟨st.msg.toState i, st.depTable, st.depCalls⟩
    conv_rhs => rw [depHash_mk]
    rw [Functor.map_map]
    rfl
  · by_cases hj : j = i
    · subst hj
      simp only [guessImpl, ↓reduceIte, simulateQ_HasQuery_query]
      change Prod.map id (MultiState.toState j) <$>
          ((fun z => (z.1, { st with msg := z.2 })) <$>
            ((fun z => (Function.update b j a j • z.1,
                { z.2 with signed := z.2.signed ++ [(j, m)] })) <$>
              ((fun z => (z.1, { st.msg with table := z.2.table, calls := z.2.calls })) <$>
                hash g₂ m (⟨st.msg.table, [], st.msg.calls⟩ : Security.State F M)))) =
        (fun z => (z.1, { st.toState j with msg := z.2 })) <$>
          ((fun z => (a • z.1, { z.2 with signed := z.2.signed ++ [m] })) <$>
            hash g₂ m ⟨st.msg.table, (st.msg.signed.filter (·.1 = j)).map Prod.snd, st.msg.calls⟩)
      conv_rhs => rw [Security.hash_mk]
      simp only [Functor.map_map]
      refine congrArg (· <$> _) (funext fun z => ?_)
      simp [MultiState.toState, Security.MultiState.toState]
    · simp only [guessImpl, hj, ↓reduceIte, simulateQ_map, simulateQ_HasQuery_query, StateT.run_map]
      change Prod.map id (MultiState.toState i) <$>
          ((fun z => (z.1, { st with msg := z.2 })) <$>
            ((fun z => (Function.update b i a j • z.1,
                { z.2 with signed := z.2.signed ++ [(j, m)] })) <$>
              ((fun z => (z.1, { st.msg with table := z.2.table, calls := z.2.calls })) <$>
                hash g₂ m (⟨st.msg.table, [], st.msg.calls⟩ : Security.State F M)))) =
        (fun p => (b j • p.1, p.2)) <$>
          ((fun z => (z.1, { st.toState i with msg := z.2 })) <$>
            hash g₂ m ⟨st.msg.table, (st.msg.signed.filter (·.1 = i)).map Prod.snd, st.msg.calls⟩)
      conv_rhs => rw [Security.hash_mk]
      simp only [Functor.map_map]
      refine congrArg (· <$> _) (funext fun z => ?_)
      simp [MultiState.toState, Security.MultiState.toState, hj]
  · by_cases hj : j = i
    · subst hj
      simp only [guessImpl, ↓reduceIte, simulateQ_HasQuery_query]
      change Prod.map id (MultiState.toState j) <$>
          ((fun z => (Function.update b j a j • z.1, z.2)) <$>
            ((fun z => (z.1, { st with depTable := z.2.depTable, depCalls := z.2.depCalls })) <$>
              depHash (M := M) g₂ (Function.update b j a j • g₁, d)
                ⟨Security.State.init, st.depTable, st.depCalls⟩)) =
        (fun z => (a • z.1, z.2)) <$>
          depHash g₂ (a • g₁, d) ⟨st.msg.toState j, st.depTable, st.depCalls⟩
      simp only [Function.update_self]
      conv_rhs => rw [depHash_mk]
      simp only [Functor.map_map]
      rfl
    · simp only [guessImpl, hj, ↓reduceIte, simulateQ_map, simulateQ_HasQuery_query, StateT.run_map]
      change Prod.map id (MultiState.toState i) <$>
          ((fun z => (Function.update b i a j • z.1, z.2)) <$>
            ((fun z => (z.1, { st with depTable := z.2.depTable, depCalls := z.2.depCalls })) <$>
              depHash (M := M) g₂ (Function.update b i a j • g₁, d)
                ⟨Security.State.init, st.depTable, st.depCalls⟩)) =
        (fun z => (b j • z.1, z.2)) <$>
          depHash g₂ (b j • g₁, d) ⟨st.msg.toState i, st.depTable, st.depCalls⟩
      simp only [Function.update_of_ne hj]
      conv_rhs => rw [depHash_mk]
      simp only [Functor.map_map]
      rfl

omit [NeZero n] in
/-- The `n`-key game, projected to key `i`, is the guess's run against key `i`. -/
private theorem map_toState_run (g₁ : G₁) (g₂ : G₂) (a : F) (i : Fin n) (b : Fin n → F)
    {α : Type} (oa : OracleComp (MultiSpec n M G₁ D G₂) α) (st : MultiState n F G₁ D M) :
    Prod.map id (MultiState.toState i) <$>
        (simulateQ (multiImpl g₂ (Function.update b i a) (fun j => Function.update b i a j • g₁))
          oa).run st =
      (simulateQ (impl g₂ a (a • g₁)) (simulateQ (guessImpl g₁ i b) oa)).run (st.toState i) := by
  rw [← QueryImpl.simulateQ_compose]
  exact OracleComp.map_run_simulateQ_eq_of_query_map_eq _ _ _
    (map_toState_multiImpl g₁ g₂ a i b) oa st

omit [AddCommGroup G₁] [Module F G₁] [NeZero n] in
/-- Coins lifted into the one-key deposit game leave the state alone. -/
private theorem run_simulateQ_impl_liftM (g₂ : G₂) (a : F) (pk : G₁) {α : Type} (p : ProbComp α)
    (st : State F G₁ D M) :
    (simulateQ (impl g₂ a pk) (liftM p : OracleComp (Spec M G₁ D G₂) α)).run st =
      (·, st) <$> p := by
  rw [← OracleComp.liftComp_eq_liftM]
  induction p using OracleComp.inductionOn generalizing st with
  | pure x => simp
  | query_bind t k ih =>
    rw [liftComp_bind, liftComp_query, simulateQ_bind, StateT.run_bind]
    change (simulateQ (impl g₂ a pk) (liftM ((Spec M G₁ D G₂).query (.inl t)))).run st >>= _ = _
    rw [simulateQ_spec_query]
    change ((·, st) <$> (query (spec := unifSpec) t : ProbComp _)) >>= _ = _
    rw [bind_map_left, map_bind]
    exact bind_congr fun u => ih u st

omit [DecidableEq M] [DecidableEq G₁] [DecidableEq D] [SampleableType F] [NeZero n] in
/-- Pushing `guessImpl` through the verification deposit hashes keeps the same queries. -/
private theorem simulateQ_guessImpl_mapM_dep (g₁ : G₁) (i : Fin n) (b : Fin n → F)
    (l : List (G₁ × D × G₂)) :
    simulateQ (guessImpl (M := M) (D := D) (G₂ := G₂) g₁ i b)
        (l.mapM fun k =>
          query (spec := MultiSpec n M G₁ D G₂) (.inr (.inl (.inr (k.1, k.2.1))))) =
      l.mapM fun k => query (spec := Spec M G₁ D G₂) (.inr (.inl (.inr (k.1, k.2.1)))) := by
  induction l with
  | nil => simp [simulateQ_pure]
  | cons k rest ih =>
    simp [List.mapM_cons, simulateQ_bind, guessImpl]

omit [DecidableEq M] [DecidableEq G₁] [DecidableEq D] in
/-- The run of the guess draws `i` and `b`, then runs `multiRun` under `guessImpl`. -/
private theorem run_guess (g₁ : G₁) (adversary : MultiAdversary n G₁ G₂ M D) (pk : G₁) :
    run (adversary.guess F g₁) pk =
      (liftM ($ᵗ (Fin n)) : OracleComp (Spec M G₁ D G₂) (Fin n)) >>= fun i =>
        (liftM ($ᵗ (Fin n → F)) : OracleComp (Spec M G₁ D G₂) (Fin n → F)) >>= fun b =>
          simulateQ (guessImpl g₁ i b)
            (multiRun adversary (Function.update (fun j => b j • g₁) i pk)) := by
  simp only [run, MultiAdversary.guess, multiRun, bind_assoc, simulateQ_bind]
  refine bind_congr fun i => bind_congr fun b => bind_congr fun out => ?_
  rw [simulateQ_guessImpl_mapM_dep]
  simp [guessImpl, simulateQ_pure]

/-- Running the guess under secret `a` runs the `n`-key game and projects its state to `i`. -/
private theorem run_impl_guess (g₁ : G₁) (g₂ : G₂) (adversary : MultiAdversary n G₁ G₂ M D)
    (a : F) :
    (simulateQ (impl g₂ a (a • g₁)) (run (adversary.guess F g₁) (a • g₁))).run State.init =
      $ᵗ (Fin n) >>= fun i => $ᵗ (Fin n → F) >>= fun b =>
        Prod.map id (MultiState.toState i) <$>
          (simulateQ (multiImpl g₂ (Function.update b i a) (fun j => Function.update b i a j • g₁))
            (multiRun adversary fun j => Function.update b i a j • g₁)).run MultiState.init := by
  have hpk : ∀ i (b : Fin n → F), Function.update (fun j => b j • g₁) i (a • g₁) =
      fun j => Function.update b i a j • g₁ := by
    intro i b
    funext j
    by_cases h : j = i <;> simp [h]
  rw [run_guess, simulateQ_bind, StateT.run_bind, run_simulateQ_impl_liftM, bind_map_left]
  refine bind_congr fun i => ?_
  rw [simulateQ_bind, StateT.run_bind, run_simulateQ_impl_liftM, bind_map_left]
  refine bind_congr fun b => ?_
  rw [hpk, show (State.init : State F G₁ D M) = MultiState.toState i MultiState.init from rfl,
    ← map_toState_run]

omit [NeZero n] in
/-- Winning against `n` keys is at most the sum, over each key `i`, of winning with `i`. -/
private theorem multiForgeAdvantage_le_sum (scheme : Scheme G₁ G₂)
    (adversary : MultiAdversary n G₁ G₂ M D) :
    multiForgeAdvantage F scheme adversary ≤ ∑ i : Fin n, prEvent ($ᵗ (Fin n → F) >>= fun k =>
      (fun y => wins scheme (k i • scheme.g₁) (y.2.toState i).msg.signed y.1 = true) <$>
        (simulateQ (multiImpl scheme.g₂ k (fun j => k j • scheme.g₁))
          (multiRun adversary fun j => k j • scheme.g₁)).run MultiState.init) := by
  let : MeasurableSpace (Fin n → F) := ⊤
  unfold multiForgeAdvantage multiExperiment
  rw [prEvent_bind_eq_lintegral_of_discrete]
  simp only [prEvent_bind_of_discrete]
  rw [← MeasureTheory.lintegral_finsetSum _ fun _ _ => Measurable.of_discrete]
  refine MeasureTheory.lintegral_mono fun k => ?_
  rw [bind_pure_comp, prEvent_map]
  have h := prEvent_exists_finset_le (Finset.univ : Finset (Fin n))
    ((simulateQ (multiImpl scheme.g₂ k (fun j => k j • scheme.g₁))
      (multiRun adversary fun j => k j • scheme.g₁)).run MultiState.init)
    fun i y => wins scheme (k i • scheme.g₁) (y.2.toState i).msg.signed y.1 = true
  refine le_trans (prEvent_mono _ _ _ fun y hy => ?_) h
  rcases y with ⟨⟨⟨keys, m, σ⟩, h', hs⟩, st⟩
  simp only [multiWins, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq] at hy
  obtain ⟨⟨⟨⟨i, hmem, hfresh⟩, hlen⟩, hdeps⟩, hagg⟩ := hy
  refine ⟨i, Finset.mem_univ _, ?_⟩
  simp only [wins, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hmem, fun hm => hfresh ?_⟩, hlen⟩, hdeps⟩, hagg⟩
  simp only [MultiState.toState, Security.MultiState.toState, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hm
  obtain ⟨⟨j, m'⟩, ⟨hm', rfl⟩, rfl⟩ := hm
  exact hm'

/-- Summed over the keys, the wins against each key are at most `n` times the guess's advantage. -/
private theorem sum_le_forgeAdvantage_guess (scheme : Scheme G₁ G₂)
    (adversary : MultiAdversary n G₁ G₂ M D) :
    ∑ i : Fin n, prEvent ($ᵗ (Fin n → F) >>= fun k =>
      (fun y => wins scheme (k i • scheme.g₁) (y.2.toState i).msg.signed y.1 = true) <$>
        (simulateQ (multiImpl scheme.g₂ k (fun j => k j • scheme.g₁))
          (multiRun adversary fun j => k j • scheme.g₁)).run MultiState.init) ≤
      n * forgeAdvantage F scheme (adversary.guess F scheme.g₁) := by
  let : MeasurableSpace F := ⊤
  let : MeasurableSpace (Fin n) := ⊤
  let : MeasurableSpace (Fin n → F) := ⊤
  have hforge : forgeAdvantage F scheme (adversary.guess F scheme.g₁) =
      prEvent ($ᵗ F >>= fun a =>
        (fun y => wins scheme (a • scheme.g₁) y.2.msg.signed y.1 = true) <$>
          (simulateQ (impl scheme.g₂ a (a • scheme.g₁))
            (run (adversary.guess F scheme.g₁) (a • scheme.g₁))).run State.init) := by
    unfold forgeAdvantage experiment
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_of_discrete]
    refine MeasureTheory.lintegral_congr fun a => ?_
    change Pr{let z ← (((simulateQ (impl scheme.g₂ a (a • scheme.g₁))
        (run (adversary.guess F scheme.g₁) (a • scheme.g₁))).run State.init) >>=
        fun x => pure (wins scheme (a • scheme.g₁) x.2.msg.signed x.1, x.2))}[z.1 = true] = _
    rw [bind_pure_comp, prEvent_map]
  rw [hforge]
  simp only [run_impl_guess, map_bind, Functor.map_map]
  rw [prEvent_bind_bind_swap_of_uniform, prEvent_bind_of_discrete, MeasureTheory.lintegral_fintype,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_fin, mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel (NeZero.ne _) (by simp), mul_one, ← Security.prEvent_update_uniform i]
  simp only [prEvent_bind_of_discrete]
  refine MeasureTheory.lintegral_mono fun a => MeasureTheory.lintegral_mono fun b =>
    prEvent_mono _ _ _ fun y hy => ?_
  simpa only [Function.update_self, Prod.map, id] using hy

variable (F)

/-- The one-key guess makes the same hash calls as the `n`-key game. -/
theorem hashCallBound_guess (scheme : Scheme G₁ G₂) (adversary : MultiAdversary n G₁ G₂ M D)
    {q qD : ℕ} (hq : MultiHashCallBound F scheme adversary q qD) :
    HashCallBound F scheme (adversary.guess F scheme.g₁) q qD := by
  intro z hz
  unfold experiment at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨a, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  rw [run_impl_guess] at hw
  simp only [mem_support_bind_iff, support_map, Set.mem_image] at hw
  obtain ⟨i, -, b, -, y, hy, rfl⟩ := hw
  simp only [support_pure, Set.mem_singleton_iff] at hz
  subst hz
  refine hq (multiWins scheme (fun j => Function.update b i a j • scheme.g₁) y.2.msg.signed y.1,
    y.2) ?_
  unfold multiExperiment
  rw [mem_support_bind_iff]
  refine ⟨Function.update b i a, by simp, ?_⟩
  rw [mem_support_bind_iff]
  exact ⟨y, hy, by simp⟩

/-- A forger against `n` keys wins at most `n` times as often as its guess against one key. -/
theorem multiForgeAdvantage_le (scheme : Scheme G₁ G₂) (adversary : MultiAdversary n G₁ G₂ M D) :
    multiForgeAdvantage F scheme adversary ≤
      n * forgeAdvantage F scheme (adversary.guess F scheme.g₁) :=
  (multiForgeAdvantage_le_sum scheme adversary).trans (sum_le_forgeAdvantage_guess scheme adversary)

/-- **Unforgeability of BLS aggregates registered by deposits against `n` honest keys.**

Assume `q >= 1` non-deposit hashes, `qD` deposit hashes, and `2 * qD + 1 <= ringChar F`.

The advantage is at most `n` times the one-key co-CDH bound. -/
theorem multiForgeAdvantage_le_coCdhAdvantage {F : Type} [Field F] [SampleableType F]
    [Module F G₁] [Module F G₂] [DecidableEq G₂] (scheme : Scheme G₁ G₂) (hsound : scheme.Sound F)
    (hgen : ∀ x : G₁, ∃ sk : F, x = sk • scheme.g₁) (adversary : MultiAdversary n G₁ G₂ M D)
    {q qD : ℕ} (hq0 : 0 < q) (hchar : 2 * qD + 1 ≤ ringChar F)
    (hq : MultiHashCallBound F scheme adversary q qD) :
    multiForgeAdvantage F scheme adversary ≤
      n * (q * coCdhAdvantage F scheme.g₁ scheme.g₂
        (Pop.reduction (F := F) scheme.g₂ ((adversary.guess F scheme.g₁).toPop F) q) +
        ((q + 4 * qD + 1 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹) :=
  (multiForgeAdvantage_le F scheme adversary).trans
    (mul_le_mul_right
      (forgeAdvantage_le scheme hsound hgen _ hq0 hchar
        (hashCallBound_guess F scheme adversary hq)) _)

end EthLib.Cryptography.Bls.Security.Deposit
