module

public import EthLib.Cryptography.Proofs.Bls.Security.PopGame
public import EthLib.Cryptography.Proofs.Bls.Security.PopBound

/-!
# Proofs: the unforgeability game of BLS aggregates registered by deposits

Each key in a forged aggregate carries extra data and a deposit signature on the pair.

One random oracle hashes regular messages and deposit pairs `(key, extra)` as tagged inputs.

The tag stands for the deposit domain, and lets the reduction read the key, an idealisation.

The honest key signs regular messages and deposit pairs for its own key only.

Any number of distinct deposit pairs per key is allowed.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security.Deposit

open OracleComp OracleSpec ENNReal

variable {F G₁ G₂ M D : Type}

/-- The oracles: uniform coins, one random oracle on tagged messages and deposits, and signing.

The honest key signs any message, and any deposit for its own key. -/
abbrev Spec (M G₁ D G₂ : Type) :=
  unifSpec + (((Sum M (G₁ × D)) →ₒ G₂) + ((Sum M D) →ₒ G₂))

/-- An adversary against aggregates registered by deposit signatures.

It receives the honest key and asks the shared hash and signing oracles.

It returns deposit triples `(key, extra, sig)`, a message and an aggregate signature. -/
structure Adversary (G₁ G₂ M D : Type) where
  /-- The adversary's run, with access to the oracles. -/
  main : G₁ → OracleComp (Spec M G₁ D G₂) (List (G₁ × D × G₂) × M × G₂)

/-- The state of the deposit-signature game. -/
structure State (F G₁ D M : Type) where
  /-- The state of non-deposit message hashes and non-deposit signing requests. -/
  msg : Security.State F M
  /-- Each hashed deposit pair once, in order of its first hash call, with its scalar. -/
  depTable : List ((G₁ × D) × F)
  /-- The number of deposit hash calls so far, repeated pairs included.

  It counts the adversary's calls, deposit signing calls, and verification calls. -/
  depCalls : ℕ

/-- The empty state, at the start of the game. -/
def State.init : State F G₁ D M := ⟨Security.State.init, [], 0⟩

variable [DecidableEq M] [DecidableEq G₁] [DecidableEq D] [CommRing F] [SampleableType F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]

/-- The deposit half of the random oracle, on `(key, extra)` pairs.

A new pair gets `r • g2` for a fresh uniform scalar `r`, and a repeated pair its first answer. -/
def depHash (g₂ : G₂) (p : G₁ × D) : StateT (State F G₁ D M) ProbComp G₂ := fun st =>
  match lookup p st.depTable with
  | some (_, r) => pure (r • g₂, { st with depCalls := st.depCalls + 1 })
  | none =>
    (fun r => (r • g₂,
      { st with depTable := st.depTable ++ [(p, r)], depCalls := st.depCalls + 1 })) <$>
      ($ᵗ F)

omit [DecidableEq M] [AddCommGroup G₁] [Module F G₁] in
/-- A deposit pair already in the table hashes to its scalar times `g2`, and only counts the call.
-/
theorem depHash_of_lookup_some {g₂ : G₂} {p : G₁ × D} {st : State F G₁ D M} {k : ℕ} {r : F}
    (h : lookup p st.depTable = some (k, r)) :
    depHash g₂ p st = pure (r • g₂, { st with depCalls := st.depCalls + 1 }) := by
  unfold depHash
  rw [h]

omit [DecidableEq M] [AddCommGroup G₁] [Module F G₁] in
/-- A new deposit pair draws a fresh scalar, which the deposit table keeps with the pair. -/
theorem depHash_of_lookup_none {g₂ : G₂} {p : G₁ × D} {st : State F G₁ D M}
    (h : lookup p st.depTable = none) :
    depHash g₂ p st = (fun r => (r • g₂,
      { st with depTable := st.depTable ++ [(p, r)], depCalls := st.depCalls + 1 })) <$>
      ($ᵗ F) := by
  unfold depHash
  rw [h]

/-- Run one oracle of the one-key game on the non-deposit message part of the state. -/
def onMsg {α : Type} (step : StateT (Security.State F M) ProbComp α) :
    StateT (State F G₁ D M) ProbComp α := fun st =>
  (fun z => (z.1, { st with msg := z.2 })) <$> step st.msg

/-- The deposit signing oracle under secret `a` and public key `pk`: returns `a • H(pk, d)`.

It hashes only `(pk, d)` for the honest key itself and leaves non-deposit signing records alone. -/
def depSign (g₂ : G₂) (a : F) (pk : G₁) (d : D) : StateT (State F G₁ D M) ProbComp G₂ := fun st =>
  (fun z => (a • z.1, z.2)) <$> depHash g₂ (pk, d) st

/-- The oracles of the deposit-signature game under secret key `a` and public key `pk`. -/
def impl (g₂ : G₂) (a : F) (pk : G₁) :
    QueryImpl (Spec M G₁ D G₂) (StateT (State F G₁ D M) ProbComp)
  | .inl n => fun st => (·, st) <$> (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl m)) => (onMsg (hash g₂ m) : StateT (State F G₁ D M) ProbComp G₂)
  | .inr (.inl (.inr p)) => (depHash g₂ p : StateT (State F G₁ D M) ProbComp G₂)
  | .inr (.inr (.inl m)) => (onMsg (sign g₂ a m) : StateT (State F G₁ D M) ProbComp G₂)
  | .inr (.inr (.inr d)) => (depSign g₂ a pk d : StateT (State F G₁ D M) ProbComp G₂)

/-- The adversary's run, then the hash calls that verification makes.

It hashes each deposit pair in order, then the forged message. -/
def run (adversary : Adversary G₁ G₂ M D) (pk : G₁) :
    OracleComp (Spec M G₁ D G₂) ((List (G₁ × D × G₂) × M × G₂) × G₂ × List G₂) := do
  let out ← adversary.main pk
  let hs ← out.1.mapM fun k => query (spec := Spec M G₁ D G₂) (.inr (.inl (.inr (k.1, k.2.1))))
  let h ← query (spec := Spec M G₁ D G₂) (.inr (.inl (.inl out.2.1)))
  return (out, h, hs)

/-- Whether the output wins against key `pk`, given the verification hashes.

The honest key appears among the keys, and the message was never signed.

There is one verification hash per deposit.

Every deposit signature verifies on the hash of its `(key, extra)` pair.

The aggregate verifies on the message hash under the sum of the keys. -/
def wins (scheme : Scheme G₁ G₂) (pk : G₁) (signed : List M)
    (z : (List (G₁ × D × G₂) × M × G₂) × G₂ × List G₂) : Bool :=
  let ((keys, m, σ), h, hs) := z
  decide (pk ∈ keys.map (·.1)) && decide (m ∉ signed) && decide (hs.length = keys.length) &&
    (keys.zip hs).all (fun (k, h') => scheme.isDh k.1 h' k.2.2) &&
    scheme.isDh (keys.map (·.1)).sum h σ

/-- The deposit-signature game: sample the secret key, run the adversary, check the forgery.

It also returns the final state, whose call counts bound the adversary. -/
def experiment (scheme : Scheme G₁ G₂) (adversary : Adversary G₁ G₂ M D) :
    ProbComp (Bool × State F G₁ D M) := do
  let a ← $ᵗ F
  let pk := a • scheme.g₁
  let (z, st) ← (simulateQ (impl scheme.g₂ a pk) (run adversary pk)).run State.init
  return (wins scheme pk st.msg.signed z, st)

variable (F)

/-- The probability that the adversary forges an aggregate in the deposit-signature game. -/
noncomputable def forgeAdvantage (scheme : Scheme G₁ G₂) (adversary : Adversary G₁ G₂ M D) :
    ℝ≥0∞ :=
  Pr{let z ← experiment (F := F) scheme adversary}[z.1 = true]

/-- Every run makes at most `q` non-deposit hash calls and `qD` deposit hash calls.

The counts include signing calls and verification calls. -/
def HashCallBound (scheme : Scheme G₁ G₂) (adversary : Adversary G₁ G₂ M D) (q qD : ℕ) : Prop :=
  ∀ z ∈ support (experiment (F := F) scheme adversary), z.2.msg.calls ≤ q ∧ z.2.depCalls ≤ qD

/-! ## Self-randomization reduction to proofs of possession -/

section ToPop

variable {F}

/-- Simulate one deposit hash `(x, d)` by scaling the key hash of `x` with a fresh scalar `u`.

Each pair is cached with its scalar and the key hash of its key. -/
def simDepHash (p : G₁ × D) :
    StateT (List ((G₁ × D) × F × G₂)) (OracleComp (Pop.Spec M G₁ G₂)) (F × G₂) := fun cache =>
  match lookup p cache with
  | some (_, u, hx) => pure ((u, hx), cache)
  | none => do
    let hx : G₂ ← (query (spec := Pop.Spec M G₁ G₂) (.inr (.inr p.1)) :
      OracleComp (Pop.Spec M G₁ G₂) G₂)
    let u : F ← (liftM ($ᵗ F : ProbComp F) : OracleComp (Pop.Spec M G₁ G₂) F)
    return ((u, hx), cache ++ [(p, (u, hx))])

/-- Answer deposit-game oracles using proof-of-possession oracles and the honest proof.

A deposit hash `(x, d)` returns `u • H'(x)`, and a deposit signature on `d` returns `u • proof`. -/
def simImpl (pk : G₁) (proof : G₂) :
    QueryImpl (Spec M G₁ D G₂)
      (StateT (List ((G₁ × D) × F × G₂)) (OracleComp (Pop.Spec M G₁ G₂)))
  | .inl n => liftM (query (spec := Pop.Spec M G₁ G₂) (.inl n) :
      OracleComp (Pop.Spec M G₁ G₂) (Fin (n + 1)))
  | .inr (.inl (.inl m)) => liftM (query (spec := Pop.Spec M G₁ G₂) (.inr (.inl (.inl m))) :
      OracleComp (Pop.Spec M G₁ G₂) G₂)
  | .inr (.inl (.inr p)) => fun cache =>
      (fun (z : (F × G₂) × List ((G₁ × D) × F × G₂)) => (z.1.1 • z.1.2, z.2)) <$>
        simDepHash p cache
  | .inr (.inr (.inl m)) => liftM (query (spec := Pop.Spec M G₁ G₂) (.inr (.inl (.inr m))) :
      OracleComp (Pop.Spec M G₁ G₂) G₂)
  | .inr (.inr (.inr d)) => fun cache =>
      (fun (z : (F × G₂) × List ((G₁ × D) × F × G₂)) => (z.1.1 • proof, z.2)) <$>
        simDepHash (pk, d) cache

/-- Scale each deposit signature `π` by `u⁻¹` to obtain a proof of possession under `H'(x)`. -/
def scaleProofs {F : Type} [Field F] [Module F G₂] (cache : List ((G₁ × D) × F × G₂))
    (keys : List (G₁ × D × G₂)) : List (G₁ × G₂) :=
  keys.map fun k =>
    match lookup (k.1, k.2.1) cache with
    | some (_, u, _) => (k.1, u⁻¹ • k.2.2)
    | none => (k.1, 0)

/-- View a deposit-signature forger as a proof-of-possession forger.

It scales each key hash by a fresh scalar per deposit pair and signs honest deposits by the proof.

It then divides each output deposit signature by its pair's scalar. -/
def Adversary.toPop (F : Type) [Field F] [SampleableType F] [Module F G₂]
    (adversary : Adversary G₁ G₂ M D) : Pop.Adversary G₁ G₂ M where
  main pk proof := do
    let (out, cache) ← (simulateQ (simImpl (F := F) pk proof) (adversary.main pk)).run []
    let (_, cache') ← (out.1.mapM fun k => simDepHash (F := F) (k.1, k.2.1)).run cache
    return (scaleProofs cache' out.1, out.2.1, out.2.2)

end ToPop

/-! ## The winning condition has content -/

omit [DecidableEq D] [SampleableType F] in
/-- Keys with known secrets carry valid deposit signatures, and their signatures aggregate.

Whoever knows every secret, the honest one included, meets the winning condition. -/
theorem wins_of_secrets {scheme : Scheme G₁ G₂} (hsound : scheme.Sound F) {a : F}
    {entries : List (F × D)} (ha : ∃ d, (a, d) ∈ entries) (hd : G₁ × D → G₂)
    {signed : List M} {m : M} (hm : m ∉ signed) (h : G₂) :
    wins scheme (a • scheme.g₁) signed
      ((entries.map fun e => (e.1 • scheme.g₁, e.2, e.1 • hd (e.1 • scheme.g₁, e.2)), m,
          (entries.map fun e => e.1 • h).sum),
        h, entries.map fun e => hd (e.1 • scheme.g₁, e.2)) = true := by
  have hsum : (entries.map fun e => e.1 • h).sum = (entries.map Prod.fst).sum • h := by
    rw [List.sum_smul, List.map_map]; rfl
  have hkeys : (entries.map fun e => e.1 • scheme.g₁).sum =
      (entries.map Prod.fst).sum • scheme.g₁ := by
    rw [List.sum_smul, List.map_map]; rfl
  obtain ⟨d, hmem⟩ := ha
  simp only [wins, List.map_map, Function.comp_def, List.length_map, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨List.mem_map.mpr ⟨(a, d), hmem, rfl⟩, hm⟩, trivial⟩, ?_⟩, ?_⟩
  · intro x hx
    rw [List.zip_map', List.mem_map] at hx
    obtain ⟨e, -, rfl⟩ := hx
    exact (hsound e.1 _ _).mpr rfl
  · rw [hkeys, hsum]
    exact (hsound _ h _).mpr rfl

end EthLib.Cryptography.Bls.Security.Deposit
