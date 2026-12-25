module

public import EthLib.Cryptography.Proofs.Bls.Security.DepositGame
public import EthLib.Cryptography.Proofs.Bls.Security.PopWins

/-!
# Proofs: self-randomization reduction from deposit signatures to proofs of possession

A deposit-signature forger reduces to a proof-of-possession forger by scaling each key hash.

The reduction draws a fresh scalar for each deposit pair, so one honest proof signs every deposit.

This module defines the transformed forger, equates its simulated run, and bounds its hash calls.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security.Deposit

open OracleComp OracleSpec ENNReal MeasureTheory

variable {G₁ G₂ M D : Type} [DecidableEq M] [DecidableEq G₁] [DecidableEq D]
  [AddCommGroup G₁] [AddCommGroup G₂]

/-! ## The deposit hash -/

section DepHash

variable {F : Type} [CommRing F] [SampleableType F] [Module F G₂]

omit [DecidableEq M] [AddCommGroup G₁] in
/-- A deposit pair already in the table hashes to its scalar times `g2`, and only counts the call.
-/
theorem depHash_of_lookup_some {g₂ : G₂} {p : G₁ × D} {st : State F G₁ D M} {k : ℕ} {r : F}
    (h : lookup p st.dep.table = some (k, r)) :
    depHash g₂ p st =
      pure (r • g₂, { st with dep := { st.dep with calls := st.dep.calls + 1 } }) := by
  unfold depHash
  rw [hash_of_lookup_some h, map_pure]

omit [DecidableEq M] [AddCommGroup G₁] in
/-- A new deposit pair draws a fresh scalar, which the deposit table keeps with the pair. -/
theorem depHash_of_lookup_none {g₂ : G₂} {p : G₁ × D} {st : State F G₁ D M}
    (h : lookup p st.dep.table = none) :
    depHash g₂ p st = (fun r => (r • g₂, { st with dep :=
      { st.dep with table := st.dep.table ++ [(p, r)], calls := st.dep.calls + 1 } })) <$>
      ($ᵗ F) := by
  unfold depHash
  rw [hash_of_lookup_none h, Functor.map_map]

omit [DecidableEq M] [AddCommGroup G₁] in
/-- One deposit hash call answers the scalar of its pair times `g2`, and only appends to the table.

It keeps the message part of the state, and adds one deposit hash call. -/
theorem mem_support_depHash {g₂ : G₂} {p : G₁ × D} {st : State F G₁ D M}
    {w : G₂ × State F G₁ D M} (hw : w ∈ support (depHash g₂ p st)) :
    (∃ i s, lookup p w.2.dep.table = some (i, s) ∧ w.1 = s • g₂) ∧
      (∃ r, w.2.dep.table = st.dep.table ++ r) ∧ w.2.msg = st.msg ∧
        w.2.dep.calls = st.dep.calls + 1 :=
  mem_support_hash_on State.dep (fun s h => { s with dep := h }) State.msg
    (fun _ _ => rfl) (fun _ _ => rfl) hw

end DepHash

/-! ## Self-randomization reduction to proofs of possession -/

section ToPop

variable {F : Type} [CommRing F] [SampleableType F] [Module F G₁] [Module F G₂]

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
      (StateT (List ((G₁ × D) × F × G₂)) (OracleComp (Pop.Spec M G₁ G₂))) where
  toFun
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

section FieldReduction

variable {F : Type} [Field F] [SampleableType F] [Module F G₁] [Module F G₂]

/-! ## Basic properties of the deposit-signature game -/

omit [AddCommGroup G₁] [Module F G₁] in
/-- A step of the deposit oracles never lowers the deposit call count. -/
theorem impl_preservesInv_depCalls (g₂ : G₂) (a : F) (pk : G₁) (c : ℕ) :
    QueryImpl.PreservesInv (impl (M := M) (D := D) g₂ a pk) fun st => c ≤ st.dep.calls := by
  intro q st hst x hx
  rcases q with n | (m | p) | (m | d)
  · change x ∈ support ((·, st) <$> _) at hx
    simp only [support_map, Set.mem_image] at hx
    obtain ⟨_, -, rfl⟩ := hx
    exact hst
  · change x ∈ support ((fun w => _) <$> hash g₂ m st.msg) at hx
    simp only [support_map, Set.mem_image] at hx
    obtain ⟨_, -, rfl⟩ := hx
    exact hst
  · change x ∈ support (depHash g₂ p st) at hx
    rw [(mem_support_depHash hx).2.2.2]
    omega
  · change x ∈ support ((fun w => _) <$> sign g₂ a m st.msg) at hx
    simp only [support_map, Set.mem_image] at hx
    obtain ⟨_, -, rfl⟩ := hx
    exact hst
  · change x ∈ support ((fun w => _) <$> depHash g₂ (pk, d) st) at hx
    simp only [support_map, Set.mem_image] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    rw [(mem_support_depHash hw).2.2.2]
    omega

omit [AddCommGroup G₁] [Module F G₁] in
/-- After a deposit-game run, verification hashes match the deposit table and count calls. -/
theorem mem_support_run_impl {g₂ : G₂} {a : F} {pk : G₁} {adversary : Adversary G₁ G₂ M D}
    {st₀ : State F G₁ D M}
    {w : ((List (G₁ × D × G₂) × M × G₂) × G₂ × List G₂) × State F G₁ D M}
    (hw : w ∈ support ((simulateQ (impl g₂ a pk) (run adversary pk)).run st₀)) :
    w.1.2.2 = w.1.1.1.map (fun k => scalarLookup (k.1, k.2.1) w.2.dep.table • g₂) ∧
      (∀ k ∈ w.1.1.1, ∃ i r, lookup (k.1, k.2.1) w.2.dep.table = some (i, r)) ∧
      st₀.dep.calls + w.1.1.1.length ≤ w.2.dep.calls := by
  simp only [run, simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hw
  obtain ⟨o, ho, v, hv, u, hu, hw⟩ := hw
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
  subst hw
  rw [simulateQ_HasQuery_query] at hu
  change u ∈ support ((fun x => (x.1, { v.2 with msg := x.2 })) <$> hash g₂ o.1.2.1 v.2.msg) at hu
  simp only [support_map, Set.mem_image] at hu
  obtain ⟨u', -, rfl⟩ := hu
  have h0 : st₀.dep.calls ≤ o.2.dep.calls :=
    simulateQ_run_preservesInv _ _ (impl_preservesInv_depCalls g₂ a pk st₀.dep.calls)
      _ _ le_rfl o ho
  obtain ⟨hv1, hvl, -, -, hvcalls⟩ := mem_support_mapM_hash (impl g₂ a pk)
    (fun k => query (spec := Spec M G₁ D G₂) (.inr (.inl (.inr (k.1, k.2.1)))))
    (fun k => (k.1, k.2.1)) g₂ State.dep State.msg (fun k st x hx => by
      rw [simulateQ_HasQuery_query] at hx
      exact mem_support_depHash hx) o.1.1 o.2 v hv
  refine ⟨hv1, hvl, ?_⟩
  dsimp only
  omega

/-! ## Composing the proof-of-possession oracles with the deposit simulator -/

/-- The combined state of the deposit cache and the proof-of-possession game. -/
abbrev SimState (F G₁ G₂ D M : Type) := List ((G₁ × D) × F × G₂) × Pop.State F G₁ M

/-- Simulate one deposit oracle query directly in the proof-of-possession state. -/
def popSimImpl (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) :
    QueryImpl (Spec M G₁ D G₂) (StateT (SimState F G₁ G₂ D M) ProbComp) where
  toFun q st :=
    (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (Pop.impl g₂ a) ((simImpl (F := F) pk proof q).run st.1)).run st.2

omit [AddCommGroup G₁] [Module F G₁] in
/-- Lifted coins pass through the proof-of-possession oracles without changing state. -/
theorem pop_simulateQ_liftM (g₂ : G₂) (a : F) {α : Type} (p : ProbComp α)
    (ps : Pop.State F G₁ M) :
    (simulateQ (Pop.impl g₂ a) (liftM p : OracleComp (Pop.Spec M G₁ G₂) α)).run ps =
      (·, ps) <$> p :=
  run_simulateQ_liftM_of_coins _ (fun _ _ => rfl) p ps

omit [AddCommGroup G₁] [Module F G₁] in
/-- Coin queries pass through the combined deposit simulator without changing state. -/
theorem popSimImpl_unif (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) (n : ℕ)
    (st : SimState F G₁ G₂ D M) :
    (popSimImpl g₂ a pk proof (.inl n)).run st =
      (·, st) <$> (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) := by
  change (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (Pop.impl g₂ a)
        ((query (spec := Pop.Spec M G₁ G₂) (.inl n) : OracleComp _ (Fin (n + 1))) >>=
          fun r => pure (r, st.1))).run st.2 = _
  rw [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind]
  change (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (((·, st.2) <$> (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))) >>=
        fun z => pure ((z.1, st.1), z.2)) = _
  rw [bind_map_left, bind_pure_comp, Functor.map_map]

omit [AddCommGroup G₁] [Module F G₁] in
/-- Message hash queries forward to the message hash oracle and keep the cache unchanged. -/
theorem popSimImpl_msgHash (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) (m : M)
    (st : SimState F G₁ G₂ D M) :
    (popSimImpl g₂ a pk proof (.inr (.inl (.inl m)))).run st =
      (fun z => (z.1, (st.1, { st.2 with msg := z.2 }))) <$> hash g₂ m st.2.msg := by
  change (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (Pop.impl g₂ a)
        ((query (spec := Pop.Spec M G₁ G₂) (.inr (.inl (.inl m))) : OracleComp _ G₂) >>=
          fun r => pure (r, st.1))).run st.2 = _
  rw [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind]
  change (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (((fun w => (w.1, { st.2 with msg := w.2 })) <$> hash g₂ m st.2.msg) >>=
        fun z => pure ((z.1, st.1), z.2)) = _
  rw [bind_map_left, bind_pure_comp, Functor.map_map]

omit [AddCommGroup G₁] [Module F G₁] in
/-- Message signing queries forward to the signing oracle and keep the cache unchanged. -/
theorem popSimImpl_msgSign (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) (m : M)
    (st : SimState F G₁ G₂ D M) :
    (popSimImpl g₂ a pk proof (.inr (.inr (.inl m)))).run st =
      (fun z => (z.1, (st.1, { st.2 with msg := z.2 }))) <$> sign g₂ a m st.2.msg := by
  change (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (Pop.impl g₂ a)
        ((query (spec := Pop.Spec M G₁ G₂) (.inr (.inl (.inr m))) : OracleComp _ G₂) >>=
          fun r => pure (r, st.1))).run st.2 = _
  rw [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind]
  change (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (((fun w => (w.1, { st.2 with msg := w.2 })) <$> sign g₂ a m st.2.msg) >>=
        fun z => pure ((z.1, st.1), z.2)) = _
  rw [bind_map_left, bind_pure_comp, Functor.map_map]

omit [AddCommGroup G₁] [Module F G₁] in
/-- Deposit hash queries scale the cached or fresh key hash by the pair's scalar. -/
theorem popSimImpl_depHash (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) (p : G₁ × D)
    (st : SimState F G₁ G₂ D M) :
    (popSimImpl g₂ a pk proof (.inr (.inl (.inr p)))).run st =
      (fun z => (z.1.1.1 • z.1.1.2, (z.1.2, z.2))) <$>
        (simulateQ (Pop.impl g₂ a) (simDepHash (F := F) p st.1)).run st.2 := by
  change (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (Pop.impl g₂ a)
        ((fun w => (w.1.1 • w.1.2, w.2)) <$> simDepHash (F := F) p st.1)).run st.2 = _
  rw [simulateQ_map, StateT.run_map, Functor.map_map]

omit [AddCommGroup G₁] [Module F G₁] in
/-- Deposit signing queries scale the honest proof by the pair's scalar. -/
theorem popSimImpl_depSign (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) (d : D)
    (st : SimState F G₁ G₂ D M) :
    (popSimImpl g₂ a pk proof (.inr (.inr (.inr d)))).run st =
      (fun z => (z.1.1.1 • proof, (z.1.2, z.2))) <$>
        (simulateQ (Pop.impl g₂ a) (simDepHash (F := F) (pk, d) st.1)).run st.2 := by
  change (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (Pop.impl g₂ a)
        ((fun w => (w.1.1 • proof, w.2)) <$> simDepHash (F := F) (pk, d) st.1)).run st.2 = _
  rw [simulateQ_map, StateT.run_map, Functor.map_map]

omit [AddCommGroup G₁] [Module F G₁] in
/-- The deposit simulator inside the proof-of-possession oracles is the combined oracles. -/
theorem simulateQ_pop_simImpl {α : Type} (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂)
    (oa : OracleComp (Spec M G₁ D G₂) α) (cache : List ((G₁ × D) × F × G₂))
    (ps : Pop.State F G₁ M) :
    (simulateQ (Pop.impl g₂ a) ((simulateQ (simImpl (F := F) pk proof) oa).run cache)).run ps =
      (fun z => ((z.1, z.2.1), z.2.2)) <$>
        (simulateQ (popSimImpl g₂ a pk proof) oa).run (cache, ps) := by
  induction oa using OracleComp.inductionOn generalizing cache ps with
  | pure x =>
    simp [simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [map_bind]
    change ((simulateQ (Pop.impl g₂ a) ((simImpl (F := F) pk proof q).run cache)).run ps) >>=
        (fun z => (simulateQ (Pop.impl g₂ a)
          ((simulateQ (simImpl (F := F) pk proof) (k z.1.1)).run z.1.2)).run z.2) =
      ((fun z => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ (Pop.impl g₂ a) ((simImpl (F := F) pk proof q).run cache)).run ps) >>=
        (fun z => (fun w => ((w.1, w.2.1), w.2.2)) <$>
          (simulateQ (popSimImpl g₂ a pk proof) (k z.1)).run z.2)
    rw [bind_map_left]
    congr 1
    funext z
    exact ih z.1.1 z.1.2 z.2

omit [AddCommGroup G₁] [Module F G₁] in
/-- Hashing a list of deposit pairs through the simulator gives the state of the combined oracles.
-/
private theorem mapM_simDepHash_run_pop_eq
    -- The base point `g₂`, the signing scalar `a`, the honest key `pk` and its proof.
    (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) :
    -- For every list `l` of output keys, deposit cache and proof-of-possession state, it holds.
    ∀ (l : List (G₁ × D × G₂)) (cache : List ((G₁ × D) × F × G₂)) (ps : Pop.State F G₁ M),
      -- The simulator hashes the pairs of `l` through the game's oracles, to a cache and a state.
      (fun z => (z.1.2, z.2)) <$>
          (simulateQ (Pop.impl g₂ a)
            ((l.mapM fun k => simDepHash (F := F) (k.1, k.2.1)).run cache)).run ps =
        -- They are those of the combined oracles after one deposit hash query per pair.
        Prod.snd <$> (simulateQ (popSimImpl g₂ a pk proof)
          (l.mapM fun k => query (spec := Spec M G₁ D G₂) (.inr (.inl (.inr (k.1, k.2.1)))))).run
            (cache, ps)
  | [], cache, ps => by
    simp [simulateQ_pure, StateT.run_pure]
  | k :: rest, cache, ps => by
    rw [List.mapM_cons, List.mapM_cons]
    simp only [StateT.run_bind, simulateQ_bind, simulateQ_HasQuery_query, map_bind]
    have h1 : (fun z => (z.1.2, z.2)) <$>
          (simulateQ (Pop.impl g₂ a) (simDepHash (F := F) (k.1, k.2.1) cache)).run ps =
        Prod.snd <$>
          (popSimImpl g₂ a pk proof (.inr (.inl (.inr (k.1, k.2.1))))).run (cache, ps) := by
      rw [popSimImpl_depHash, Functor.map_map]
    conv_lhs =>
      arg 2; ext z
      simp only [StateT.run_pure, simulateQ_pure, map_pure, bind_pure_comp]
      rw [show (fun x : (List (F × G₂) × List ((G₁ × D) × F × G₂)) × Pop.State F G₁ M =>
            (z.1.1 :: x.1.1, x.1.2) |> fun y => (y.2, x.2)) = (fun x => (x.1.2, x.2)) from rfl]
      rw [mapM_simDepHash_run_pop_eq g₂ a pk proof rest z.1.2 z.2]
    conv_rhs =>
      arg 2; ext z
      simp only [simulateQ_pure, StateT.run_pure, map_pure, bind_pure_comp]
      change Prod.snd <$> (simulateQ (popSimImpl g₂ a pk proof)
        (rest.mapM fun k => query (spec := Spec M G₁ D G₂) (.inr (.inl (.inr (k.1, k.2.1)))))).run
          z.2
    have h2 := congrArg (· >>= fun cp => Prod.snd <$> (simulateQ (popSimImpl g₂ a pk proof)
      (rest.mapM fun k => query (spec := Spec M G₁ D G₂) (.inr (.inl (.inr (k.1, k.2.1)))))).run cp)
      h1
    rw [bind_map_left, bind_map_left] at h2
    exact h2

omit [AddCommGroup G₁] [Module F G₁] in
/-- When every key of the list is in the key table, the verification key hashes are deterministic.
-/
private theorem simulateQ_mapM_keyHash_of_cached {g₂ : G₂} {a : F} :
    -- Take a list of keys and a state of the oracles.
    ∀ (l : List (G₁ × G₂)) (ps : Pop.State F G₁ M),
      -- The key table holds every key of the list.
      (∀ k ∈ l, ∃ i s, lookup k.1 ps.key.table = some (i, s)) →
      -- The hash queries of the keys, run on that state,
      (simulateQ (Pop.impl g₂ a)
        (l.mapM fun k => query (spec := Pop.Spec M G₁ G₂) (.inr (.inr k.1)))).run ps =
        -- return the hash of each key that the table gives,
        pure (l.map (fun k => scalarLookup k.1 ps.key.table • g₂),
          -- and only add the length of the list to the count of hash calls.
          { ps with key :=
            { table := ps.key.table, signed := ps.key.signed, calls := ps.key.calls + l.length } })
  | [], ps, _ => by
    simp [simulateQ_pure, StateT.run_pure]
  | k :: rest, ps, hl => by
    obtain ⟨i, s, hk⟩ := hl k (List.mem_cons_self ..)
    rw [List.mapM_cons]
    simp only [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind]
    change Pop.keyHash g₂ k.1 ps >>= _ = _
    rw [Pop.keyHash_of_lookup_some hk, pure_bind]
    have hrest := simulateQ_mapM_keyHash_of_cached (g₂ := g₂) (a := a) rest
      { ps with key := ⟨ps.key.table, ps.key.signed, ps.key.calls + 1⟩ }
      (fun k' hk' => hl k' (List.mem_cons_of_mem _ hk'))
    simp only [simulateQ_pure, StateT.run_pure, hrest, pure_bind]
    simp only [scalarLookup, hk, List.map_cons, List.length_cons]
    refine congrArg pure (Prod.ext rfl ?_)
    have hkc : ps.key.calls + 1 + rest.length = ps.key.calls + (rest.length + 1) := by omega
    rw [hkc]

omit [AddCommGroup G₁] [Module F G₁] in
/-- Every entry placed in the deposit cache has its key in the proof-of-possession key table. -/
private theorem simDepHash_preserves_cached
    -- The base point, the signing scalar, a deposit pair `p`, a cache, a state `ps` and `z`.
    {g₂ : G₂} {a : F} {p : G₁ × D}
    {cache : List ((G₁ × D) × F × G₂)} {ps : Pop.State F G₁ M}
    {z : ((F × G₂) × List ((G₁ × D) × F × G₂)) × Pop.State F G₁ M}
    -- The key of every cached pair is in the key table of `ps`.
    (hinv : ∀ e ∈ cache, ∃ i s, lookup e.1.1 ps.key.table = some (i, s))
    -- `z` is a possible outcome of one simulated deposit hash of `p`, through the game's oracles.
    (hz : z ∈ support ((simulateQ (Pop.impl g₂ a) (simDepHash (F := F) p cache)).run ps)) :
    -- The key of `p` is in the new key table.
    (∃ i s, lookup p.1 z.2.key.table = some (i, s)) ∧
      -- The key of every pair of the new cache is in the new key table.
      (∀ e ∈ z.1.2, ∃ i s, lookup e.1.1 z.2.key.table = some (i, s)) ∧
      -- The new key table extends the old one.
      (∃ tail, z.2.key.table = ps.key.table ++ tail) := by
  unfold simDepHash at hz
  cases hl : lookup p cache with
  | some q =>
    obtain ⟨j, u, hx⟩ := q
    rw [hl] at hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    have hmem : (p, (u, hx)) ∈ cache := List.mem_of_getElem? (getElem?_of_lookup hl)
    exact ⟨hinv _ hmem, hinv, [], by simp⟩
  | none =>
    rw [hl] at hz
    simp only [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind,
      support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, hw, u, hu, hz⟩ := hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    change w ∈ support (Pop.keyHash g₂ p.1 ps) at hw
    obtain ⟨⟨i, s, hlk, -⟩, ⟨tail, htail⟩, -, -⟩ :=
      Pop.mem_support_keyHash hw
    rw [pop_simulateQ_liftM, support_map] at hu
    obtain ⟨_, -, rfl⟩ := hu
    refine ⟨⟨i, s, hlk⟩, fun e he => ?_, ⟨tail, htail⟩⟩
    rcases List.mem_append.1 he with he | he
    · obtain ⟨i', s', h'⟩ := hinv e he
      exact ⟨i', s', by rw [htail]; exact lookup_append_of_some tail h'⟩
    · rw [List.mem_singleton.1 he]
      exact ⟨i, s, hlk⟩

omit [AddCommGroup G₁] [Module F G₁] in
/-- After a run of the combined oracles, every cached deposit pair has its key in the key table.
-/
private theorem popSimImpl_preservesInv_cached (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) :
    QueryImpl.PreservesInv (popSimImpl (F := F) (M := M) (D := D) g₂ a pk proof)
      fun st => ∀ e ∈ st.1, ∃ i s, lookup e.1.1 st.2.key.table = some (i, s) := by
  intro q st hinv z hz
  rcases q with n | (m | p) | (m | d)
  · rw [popSimImpl_unif, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hinv
  · rw [popSimImpl_msgHash, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hinv
  · rw [popSimImpl_depHash, support_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact (simDepHash_preserves_cached hinv hu).2.1
  · rw [popSimImpl_msgSign, support_map] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hinv
  · rw [popSimImpl_depSign, support_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact (simDepHash_preserves_cached hinv hu).2.1

omit [AddCommGroup G₁] [Module F G₁] in
/-- Hashing each pair of the list puts its key into the proof-of-possession key table. -/
private theorem mapM_simDepHash_keys_cached
    -- The base point and the signing scalar.
    {g₂ : G₂} {a : F} :
    -- For every list `l` of output keys, cache, state `ps` and outcome `z`, it holds.
    ∀ (l : List (G₁ × D × G₂)) (cache : List ((G₁ × D) × F × G₂)) (ps : Pop.State F G₁ M)
      (z : (List (F × G₂) × List ((G₁ × D) × F × G₂)) × Pop.State F G₁ M),
      -- The key of every cached pair is in the key table of `ps`.
      (∀ e ∈ cache, ∃ i s, lookup e.1.1 ps.key.table = some (i, s)) →
      -- `z` is a possible outcome of hashing the pairs of `l` with the simulator.
      z ∈ support ((simulateQ (Pop.impl g₂ a)
        ((l.mapM fun k => simDepHash (F := F) (k.1, k.2.1)).run cache)).run ps) →
      -- The key of every entry of `l` is in the new key table.
      (∀ k ∈ l, ∃ i s, lookup k.1 z.2.key.table = some (i, s)) ∧
        -- The new key table extends the old one.
        (∃ tail, z.2.key.table = ps.key.table ++ tail)
  | [], cache, ps, z, _, hz => by
    simp only [List.mapM_nil, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨(fun _ h => nomatch h), ⟨[], by simp⟩⟩
  | k :: rest, cache, ps, z, hinv, hz => by
    rw [List.mapM_cons] at hz
    simp only [StateT.run_bind, simulateQ_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨u, hu, v, hv, hz⟩ := hz
    simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    obtain ⟨⟨i, s, hk⟩, hinv', ⟨tail, htail⟩⟩ := simDepHash_preserves_cached hinv hu
    obtain ⟨hrest, ⟨tail', htail'⟩⟩ := mapM_simDepHash_keys_cached rest u.1.2 u.2 v hinv' hv
    refine ⟨fun k' hk' => ?_, ⟨tail ++ tail', by rw [htail', htail, List.append_assoc]⟩⟩
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact ⟨i, s, by rw [htail']; exact lookup_append_of_some tail' hk⟩
    · exact hrest k' hk'

/-- The proof-of-possession output and state that a run of the combined oracles determines. -/
def toPopOutcome (g₂ : G₂)
    (w : ((List (G₁ × D × G₂) × M × G₂) × G₂ × List G₂) × SimState F G₁ G₂ D M) :
    Pop.Output G₁ G₂ M × Pop.State F G₁ M :=
  let ((keys, m, σ), h, _) := w.1
  let (cache, ps) := w.2
  (((scaleProofs cache keys, m, σ), h, keys.map fun k => scalarLookup k.1 ps.key.table • g₂),
    { ps with key :=
      { table := ps.key.table, signed := ps.key.signed, calls := ps.key.calls + keys.length } })

omit [AddCommGroup G₁] [Module F G₁] in
/-- The transformed forger's run is that output, mapped over a run of the combined oracles. -/
theorem pop_run_toPop_eq (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂)
    (adversary : Adversary G₁ G₂ M D) (st₀ : Pop.State F G₁ M) :
    (simulateQ (Pop.impl g₂ a) (Pop.run (adversary.toPop F) pk proof)).run st₀ =
      toPopOutcome g₂ <$>
        (simulateQ (popSimImpl g₂ a pk proof) (run adversary pk)).run ([], st₀) := by
  simp only [Pop.run, Adversary.toPop, run, simulateQ_bind, StateT.run_bind, map_bind, bind_assoc]
  rw [simulateQ_pop_simImpl, bind_map_left]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun o ho => ?_
  dsimp only
  have hinv₁ : ∀ e ∈ o.2.1, ∃ i s, lookup e.1.1 o.2.2.key.table = some (i, s) :=
    simulateQ_run_preservesInv _ _ (popSimImpl_preservesInv_cached g₂ a pk proof) _ _
      (by simp) o ho
  have hmap := mapM_simDepHash_run_pop_eq g₂ a pk proof o.1.1 o.2.1 o.2.2
  have hlhs :
      (simulateQ (Pop.impl g₂ a)
        ((o.1.1.mapM fun k => simDepHash (F := F) (k.1, k.2.1)).run o.2.1)).run o.2.2 >>=
      (fun z =>
        (simulateQ (Pop.impl g₂ a)
          (query (spec := Pop.Spec M G₁ G₂) (.inr (.inl (.inl o.1.2.1))))).run z.2 >>=
        (fun w =>
          (simulateQ (Pop.impl g₂ a)
            ((scaleProofs z.1.2 o.1.1).mapM fun k =>
              query (spec := Pop.Spec M G₁ G₂) (.inr (.inr k.1)))).run w.2 >>=
          (fun v =>
            pure (((scaleProofs z.1.2 o.1.1, o.1.2.1, o.1.2.2), w.1, v.1), v.2)))) =
      ((fun z => (z.1.2, z.2)) <$>
        (simulateQ (Pop.impl g₂ a)
          ((o.1.1.mapM fun k => simDepHash (F := F) (k.1, k.2.1)).run o.2.1)).run o.2.2) >>=
      (fun cp =>
        (Pop.onMsg (hash g₂ o.1.2.1) cp.2) >>=
        (fun w =>
          pure (((scaleProofs cp.1 o.1.1, o.1.2.1, o.1.2.2), w.1,
            o.1.1.map fun k => scalarLookup k.1 w.2.key.table • g₂),
            { w.2 with key := ⟨w.2.key.table, w.2.key.signed,
                w.2.key.calls + o.1.1.length⟩ }))) := by
    rw [bind_map_left]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun z hz => ?_
    obtain ⟨hkeys, -⟩ := mapM_simDepHash_keys_cached o.1.1 o.2.1 o.2.2 z hinv₁ hz
    rw [simulateQ_HasQuery_query]
    change (Pop.onMsg (hash g₂ o.1.2.1) z.2) >>= _ = _
    refine OracleComp.bind_congr_of_forall_mem_support _ fun w hw => ?_
    have hkt : w.2.key.table = z.2.key.table := by
      simp only [Pop.onMsg, support_map, Set.mem_image] at hw
      obtain ⟨_, -, rfl⟩ := hw
      rfl
    have hcached : ∀ k ∈ scaleProofs z.1.2 o.1.1,
        ∃ i s, lookup k.1 w.2.key.table = some (i, s) := by
      intro k hk
      simp only [scaleProofs, List.mem_map] at hk
      obtain ⟨k', hk', rfl⟩ := hk
      rw [hkt]
      split <;> exact hkeys k' hk'
    rw [simulateQ_mapM_keyHash_of_cached _ _ hcached, pure_bind]
    have hmap_k : (scaleProofs z.1.2 o.1.1).map (fun k => scalarLookup k.1 w.2.key.table • g₂) =
        o.1.1.map (fun k => scalarLookup k.1 w.2.key.table • g₂) := by
      simp only [scaleProofs, List.map_map]
      refine List.map_congr_left fun k' _ => ?_
      dsimp only [Function.comp_def]
      split <;> rfl
    have hlen : (scaleProofs z.1.2 o.1.1).length = o.1.1.length := by
      simp [scaleProofs]
    rw [hmap_k, hlen]
  have hrhs :
      (simulateQ (popSimImpl g₂ a pk proof)
        (o.1.1.mapM fun k => query (spec := Spec M G₁ D G₂) (.inr (.inl (.inr (k.1, k.2.1)))))).run
          o.2 >>=
      (fun v =>
        (simulateQ (popSimImpl g₂ a pk proof)
          (query (spec := Spec M G₁ D G₂) (.inr (.inl (.inl o.1.2.1))))).run v.2 >>=
        (fun u =>
          toPopOutcome g₂ <$>
            (simulateQ (popSimImpl g₂ a pk proof) (pure (o.1, u.1, v.1))).run u.2)) =
      (Prod.snd <$> (simulateQ (popSimImpl g₂ a pk proof)
        (o.1.1.mapM fun k => query (spec := Spec M G₁ D G₂) (.inr (.inl (.inr (k.1, k.2.1)))))).run
          o.2) >>=
      (fun cp =>
        (Pop.onMsg (hash g₂ o.1.2.1) cp.2) >>=
        (fun w =>
          pure (((scaleProofs cp.1 o.1.1, o.1.2.1, o.1.2.2), w.1,
            o.1.1.map fun k => scalarLookup k.1 w.2.key.table • g₂),
            { w.2 with key := ⟨w.2.key.table, w.2.key.signed,
                w.2.key.calls + o.1.1.length⟩ }))) := by
    rw [bind_map_left]
    refine bind_congr fun v => ?_
    rw [simulateQ_HasQuery_query, popSimImpl_msgHash, Pop.onMsg, bind_map_left, bind_map_left]
    refine bind_congr fun w => ?_
    simp [simulateQ_pure, StateT.run_pure, toPopOutcome]
  have hfin :
      (simulateQ (Pop.impl g₂ a)
        ((o.1.1.mapM fun k => simDepHash (F := F) (k.1, k.2.1)).run o.2.1)).run o.2.2 >>=
      (fun z =>
        (simulateQ (Pop.impl g₂ a)
          (query (spec := Pop.Spec M G₁ G₂) (.inr (.inl (.inl o.1.2.1))))).run z.2 >>=
        (fun w =>
          (simulateQ (Pop.impl g₂ a)
            ((scaleProofs z.1.2 o.1.1).mapM fun k =>
              query (spec := Pop.Spec M G₁ G₂) (.inr (.inr k.1)))).run w.2 >>=
          (fun v =>
            pure (((scaleProofs z.1.2 o.1.1, o.1.2.1, o.1.2.2), w.1, v.1), v.2)))) =
      (simulateQ (popSimImpl g₂ a pk proof)
        (o.1.1.mapM fun k => query (spec := Spec M G₁ D G₂) (.inr (.inl (.inr (k.1, k.2.1)))))).run
          o.2 >>=
      (fun v =>
        (simulateQ (popSimImpl g₂ a pk proof)
          (query (spec := Spec M G₁ D G₂) (.inr (.inl (.inl o.1.2.1))))).run v.2 >>=
        (fun u =>
          pure (toPopOutcome g₂ ((o.1, u.1, v.1), u.2)))) := by
    refine (hlhs.trans (by rw [hmap, ← hrhs])).trans ?_
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
  simpa only [simulateQ_pure, StateT.run_pure, pure_bind, map_pure, bind_assoc] using hfin

/-! ## Hash call bound for the transformed adversary -/

/-- The support relation of a combined state and a deposit-game state, zero scalars included. -/
private def SimRel (g₂ : G₂) (pk : G₁) (t : F)
    (sim : SimState F G₁ G₂ D M) (dep : State F G₁ D M) : Prop :=
  sim.2.msg = dep.msg ∧
  lookup pk sim.2.key.table = some (0, t) ∧
  (∀ e ∈ sim.1, ∃ i s, lookup e.1.1 sim.2.key.table = some (i, s) ∧ e.2.2 = s • g₂) ∧
  dep.dep.table = sim.1.map (fun e => (e.1, e.2.1 * scalarLookup e.1.1 sim.2.key.table)) ∧
  sim.2.key.calls = sim.1.length + 1 ∧
  sim.1.length ≤ dep.dep.calls

omit [AddCommGroup G₁] [Module F G₁] in
/-- One simulated deposit hash has a matching deposit-game hash step that keeps the relation. -/
private theorem simDepHash_step_simRel
    -- The base point, the signing scalar, the honest key `pk`, its hash scalar `t` and a pair `p`.
    {g₂ : G₂} {a : F} {pk : G₁} {t : F} {p : G₁ × D}
    -- A combined state `sim` and a deposit-game state `dep`.
    {sim : SimState F G₁ G₂ D M} {dep : State F G₁ D M}
    -- `sim` and `dep` are in the support relation for `pk` and `t`.
    (hrel : SimRel g₂ pk t sim dep)
    -- An outcome `z`.
    {z : ((F × G₂) × List ((G₁ × D) × F × G₂)) × Pop.State F G₁ M}
    -- `z` is a possible outcome of one simulated deposit hash of `p` from `sim`.
    (hz : z ∈ support ((simulateQ (Pop.impl g₂ a) (simDepHash (F := F) p sim.1)).run sim.2)) :
    -- Some deposit-game state `dep'` exists.
    ∃ dep' : State F G₁ D M,
      -- The deposit hash of `p` from `dep` can answer the scaled key hash and reach `dep'`.
      (z.1.1.1 • z.1.1.2, dep') ∈ support (depHash g₂ p dep) ∧
      -- The new combined state and `dep'` are in the relation.
      SimRel g₂ pk t (z.1.2, z.2) dep' ∧
      -- The key hash in the answer is the table scalar of the key of `p`, times `g₂`.
      z.1.1.2 = scalarLookup p.1 z.2.key.table • g₂ := by
  obtain ⟨hmsg, hpk, hcached, hdt, hkc, hlen⟩ := hrel
  have hlk_dep : lookup p dep.dep.table =
      (lookup p sim.1).map fun q => (q.1, q.2.1 * scalarLookup p.1 sim.2.key.table) := by
    rw [hdt, lookup_map_snd]
  unfold simDepHash at hz
  cases hl : lookup p sim.1 with
  | some q =>
    obtain ⟨j, u, hx⟩ := q
    rw [hl] at hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rw [hl, Option.map_some] at hlk_dep
    have hmem : (p, (u, hx)) ∈ sim.1 := List.mem_of_getElem? (getElem?_of_lookup hl)
    obtain ⟨i, s, hlk_x, hhx⟩ := hcached _ hmem
    have hsc : scalarLookup p.1 sim.2.key.table = s := by simp [scalarLookup, hlk_x]
    refine ⟨{ dep with dep := ⟨dep.dep.table, dep.dep.signed, dep.dep.calls + 1⟩ },
      ?_, ?_, by rw [hhx, hsc]⟩
    · rw [depHash_of_lookup_some hlk_dep, support_pure, Set.mem_singleton_iff]
      rw [hhx, hsc, smul_smul]
    · exact ⟨hmsg, hpk, hcached, hdt, hkc, by dsimp only; omega⟩
  | none =>
    rw [hl] at hz
    rw [hl, Option.map_none] at hlk_dep
    simp only [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind,
      support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, hw, u, hu, hz⟩ := hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    change w ∈ support (Pop.keyHash g₂ p.1 sim.2) at hw
    obtain ⟨⟨i, s, hlk_x, hw1⟩, ⟨tail, htail⟩, hwmsg, hwkc⟩ :=
      Pop.mem_support_keyHash hw
    rw [pop_simulateQ_liftM, support_map] at hu
    obtain ⟨r, -, rfl⟩ := hu
    have hsc : scalarLookup p.1 w.2.key.table = s := by simp [scalarLookup, hlk_x]
    let dep' : State F G₁ D M :=
      { dep with dep := ⟨dep.dep.table ++ [(p, r * s)], dep.dep.signed, dep.dep.calls + 1⟩ }
    refine ⟨dep', ?_, ?_, by rw [hw1, hsc]⟩
    · rw [depHash_of_lookup_none hlk_dep, support_map, Set.mem_image]
      refine ⟨r * s, by simp, ?_⟩
      rw [hw1, smul_smul]
    · refine ⟨hwmsg.trans hmsg, by rw [htail]; exact lookup_append_of_some tail hpk, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.1 he with he | he
        · obtain ⟨i', s', hlk', hh'⟩ := hcached e he
          exact ⟨i', s', by rw [htail]; exact lookup_append_of_some tail hlk', hh'⟩
        · rw [List.mem_singleton.1 he]
          exact ⟨i, s, hlk_x, hw1⟩
      · dsimp only [dep']
        rw [hdt, List.map_append, List.map_singleton, hsc]
        congr 1
        refine List.map_congr_left fun e he => ?_
        obtain ⟨i', s', hlk', -⟩ := hcached e he
        have hlk'' : lookup e.1.1 w.2.key.table = some (i', s') := by
          rw [htail]; exact lookup_append_of_some tail hlk'
        simp [scalarLookup, hlk', hlk'']
      · simp [hwkc, hkc]
      · simp only [dep', List.length_append, List.length_singleton]
        omega

omit [AddCommGroup G₁] [Module F G₁] in
/-- Every support path of the combined oracles matches one of the deposit-game oracles. -/
private theorem mem_support_impl_of_popSimImpl
    -- A result type, the base point, the signing scalar, the honest key `pk` and its scalar `t`.
    {α : Type} {g₂ : G₂} {a : F} {pk : G₁} {t : F}
    -- A computation of the deposit game.
    (oa : OracleComp (Spec M G₁ D G₂) α) :
    -- For every combined state `sim`, deposit-game state `dep` and outcome `w`, it holds.
    ∀ {sim : SimState F G₁ G₂ D M} {dep : State F G₁ D M} {w : α × SimState F G₁ G₂ D M},
      -- `sim` and `dep` are in the support relation for `pk` and `t`.
      SimRel g₂ pk t sim dep →
      -- `w` is a possible outcome of `oa` on the combined oracles, with the proof `a t g₂`.
      w ∈ support ((simulateQ (popSimImpl g₂ a pk (a • (t • g₂))) oa).run sim) →
      -- Some deposit-game state `dep'` exists.
      ∃ dep' : State F G₁ D M,
        -- The deposit-game oracles can run `oa` from `dep` to the same result and `dep'`.
        (w.1, dep') ∈ support ((simulateQ (impl g₂ a pk) oa).run dep) ∧
        -- The final combined state and `dep'` are in the relation.
        SimRel g₂ pk t w.2 dep' := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro sim dep w hrel hw
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨dep, by simp [simulateQ_pure, StateT.run_pure], hrel⟩
  | query_bind q k ih =>
    intro sim dep w hrel hw
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind,
      Set.mem_iUnion] at hw
    obtain ⟨u, hu, hw'⟩ := hw
    have hstep : ∃ dep₁ : State F G₁ D M,
        (u.1, dep₁) ∈ support ((impl g₂ a pk q).run dep) ∧ SimRel g₂ pk t u.2 dep₁ := by
      obtain ⟨hmsg, hpk, hcached, hdt, hkc, hlen⟩ := hrel
      rcases q with n | (m | p) | (m | d)
      · rw [popSimImpl_unif, support_map] at hu
        obtain ⟨r, hr, rfl⟩ := hu
        exact ⟨dep, by change (r, dep) ∈ support ((·, dep) <$> _); simp,
          ⟨hmsg, hpk, hcached, hdt, hkc, hlen⟩⟩
      · rw [popSimImpl_msgHash, support_map] at hu
        obtain ⟨y, hy, rfl⟩ := hu
        refine ⟨{ dep with msg := y.2 }, ?_, ⟨rfl, hpk, hcached, hdt, hkc, hlen⟩⟩
        change (y.1, { dep with msg := y.2 }) ∈
          support ((fun z => (z.1, { dep with msg := z.2 })) <$> hash g₂ m dep.msg)
        rw [← hmsg, support_map, Set.mem_image]
        exact ⟨y, hy, rfl⟩
      · rw [popSimImpl_depHash, support_map] at hu
        obtain ⟨z, hz, rfl⟩ := hu
        obtain ⟨dep₁, hdep₁, hrel₁, -⟩ :=
          simDepHash_step_simRel ⟨hmsg, hpk, hcached, hdt, hkc, hlen⟩ hz
        exact ⟨dep₁, hdep₁, hrel₁⟩
      · rw [popSimImpl_msgSign, support_map] at hu
        obtain ⟨y, hy, rfl⟩ := hu
        refine ⟨{ dep with msg := y.2 }, ?_, ⟨rfl, hpk, hcached, hdt, hkc, hlen⟩⟩
        change (y.1, { dep with msg := y.2 }) ∈
          support ((fun z => (z.1, { dep with msg := z.2 })) <$> sign g₂ a m dep.msg)
        rw [← hmsg, support_map, Set.mem_image]
        exact ⟨y, hy, rfl⟩
      · rw [popSimImpl_depSign, support_map] at hu
        obtain ⟨z, hz, rfl⟩ := hu
        obtain ⟨dep₁, hdep₁, hrel₁, hzh⟩ :=
          simDepHash_step_simRel ⟨hmsg, hpk, hcached, hdt, hkc, hlen⟩ hz
        have hpk' : scalarLookup pk z.2.key.table = t := by simp [scalarLookup, hrel₁.2.1]
        have hval : z.1.1.1 • (a • (t • g₂)) = a • (z.1.1.1 • z.1.1.2) := by
          rw [hzh, hpk', smul_comm z.1.1.1 a]
        refine ⟨dep₁, ?_, hrel₁⟩
        change (z.1.1.1 • (a • (t • g₂)), dep₁) ∈
          support ((fun y => (a • y.1, y.2)) <$> depHash g₂ (pk, d) dep)
        rw [support_map, Set.mem_image]
        exact ⟨(z.1.1.1 • z.1.1.2, dep₁), hdep₁, by simp [hval]⟩
    obtain ⟨dep₁, hdep₁, hrel₁⟩ := hstep
    obtain ⟨dep', hdep', hrel'⟩ := ih u.1 hrel₁ hw'
    refine ⟨dep', ?_, hrel'⟩
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind, Set.mem_iUnion]
    exact ⟨(u.1, dep₁), hdep₁, hdep'⟩

/-- Every run of the transformed forger makes at most `q` message and `2 * qD + 1` key hashes. -/
theorem hashCallBound_toPop {scheme : Scheme G₁ G₂} {adversary : Adversary G₁ G₂ M D}
    {q qD : ℕ} (hq : HashCallBound F scheme adversary q qD) :
    Pop.HashCallBound F scheme (adversary.toPop F) q (2 * qD + 1) := by
  intro w hw
  unfold Pop.experiment at hw
  simp only [support_bind, Set.mem_iUnion] at hw
  obtain ⟨a, -, v, hv, hw⟩ := hw
  rw [StateT.run_bind, Pop.keyHash_run_init, bind_map_left, support_bind] at hv
  simp only [Set.mem_iUnion] at hv
  obtain ⟨t, -, hv'⟩ := hv
  rw [pop_run_toPop_eq, support_map, Set.mem_image] at hv'
  obtain ⟨u, hu, rfl⟩ := hv'
  simp only [support_pure, Set.mem_singleton_iff] at hw
  subst hw
  have hrel0 : SimRel (M := M) (D := D) scheme.g₂ (a • scheme.g₁) t
      ([], Pop.State.withKey (a • scheme.g₁) t)
      (State.init (F := F) (G₁ := G₁) (D := D) (M := M)) := by
    refine ⟨rfl, ?_, by simp, rfl, rfl, le_rfl⟩
    simp [Pop.State.withKey, lookup]
  obtain ⟨dep, hdep, hrel⟩ :=
    mem_support_impl_of_popSimImpl (run adversary (a • scheme.g₁)) hrel0 hu
  have hbound : dep.msg.calls ≤ q ∧ dep.dep.calls ≤ qD := by
    refine hq (wins scheme (a • scheme.g₁) dep.msg.signed u.1, dep) ?_
    unfold experiment
    rw [mem_support_bind_iff]
    refine ⟨a, by simp, ?_⟩
    rw [mem_support_bind_iff]
    exact ⟨(u.1, dep), hdep, by simp⟩
  have hlen := (mem_support_run_impl hdep).2.2
  obtain ⟨hmsg, -, -, -, hkc, hclen⟩ := hrel
  rcases u with ⟨⟨⟨keys, m, σ⟩, h, hs⟩, cache, ps⟩
  dsimp only [toPopOutcome, State.init] at hlen hkc hclen ⊢
  refine ⟨by rw [hmsg]; exact hbound.1, ?_⟩
  rw [hkc]
  omega

end FieldReduction

end EthLib.Cryptography.Bls.Security.Deposit
