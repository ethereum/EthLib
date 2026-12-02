module

public import EthLib.Cryptography.Proofs.Bls.Security.DepositGame
import VCVio.OracleComp.SimSemantics.StateT.StateSeparating

/-!
# Proofs: BLS aggregates registered by deposits are unforgeable, from co-CDH

A deposit-signature forger reduces to a proof-of-possession forger by scaling each key hash.

The reduction draws a fresh scalar for each deposit pair, so one honest proof signs every deposit.

Combining with the proof-of-possession bound gives a linear bound in the deposit hash calls.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security.Deposit

open OracleComp OracleSpec ENNReal MeasureTheory

variable {F G₁ G₂ M D : Type} [DecidableEq M] [DecidableEq G₁] [DecidableEq D]
  [Field F] [SampleableType F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]

/-! ## Basic properties of the deposit-signature game -/

omit [DecidableEq M] [Field F] [SampleableType F] [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂] in
/-- Mapping table values preserves lookup indices and applies the map to the stored value. -/
private theorem lookup_map_snd {α β γ : Type} [DecidableEq α] (f : α × β → γ)
    (x : α) (l : List (α × β)) :
    lookup x (l.map fun e => (e.1, f e)) = (lookup x l).map fun p => (p.1, f (x, p.2)) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨y, v⟩ := e
    simp only [List.map_cons, lookup] at ih ⊢
    by_cases hy : y = x
    · subst hy
      simp
    · simp only [hy, ↓reduceIte, ih, Option.map_map]
      rfl

/-- The scalar of a deposit pair in the deposit table, or 0 when the pair was never hashed. -/
def depScalar (p : G₁ × D) (st : State F G₁ D M) : F :=
  match lookup p st.depTable with
  | some (_, r) => r
  | none => 0

omit [DecidableEq M] [AddCommGroup G₁] [Module F G₁] in
/-- One deposit hash call answers the pair's scalar times `g2`, and appends at most one entry. -/
theorem mem_support_depHash {g₂ : G₂} {p : G₁ × D} {st : State F G₁ D M}
    {w : G₂ × State F G₁ D M} (hw : w ∈ support (depHash g₂ p st)) :
    w.1 = depScalar p w.2 • g₂ ∧ (∃ i r, lookup p w.2.depTable = some (i, r)) ∧
      (∃ tail, w.2.depTable = st.depTable ++ tail) ∧ w.2.msg = st.msg ∧
        w.2.depCalls = st.depCalls + 1 := by
  unfold depHash at hw
  split at hw
  · next i r h =>
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨by simp [depScalar, h], ⟨i, r, h⟩, ⟨[], by simp⟩, rfl, rfl⟩
  · next h =>
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨r, -, rfl⟩ := hw
    have hl := lookup_append_of_none h r
    exact ⟨by simp [depScalar, hl], ⟨_, r, hl⟩, ⟨_, rfl⟩, rfl, rfl⟩

omit [AddCommGroup G₁] [Module F G₁] in
/-- A step of the deposit oracles never lowers the deposit call count. -/
theorem impl_preservesInv_depCalls (g₂ : G₂) (a : F) (pk : G₁) (c : ℕ) :
    QueryImpl.PreservesInv (impl (M := M) (D := D) g₂ a pk) fun st => c ≤ st.depCalls := by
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
    rw [(mem_support_depHash hx).2.2.2.2]
    omega
  · change x ∈ support ((fun w => _) <$> sign g₂ a m st.msg) at hx
    simp only [support_map, Set.mem_image] at hx
    obtain ⟨_, -, rfl⟩ := hx
    exact hst
  · change x ∈ support ((fun w => _) <$> depHash g₂ (pk, d) st) at hx
    simp only [support_map, Set.mem_image] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    rw [(mem_support_depHash hw).2.2.2.2]
    omega

omit [AddCommGroup G₁] [Module F G₁] in
/-- Verification deposit hashes return each pair's table scalar times `g2`, adding one call each. -/
theorem mem_support_mapM_depHash {g₂ : G₂} {a : F} {pk : G₁} :
    ∀ (l : List (G₁ × D × G₂)) (st : State F G₁ D M) (w : List G₂ × State F G₁ D M),
      w ∈ support ((simulateQ (impl g₂ a pk)
        (l.mapM fun k =>
          query (spec := Spec M G₁ D G₂) (.inr (.inl (.inr (k.1, k.2.1)))))).run st) →
      w.1 = l.map (fun k => depScalar (k.1, k.2.1) w.2 • g₂) ∧
        (∀ k ∈ l, ∃ i r, lookup (k.1, k.2.1) w.2.depTable = some (i, r)) ∧
        (∃ tail, w.2.depTable = st.depTable ++ tail) ∧ w.2.msg = st.msg ∧
        w.2.depCalls = st.depCalls + l.length
  | [], st, w, hw => by
    simp at hw
    subst hw
    simp
  | k :: rest, st, w, hw => by
    rw [List.mapM_cons] at hw
    simp only [simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hw
    obtain ⟨u, hu, v, hv, hw⟩ := hw
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    rw [simulateQ_HasQuery_query] at hu
    change u ∈ support (depHash g₂ (k.1, k.2.1) st) at hu
    obtain ⟨hu1, ⟨i, r, hl⟩, ⟨tail, htail⟩, hmsg, hcalls⟩ := mem_support_depHash hu
    obtain ⟨hv1, hvl, ⟨tail', htail'⟩, hvmsg, hvcalls⟩ := mem_support_mapM_depHash rest u.2 v hv
    have hl' : lookup (k.1, k.2.1) v.2.depTable = some (i, r) := by
      rw [htail']
      exact lookup_append_of_some tail' hl
    refine ⟨?_, fun k' hk' => ?_, ⟨tail ++ tail', by rw [htail', htail, List.append_assoc]⟩,
      hvmsg.trans hmsg, by rw [hvcalls, hcalls, List.length_cons]; omega⟩
    · rw [List.map_cons, ← hv1, hu1]
      simp [depScalar, hl, hl']
    · rcases List.mem_cons.1 hk' with rfl | hk'
      · exact ⟨i, r, hl'⟩
      · exact hvl k' hk'

omit [AddCommGroup G₁] [Module F G₁] in
/-- After a deposit-game run, verification hashes match the deposit table and count calls. -/
theorem mem_support_run_impl {g₂ : G₂} {a : F} {pk : G₁} {adversary : Adversary G₁ G₂ M D}
    {st₀ : State F G₁ D M}
    {w : ((List (G₁ × D × G₂) × M × G₂) × G₂ × List G₂) × State F G₁ D M}
    (hw : w ∈ support ((simulateQ (impl g₂ a pk) (run adversary pk)).run st₀)) :
    w.1.2.2 = w.1.1.1.map (fun k => depScalar (k.1, k.2.1) w.2 • g₂) ∧
      (∀ k ∈ w.1.1.1, ∃ i r, lookup (k.1, k.2.1) w.2.depTable = some (i, r)) ∧
      st₀.depCalls + w.1.1.1.length ≤ w.2.depCalls := by
  simp only [run, simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion] at hw
  obtain ⟨o, ho, v, hv, u, hu, hw⟩ := hw
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
  subst hw
  rw [simulateQ_HasQuery_query] at hu
  change u ∈ support ((fun x => (x.1, { v.2 with msg := x.2 })) <$> hash g₂ o.1.2.1 v.2.msg) at hu
  simp only [support_map, Set.mem_image] at hu
  obtain ⟨u', -, rfl⟩ := hu
  have h0 : st₀.depCalls ≤ o.2.depCalls :=
    simulateQ_run_preservesInv _ _ (impl_preservesInv_depCalls g₂ a pk st₀.depCalls) _ _ le_rfl o ho
  obtain ⟨hv1, hvl, -, -, hvcalls⟩ := mem_support_mapM_depHash o.1.1 o.2 v hv
  refine ⟨hv1, hvl, ?_⟩
  dsimp only
  omega

/-! ## Composing the proof-of-possession oracles with the deposit simulator -/

/-- The combined state of the deposit cache and the proof-of-possession game. -/
abbrev SimState (F G₁ G₂ D M : Type) := List ((G₁ × D) × F × G₂) × Pop.State F G₁ M

/-- Simulate one deposit oracle query directly in the proof-of-possession state. -/
def popSimImpl (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) :
    QueryImpl (Spec M G₁ D G₂) (StateT (SimState F G₁ G₂ D M) ProbComp) :=
  fun q st =>
    (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (Pop.impl g₂ a) ((simImpl (F := F) pk proof q).run st.1)).run st.2

omit [AddCommGroup G₁] [Module F G₁] in
/-- Lifted coins pass through the proof-of-possession oracles without changing state. -/
private theorem pop_simulateQ_liftM (g₂ : G₂) (a : F) {α : Type} (p : ProbComp α)
    (ps : Pop.State F G₁ M) :
    (simulateQ (Pop.impl g₂ a) (liftM p : OracleComp (Pop.Spec M G₁ G₂) α)).run ps =
      (·, ps) <$> p := by
  rw [← OracleComp.liftComp_eq_liftM]
  refine QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun t s => ?_) p ps
  rw [liftComp_query]
  change (simulateQ (Pop.impl g₂ a) (liftM ((Pop.Spec M G₁ G₂).query (.inl t)))).run s = _
  rw [simulateQ_spec_query]
  rfl

omit [AddCommGroup G₁] [Module F G₁] in
private theorem popSimImpl_unif (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) (n : ℕ)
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
private theorem popSimImpl_msgHash (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) (m : M)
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
private theorem popSimImpl_msgSign (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) (m : M)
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
private theorem popSimImpl_depHash (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) (p : G₁ × D)
    (st : SimState F G₁ G₂ D M) :
    (popSimImpl g₂ a pk proof (.inr (.inl (.inr p)))).run st =
      (fun z => (z.1.1.1 • z.1.1.2, (z.1.2, z.2))) <$>
        (simulateQ (Pop.impl g₂ a) (simDepHash (F := F) p st.1)).run st.2 := by
  change (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (Pop.impl g₂ a)
        ((fun w => (w.1.1 • w.1.2, w.2)) <$> simDepHash (F := F) p st.1)).run st.2 = _
  rw [simulateQ_map, StateT.run_map, Functor.map_map]

omit [AddCommGroup G₁] [Module F G₁] in
private theorem popSimImpl_depSign (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) (d : D)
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
private theorem mapM_simDepHash_run_pop_eq (g₂ : G₂) (a : F) (pk : G₁) (proof : G₂) :
    ∀ (l : List (G₁ × D × G₂)) (cache : List ((G₁ × D) × F × G₂)) (ps : Pop.State F G₁ M),
      (fun z => (z.1.2, z.2)) <$>
          (simulateQ (Pop.impl g₂ a)
            ((l.mapM fun k => simDepHash (F := F) (k.1, k.2.1)).run cache)).run ps =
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
    ∀ (l : List (G₁ × G₂)) (ps : Pop.State F G₁ M),
      (∀ k ∈ l, ∃ i s, lookup k.1 ps.keyTable = some (i, s)) →
      (simulateQ (Pop.impl g₂ a)
        (l.mapM fun k => query (spec := Pop.Spec M G₁ G₂) (.inr (.inr k.1)))).run ps =
        pure (l.map (fun k => Pop.keyScalar k.1 ps • g₂),
          { ps with keyCalls := ps.keyCalls + l.length })
  | [], ps, _ => by
    simp [simulateQ_pure, StateT.run_pure]
  | k :: rest, ps, hl => by
    obtain ⟨i, s, hk⟩ := hl k (List.mem_cons_self ..)
    rw [List.mapM_cons]
    simp only [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind]
    change Pop.keyHash g₂ k.1 ps >>= _ = _
    rw [Pop.keyHash_of_lookup_some hk, pure_bind]
    have hrest := simulateQ_mapM_keyHash_of_cached (g₂ := g₂) (a := a) rest
      { ps with keyCalls := ps.keyCalls + 1 }
      (fun k' hk' => hl k' (List.mem_cons_of_mem _ hk'))
    simp only [simulateQ_pure, StateT.run_pure, hrest, pure_bind]
    simp only [Pop.keyScalar, hk, List.map_cons, List.length_cons]
    refine congrArg pure (Prod.ext rfl ?_)
    have hkc : ps.keyCalls + 1 + rest.length = ps.keyCalls + (rest.length + 1) := by omega
    rw [hkc]

omit [AddCommGroup G₁] [Module F G₁] in
/-- Every entry placed in the deposit cache has its key in the proof-of-possession key table. -/
private theorem simDepHash_preserves_cached {g₂ : G₂} {a : F} {p : G₁ × D}
    {cache : List ((G₁ × D) × F × G₂)} {ps : Pop.State F G₁ M}
    {z : ((F × G₂) × List ((G₁ × D) × F × G₂)) × Pop.State F G₁ M}
    (hinv : ∀ e ∈ cache, ∃ i s, lookup e.1.1 ps.keyTable = some (i, s))
    (hz : z ∈ support ((simulateQ (Pop.impl g₂ a) (simDepHash (F := F) p cache)).run ps)) :
    (∃ i s, lookup p.1 z.2.keyTable = some (i, s)) ∧
      (∀ e ∈ z.1.2, ∃ i s, lookup e.1.1 z.2.keyTable = some (i, s)) ∧
      (∃ tail, z.2.keyTable = ps.keyTable ++ tail) := by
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
    obtain ⟨-, ⟨i, s, hlk⟩, ⟨tail, htail⟩, -, -⟩ := Pop.mem_support_keyHash hw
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
      fun st => ∀ e ∈ st.1, ∃ i s, lookup e.1.1 st.2.keyTable = some (i, s) := by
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
private theorem mapM_simDepHash_keys_cached {g₂ : G₂} {a : F} :
    ∀ (l : List (G₁ × D × G₂)) (cache : List ((G₁ × D) × F × G₂)) (ps : Pop.State F G₁ M)
      (z : (List (F × G₂) × List ((G₁ × D) × F × G₂)) × Pop.State F G₁ M),
      (∀ e ∈ cache, ∃ i s, lookup e.1.1 ps.keyTable = some (i, s)) →
      z ∈ support ((simulateQ (Pop.impl g₂ a)
        ((l.mapM fun k => simDepHash (F := F) (k.1, k.2.1)).run cache)).run ps) →
      (∀ k ∈ l, ∃ i s, lookup k.1 z.2.keyTable = some (i, s)) ∧
        (∃ tail, z.2.keyTable = ps.keyTable ++ tail)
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
  (((scaleProofs cache keys, m, σ), h, keys.map fun k => Pop.keyScalar k.1 ps • g₂),
    { ps with keyCalls := ps.keyCalls + keys.length })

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
  have hinv₁ : ∀ e ∈ o.2.1, ∃ i s, lookup e.1.1 o.2.2.keyTable = some (i, s) :=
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
            o.1.1.map fun k => Pop.keyScalar k.1 w.2 • g₂),
            { w.2 with keyCalls := w.2.keyCalls + o.1.1.length }))) := by
    rw [bind_map_left]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun z hz => ?_
    obtain ⟨hkeys, -⟩ := mapM_simDepHash_keys_cached o.1.1 o.2.1 o.2.2 z hinv₁ hz
    rw [simulateQ_HasQuery_query]
    change (Pop.onMsg (hash g₂ o.1.2.1) z.2) >>= _ = _
    refine OracleComp.bind_congr_of_forall_mem_support _ fun w hw => ?_
    have hkt : w.2.keyTable = z.2.keyTable := by
      simp only [Pop.onMsg, support_map, Set.mem_image] at hw
      obtain ⟨_, -, rfl⟩ := hw
      rfl
    have hcached : ∀ k ∈ scaleProofs z.1.2 o.1.1, ∃ i s, lookup k.1 w.2.keyTable = some (i, s) := by
      intro k hk
      simp only [scaleProofs, List.mem_map] at hk
      obtain ⟨k', hk', rfl⟩ := hk
      rw [hkt]
      split <;> exact hkeys k' hk'
    rw [simulateQ_mapM_keyHash_of_cached _ _ hcached, pure_bind]
    have hmap_k : (scaleProofs z.1.2 o.1.1).map (fun k => Pop.keyScalar k.1 w.2 • g₂) =
        o.1.1.map (fun k => Pop.keyScalar k.1 w.2 • g₂) := by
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
            o.1.1.map fun k => Pop.keyScalar k.1 w.2 • g₂),
            { w.2 with keyCalls := w.2.keyCalls + o.1.1.length }))) := by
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
  lookup pk sim.2.keyTable = some (0, t) ∧
  (∀ e ∈ sim.1, ∃ i s, lookup e.1.1 sim.2.keyTable = some (i, s) ∧ e.2.2 = s • g₂) ∧
  dep.depTable = sim.1.map (fun e => (e.1, e.2.1 * Pop.keyScalar e.1.1 sim.2)) ∧
  sim.2.keyCalls = sim.1.length + 1 ∧
  sim.1.length ≤ dep.depCalls

omit [AddCommGroup G₁] [Module F G₁] in
/-- One simulated deposit hash has a matching deposit-game hash step that keeps the relation. -/
private theorem simDepHash_step_simRel {g₂ : G₂} {a : F} {pk : G₁} {t : F} {p : G₁ × D}
    {sim : SimState F G₁ G₂ D M} {dep : State F G₁ D M}
    (hrel : SimRel g₂ pk t sim dep)
    {z : ((F × G₂) × List ((G₁ × D) × F × G₂)) × Pop.State F G₁ M}
    (hz : z ∈ support ((simulateQ (Pop.impl g₂ a) (simDepHash (F := F) p sim.1)).run sim.2)) :
    ∃ dep' : State F G₁ D M,
      (z.1.1.1 • z.1.1.2, dep') ∈ support (depHash g₂ p dep) ∧
      SimRel g₂ pk t (z.1.2, z.2) dep' ∧
      z.1.1.2 = Pop.keyScalar p.1 z.2 • g₂ := by
  obtain ⟨hmsg, hpk, hcached, hdt, hkc, hlen⟩ := hrel
  have hlk_dep : lookup p dep.depTable =
      (lookup p sim.1).map fun q => (q.1, q.2.1 * Pop.keyScalar p.1 sim.2) := by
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
    have hsc : Pop.keyScalar p.1 sim.2 = s := by simp [Pop.keyScalar, hlk_x]
    refine ⟨{ dep with depCalls := dep.depCalls + 1 }, ?_, ?_, by rw [hhx, hsc]⟩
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
    obtain ⟨hw1, ⟨i, s, hlk_x⟩, ⟨tail, htail⟩, hwmsg, hwkc⟩ := Pop.mem_support_keyHash hw
    rw [pop_simulateQ_liftM, support_map] at hu
    obtain ⟨r, -, rfl⟩ := hu
    have hsc : Pop.keyScalar p.1 w.2 = s := by simp [Pop.keyScalar, hlk_x]
    let dep' : State F G₁ D M :=
      { dep with depTable := dep.depTable ++ [(p, r * s)], depCalls := dep.depCalls + 1 }
    refine ⟨dep', ?_, ?_, hw1⟩
    · rw [depHash_of_lookup_none hlk_dep, support_map, Set.mem_image]
      refine ⟨r * s, by simp, ?_⟩
      rw [hw1, hsc, smul_smul]
    · refine ⟨hwmsg.trans hmsg, by rw [htail]; exact lookup_append_of_some tail hpk, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.1 he with he | he
        · obtain ⟨i', s', hlk', hh'⟩ := hcached e he
          exact ⟨i', s', by rw [htail]; exact lookup_append_of_some tail hlk', hh'⟩
        · rw [List.mem_singleton.1 he]
          exact ⟨i, s, hlk_x, by rw [hw1, hsc]⟩
      · dsimp only [dep']
        rw [hdt, List.map_append, List.map_singleton, hsc]
        congr 1
        refine List.map_congr_left fun e he => ?_
        obtain ⟨i', s', hlk', -⟩ := hcached e he
        have hlk'' : lookup e.1.1 w.2.keyTable = some (i', s') := by
          rw [htail]; exact lookup_append_of_some tail hlk'
        simp [Pop.keyScalar, hlk', hlk'']
      · simp [hwkc, hkc]
      · simp only [dep', List.length_append, List.length_singleton]
        omega

omit [AddCommGroup G₁] [Module F G₁] in
/-- Every support path of the combined oracles matches one of the deposit-game oracles. -/
private theorem mem_support_impl_of_popSimImpl {α : Type} {g₂ : G₂} {a : F} {pk : G₁} {t : F}
    (oa : OracleComp (Spec M G₁ D G₂) α) :
    ∀ {sim : SimState F G₁ G₂ D M} {dep : State F G₁ D M} {w : α × SimState F G₁ G₂ D M},
      SimRel g₂ pk t sim dep →
      w ∈ support ((simulateQ (popSimImpl g₂ a pk (a • (t • g₂))) oa).run sim) →
      ∃ dep' : State F G₁ D M,
        (w.1, dep') ∈ support ((simulateQ (impl g₂ a pk) oa).run dep) ∧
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
        have hpk' : Pop.keyScalar pk z.2 = t := by simp [Pop.keyScalar, hrel₁.2.1]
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
  have hbound : dep.msg.calls ≤ q ∧ dep.depCalls ≤ qD := by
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

/-! ## Dummy key-table coupling and bad-event bounds -/

/-- The deposit-game state with an unused key table like the proof-of-possession key oracle. -/
private structure DummyState (F G₁ D M : Type) where
  dep : State F G₁ D M
  keyTable : List (G₁ × F)
  keyCalls : ℕ

/-- The initial dummy state after drawing scalar `t` for the honest key `pk`. -/
private def DummyState.withKey (pk : G₁) (t : F) : DummyState F G₁ D M :=
  ⟨State.init, [(pk, t)], 1⟩

/-- The scalar of a key in a key table, or 0 when absent. -/
private def dummyKeyScalar (x : G₁) (kt : List (G₁ × F)) : F :=
  match lookup x kt with
  | some (_, s) => s
  | none => 0

/-- One dummy key-table step: keep the table if `x` is present, else draw a uniform scalar. -/
private def dummyKeyStep (x : G₁) (kt : List (G₁ × F)) (kc : ℕ) :
    ProbComp (List (G₁ × F) × ℕ) :=
  match lookup x kt with
  | some _ => pure (kt, kc + 1)
  | none => (fun s => (kt ++ [(x, s)], kc + 1)) <$> ($ᵗ F)

/-- Deposit hash with a side key-table update on every new deposit pair. -/
private def dummyDepHash (g₂ : G₂) (p : G₁ × D) :
    StateT (DummyState F G₁ D M) ProbComp G₂ := fun st =>
  match lookup p st.dep.depTable with
  | some (_, r) =>
    pure (r • g₂, { st with dep := { st.dep with depCalls := st.dep.depCalls + 1 } })
  | none => do
    let kt' ← dummyKeyStep p.1 st.keyTable st.keyCalls
    let r ← $ᵗ F
    return (r • g₂,
      ⟨{ st.dep with depTable := st.dep.depTable ++ [(p, r)], depCalls := st.dep.depCalls + 1 },
        kt'.1, kt'.2⟩)

/-- Deposit-game oracles carrying the dummy key table. -/
private def dummyImpl (g₂ : G₂) (a : F) (pk : G₁) :
    QueryImpl (Spec M G₁ D G₂) (StateT (DummyState F G₁ D M) ProbComp)
  | .inl n => fun st => (·, st) <$> (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl m)) => fun st =>
      (fun z => (z.1, { st with dep := { st.dep with msg := z.2 } })) <$> hash g₂ m st.dep.msg
  | .inr (.inl (.inr p)) => (dummyDepHash g₂ p : StateT (DummyState F G₁ D M) ProbComp G₂)
  | .inr (.inr (.inl m)) => fun st =>
      (fun z => (z.1, { st with dep := { st.dep with msg := z.2 } })) <$> sign g₂ a m st.dep.msg
  | .inr (.inr (.inr d)) => (fun st =>
      (fun z => (a • z.1, z.2)) <$> dummyDepHash g₂ (pk, d) st :
      StateT (DummyState F G₁ D M) ProbComp G₂)

omit [AddCommGroup G₁] [Module F G₁] in
/-- Erasing the extra key table keeps the distribution of the deposit-game oracles. -/
private theorem evalDistEq_dummyImpl_dep {α : Type} (g₂ : G₂) (a : F) (pk : G₁)
    (oa : OracleComp (Spec M G₁ D G₂) α) (st : DummyState F G₁ D M) :
    (Prod.map id DummyState.dep <$> (simulateQ (dummyImpl g₂ a pk) oa).run st) =ᵈ
      ((simulateQ (impl g₂ a pk) oa).run st.dep) := by
  refine OracleComp.evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (dummyImpl g₂ a pk) (impl g₂ a pk) DummyState.dep (fun q s => ?_) oa st
  have hdep : ∀ p : G₁ × D,
      (Prod.map id DummyState.dep <$> dummyDepHash g₂ p s) =ᵈ depHash g₂ p s.dep := by
    intro p
    unfold dummyDepHash depHash
    cases lookup p s.dep.depTable with
    | some _ => exact EvalDistEq.refl _
    | none =>
      let : MeasurableSpace (G₂ × State F G₁ D M) := ⊤
      simp only [bind_pure_comp, map_bind, Functor.map_map, Prod.map, id]
      rw [evalDistEq_iff_evalDist_eq, OracleComp.evalDist_bind_const]
  rcases q with n | (m | p) | (m | d)
  · change (Prod.map id DummyState.dep <$> ((·, s) <$> _)) =ᵈ ((·, s.dep) <$> _)
    rw [Functor.map_map]
    exact EvalDistEq.refl _
  · change (Prod.map id DummyState.dep <$> ((fun z => _) <$> hash g₂ m s.dep.msg)) =ᵈ
      ((fun z => _) <$> hash g₂ m s.dep.msg)
    rw [Functor.map_map]
    exact EvalDistEq.refl _
  · exact hdep p
  · change (Prod.map id DummyState.dep <$> ((fun z => _) <$> sign g₂ a m s.dep.msg)) =ᵈ
      ((fun z => _) <$> sign g₂ a m s.dep.msg)
    rw [Functor.map_map]
    exact EvalDistEq.refl _
  · change (Prod.map id DummyState.dep <$> ((fun z => (a • z.1, z.2)) <$>
        dummyDepHash g₂ (pk, d) s)) =ᵈ ((fun z => (a • z.1, z.2)) <$> depHash g₂ (pk, d) s.dep)
    have h1 : Prod.map id DummyState.dep <$> ((fun z => (a • z.1, z.2)) <$>
        dummyDepHash g₂ (pk, d) s) =
      (fun z : G₂ × State F G₁ D M => (a • z.1, z.2)) <$>
        (Prod.map id DummyState.dep <$> dummyDepHash g₂ (pk, d) s) := by
      rw [Functor.map_map, Functor.map_map]
      rfl
    rw [h1]
    exact (hdep (pk, d)).map _

omit [AddCommGroup G₁] [Module F G₁] in
/-- Every support output with the extra key table projects to one of the deposit-game oracles. -/
private theorem mem_support_impl_of_dummyImpl {α : Type} {g₂ : G₂} {a : F} {pk : G₁}
    {oa : OracleComp (Spec M G₁ D G₂) α} :
    ∀ {st : DummyState F G₁ D M} {w : α × DummyState F G₁ D M},
      w ∈ support ((simulateQ (dummyImpl g₂ a pk) oa).run st) →
      (w.1, w.2.dep) ∈ support ((simulateQ (impl g₂ a pk) oa).run st.dep) := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro st w hw
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    simp [simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    intro st w hw
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind,
      Set.mem_iUnion] at hw ⊢
    obtain ⟨u, hu, hw'⟩ := hw
    refine ⟨(u.1, u.2.dep), ?_, ih u.1 hw'⟩
    have hdep : ∀ p (z : G₂ × DummyState F G₁ D M),
        z ∈ support (dummyDepHash g₂ p st) → (z.1, z.2.dep) ∈ support (depHash g₂ p st.dep) := by
      intro p z hz
      unfold dummyDepHash at hz
      unfold depHash
      cases hl : lookup p st.dep.depTable with
      | some qr =>
        rw [hl] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp
      | none =>
        rw [hl] at hz
        simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, -, r, hr, rfl⟩ := hz
        simp
    rcases q with n | (m | p) | (m | d)
    · change u ∈ support ((·, st) <$> _) at hu
      simp only [support_map, Set.mem_image] at hu
      obtain ⟨r, -, rfl⟩ := hu
      change (r, st.dep) ∈ support ((·, st.dep) <$> _)
      simp
    · change u ∈ support ((fun z => _) <$> hash g₂ m st.dep.msg) at hu
      simp only [support_map, Set.mem_image] at hu
      obtain ⟨z, hz, rfl⟩ := hu
      change (z.1, { st.dep with msg := z.2 }) ∈ support ((fun z => _) <$> hash g₂ m st.dep.msg)
      rw [support_map, Set.mem_image]
      exact ⟨z, hz, rfl⟩
    · exact hdep p u hu
    · change u ∈ support ((fun z => _) <$> sign g₂ a m st.dep.msg) at hu
      simp only [support_map, Set.mem_image] at hu
      obtain ⟨z, hz, rfl⟩ := hu
      change (z.1, { st.dep with msg := z.2 }) ∈ support ((fun z => _) <$> sign g₂ a m st.dep.msg)
      rw [support_map, Set.mem_image]
      exact ⟨z, hz, rfl⟩
    · change u ∈ support ((fun z => (a • z.1, z.2)) <$> dummyDepHash g₂ (pk, d) st) at hu
      simp only [support_map, Set.mem_image] at hu
      obtain ⟨z, hz, rfl⟩ := hu
      change (a • z.1, z.2.dep) ∈ support ((fun z => (a • z.1, z.2)) <$> depHash g₂ (pk, d) st.dep)
      rw [support_map, Set.mem_image]
      exact ⟨(z.1, z.2.dep), hdep (pk, d) z hz, rfl⟩

/-- Some deposit pair has the scalar 0. -/
private def ZeroDep (st : DummyState F G₁ D M) : Prop := ∃ e ∈ st.dep.depTable, e.2 = 0

/-- Some key in the dummy key table has the scalar 0. -/
private def ZeroKeyAll (st : DummyState F G₁ D M) : Prop := ∃ e ∈ st.keyTable, e.2 = 0

/-- The honest key sits at index 0 with scalar `t`, and every deposit key is in the key table. -/
private def DummyInv (pk : G₁) (t : F) (st : DummyState F G₁ D M) : Prop :=
  lookup pk st.keyTable = some (0, t) ∧
  (∀ e ∈ st.dep.depTable, ∃ i s, lookup e.1.1 st.keyTable = some (i, s)) ∧
  st.dep.depTable.length ≤ st.dep.depCalls ∧
  st.keyTable.length ≤ st.dep.depTable.length + 1

omit [DecidableEq M] [AddCommGroup G₁] [Module F G₁] in
/-- One deposit hash keeps the invariant and grows each table by at most one entry. -/
private theorem mem_support_dummyDepHash {g₂ : G₂} {p : G₁ × D} {st : DummyState F G₁ D M}
    {w : G₂ × DummyState F G₁ D M} (hw : w ∈ support (dummyDepHash g₂ p st)) :
    (w.2.dep.depTable = st.dep.depTable ∧ w.2.keyTable = st.keyTable ∧
      w.2.dep.depCalls = st.dep.depCalls + 1) ∨
    (∃ r, w.2.dep.depTable = st.dep.depTable ++ [(p, r)] ∧
      w.2.dep.depCalls = st.dep.depCalls + 1 ∧
      ((w.2.keyTable = st.keyTable ∧ ∃ i s, lookup p.1 st.keyTable = some (i, s)) ∨
        (∃ s, w.2.keyTable = st.keyTable ++ [(p.1, s)] ∧ lookup p.1 st.keyTable = none))) := by
  unfold dummyDepHash at hw
  split at hw
  · simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · simp only [support_bind, Set.mem_iUnion] at hw
    obtain ⟨kt', hkt', r, -, hw⟩ := hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    right
    refine ⟨r, rfl, rfl, ?_⟩
    unfold dummyKeyStep at hkt'
    cases hlk : lookup p.1 st.keyTable with
    | some is =>
      rw [hlk] at hkt'
      simp only [support_pure, Set.mem_singleton_iff] at hkt'
      subst hkt'
      exact Or.inl ⟨rfl, is.1, is.2, rfl⟩
    | none =>
      rw [hlk] at hkt'
      simp only [support_map, Set.mem_image] at hkt'
      obtain ⟨s, -, rfl⟩ := hkt'
      exact Or.inr ⟨s, rfl, rfl⟩

omit [AddCommGroup G₁] [Module F G₁] in
/-- The oracles with the extra key table keep the invariant. -/
private theorem dummyImpl_preservesInv (g₂ : G₂) (a : F) (pk : G₁) (t : F) :
    QueryImpl.PreservesInv (dummyImpl (M := M) (D := D) g₂ a pk) (DummyInv pk t) := by
  intro q st ⟨hpk, hcached, hlen, hklen⟩ z hz
  have hstep : ∀ p (w : G₂ × DummyState F G₁ D M),
      w ∈ support (dummyDepHash g₂ p st) → DummyInv pk t w.2 := by
    intro p w hw
    rcases mem_support_dummyDepHash hw with ⟨hdt, hkt, hdc⟩ | ⟨r, hdt, hdc, hkt⟩
    · refine ⟨by rw [hkt]; exact hpk, by rw [hdt, hkt]; exact hcached, ?_, ?_⟩
      · rw [hdt, hdc]; omega
      · rw [hdt, hkt]; exact hklen
    · rcases hkt with ⟨hkt, i, s, hlk⟩ | ⟨s, hkt, hlk⟩
      · refine ⟨by rw [hkt]; exact hpk, ?_, ?_, ?_⟩
        · intro e he
          rw [hdt, List.mem_append] at he
          rcases he with he | he
          · rw [hkt]; exact hcached e he
          · rw [List.mem_singleton.1 he, hkt]; exact ⟨i, s, hlk⟩
        · rw [hdt, hdc, List.length_append, List.length_singleton]; omega
        · rw [hdt, hkt, List.length_append, List.length_singleton]; omega
      · refine ⟨by rw [hkt]; exact lookup_append_of_some _ hpk, ?_, ?_, ?_⟩
        · intro e he
          rw [hdt, List.mem_append] at he
          rcases he with he | he
          · obtain ⟨i', s', h'⟩ := hcached e he
            exact ⟨i', s', by rw [hkt]; exact lookup_append_of_some _ h'⟩
          · rw [List.mem_singleton.1 he, hkt]
            exact ⟨_, s, lookup_append_of_none hlk s⟩
        · rw [hdt, hdc, List.length_append, List.length_singleton]; omega
        · rw [hdt, hkt, List.length_append, List.length_append, List.length_singleton,
            List.length_singleton]; omega
  rcases q with n | (m | p) | (m | d)
  · change z ∈ support ((·, st) <$> _) at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨hpk, hcached, hlen, hklen⟩
  · change z ∈ support ((fun w => _) <$> hash g₂ m st.dep.msg) at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨hpk, hcached, hlen, hklen⟩
  · exact hstep p z hz
  · change z ∈ support ((fun w => _) <$> sign g₂ a m st.dep.msg) at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨hpk, hcached, hlen, hklen⟩
  · change z ∈ support ((fun w => (a • w.1, w.2)) <$> dummyDepHash g₂ (pk, d) st) at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact hstep (pk, d) w hw

omit [AddCommGroup G₁] [Module F G₁] in
/-- The oracles with the extra key table keep a zero key scalar once there is one. -/
private theorem dummyImpl_preservesInv_zeroKeyAll (g₂ : G₂) (a : F) (pk : G₁) :
    QueryImpl.PreservesInv (dummyImpl (M := M) (D := D) g₂ a pk) ZeroKeyAll := by
  intro q st ⟨e, he, he0⟩ z hz
  have hstep : ∀ p (w : G₂ × DummyState F G₁ D M),
      w ∈ support (dummyDepHash g₂ p st) → ZeroKeyAll w.2 := by
    intro p w hw
    rcases mem_support_dummyDepHash hw with ⟨-, hkt, -⟩ | ⟨_, -, -, hkt⟩
    · exact ⟨e, by rw [hkt]; exact he, he0⟩
    · rcases hkt with ⟨hkt, -⟩ | ⟨s, hkt, -⟩
      · exact ⟨e, by rw [hkt]; exact he, he0⟩
      · exact ⟨e, by rw [hkt]; exact List.mem_append_left _ he, he0⟩
  rcases q with n | (m | p) | (m | d)
  · change z ∈ support ((·, st) <$> _) at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨e, he, he0⟩
  · change z ∈ support ((fun w => _) <$> hash g₂ m st.dep.msg) at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨e, he, he0⟩
  · exact hstep p z hz
  · change z ∈ support ((fun w => _) <$> sign g₂ a m st.dep.msg) at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨e, he, he0⟩
  · change z ∈ support ((fun w => (a • w.1, w.2)) <$> dummyDepHash g₂ (pk, d) st) at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact hstep (pk, d) w hw

omit [AddCommGroup G₁] [Module F G₁] in
/-- Only a new deposit entry can give a zero deposit scalar, with probability `1 / |F|`. -/
private theorem badOnGrowth_zeroDep (g₂ : G₂) (a : F) (pk : G₁) :
    BadOnGrowth (dummyImpl (M := M) (D := D) g₂ a pk) (fun st => st.dep.depTable.length)
      ZeroDep (Nat.card F : ℝ≥0∞)⁻¹ := by
  have hdep_step : ∀ (p : G₁ × D) (s : DummyState F G₁ D M), ¬ZeroDep s →
      (∀ z ∈ support (dummyDepHash g₂ p s),
        z.2.dep.depTable.length = s.dep.depTable.length ∧ ¬ZeroDep z.2) ∨
      ((∀ z ∈ support (dummyDepHash g₂ p s),
        z.2.dep.depTable.length = s.dep.depTable.length + 1) ∧
        Pr{let z ← dummyDepHash g₂ p s}[ZeroDep z.2] ≤ (Nat.card F : ℝ≥0∞)⁻¹) := by
    intro p s hs
    cases hlk : lookup p s.dep.depTable with
    | some v =>
      left
      intro z hz
      unfold dummyDepHash at hz
      rw [hlk] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, hs⟩
    | none =>
      right
      refine ⟨fun z hz => ?_, ?_⟩
      · unfold dummyDepHash at hz
        rw [hlk] at hz
        simp only [support_bind, Set.mem_iUnion] at hz
        obtain ⟨_, -, _, -, hz⟩ := hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp
      · unfold dummyDepHash
        rw [hlk]
        simp only [bind_pure_comp]
        refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun kt' _ => ?_
        rw [prEvent_map]
        refine (prEvent_mono _ _ (· = 0) fun r hr => ?_).trans
          (SampleableType.prEvent_uniformSample_eq_singleton_natCard 0).le
        obtain ⟨e, he, he0⟩ := hr
        rcases List.mem_append.1 he with he | he
        · exact (hs ⟨e, he, he0⟩).elim
        · rw [List.mem_singleton.1 he] at he0
          exact he0
  refine ⟨fun q s z hz => ?_, fun q s hs => ?_⟩
  · rcases q with n | (m | p) | (m | d)
    · change z ∈ support ((·, s) <$> _) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact le_rfl
    · change z ∈ support ((fun w => _) <$> hash g₂ m s.dep.msg) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact le_rfl
    · rcases mem_support_dummyDepHash hz with ⟨hdt, -⟩ | ⟨_, hdt, -⟩
      · rw [hdt]
      · simp [hdt]
    · change z ∈ support ((fun w => _) <$> sign g₂ a m s.dep.msg) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact le_rfl
    · change z ∈ support ((fun w => (a • w.1, w.2)) <$> dummyDepHash g₂ (pk, d) s) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rcases mem_support_dummyDepHash hw with ⟨hdt, -⟩ | ⟨_, hdt, -⟩
      · rw [hdt]
      · simp [hdt]
  · rcases q with n | (m | p) | (m | d)
    · left
      intro z hz
      change z ∈ support ((·, s) <$> _) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact ⟨rfl, hs⟩
    · left
      intro z hz
      change z ∈ support ((fun w => _) <$> hash g₂ m s.dep.msg) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact ⟨rfl, hs⟩
    · exact hdep_step p s hs
    · left
      intro z hz
      change z ∈ support ((fun w => _) <$> sign g₂ a m s.dep.msg) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact ⟨rfl, hs⟩
    · rcases hdep_step (pk, d) s hs with hstay | ⟨hgrow, hε⟩
      · left
        intro z hz
        change z ∈ support ((fun w => (a • w.1, w.2)) <$> dummyDepHash g₂ (pk, d) s) at hz
        simp only [support_map, Set.mem_image] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact hstay w hw
      · right
        refine ⟨fun z hz => ?_, ?_⟩
        · change z ∈ support ((fun w => (a • w.1, w.2)) <$> dummyDepHash g₂ (pk, d) s) at hz
          simp only [support_map, Set.mem_image] at hz
          obtain ⟨w, hw, rfl⟩ := hz
          exact hgrow w hw
        · change Pr{let z ← (fun w => (a • w.1, w.2)) <$> dummyDepHash g₂ (pk, d) s}[
              ZeroDep z.2] ≤ _
          rw [prEvent_map]
          exact hε

omit [AddCommGroup G₁] [Module F G₁] in
/-- Only a new key entry can give a zero key scalar, with probability `1 / |F|`. -/
private theorem badOnGrowth_zeroKeyAll (g₂ : G₂) (a : F) (pk : G₁) :
    BadOnGrowth (dummyImpl (M := M) (D := D) g₂ a pk) (fun st => st.keyTable.length)
      ZeroKeyAll (Nat.card F : ℝ≥0∞)⁻¹ := by
  have hdep_step : ∀ (p : G₁ × D) (s : DummyState F G₁ D M), ¬ZeroKeyAll s →
      (∀ z ∈ support (dummyDepHash g₂ p s),
        z.2.keyTable.length = s.keyTable.length ∧ ¬ZeroKeyAll z.2) ∨
      ((∀ z ∈ support (dummyDepHash g₂ p s),
        z.2.keyTable.length = s.keyTable.length + 1) ∧
        Pr{let z ← dummyDepHash g₂ p s}[ZeroKeyAll z.2] ≤ (Nat.card F : ℝ≥0∞)⁻¹) := by
    intro p s hs
    cases hlk : lookup p s.dep.depTable with
    | some v =>
      left
      intro z hz
      unfold dummyDepHash at hz
      rw [hlk] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, hs⟩
    | none =>
      cases hlx : lookup p.1 s.keyTable with
      | some v =>
        left
        intro z hz
        unfold dummyDepHash dummyKeyStep at hz
        rw [hlk, hlx] at hz
        simp only [pure_bind, support_bind, Set.mem_iUnion] at hz
        obtain ⟨_, -, hz⟩ := hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨rfl, hs⟩
      | none =>
        right
        refine ⟨fun z hz => ?_, ?_⟩
        · unfold dummyDepHash dummyKeyStep at hz
          rw [hlk, hlx] at hz
          simp only [bind_map_left, support_bind, Set.mem_iUnion] at hz
          obtain ⟨_, -, _, -, hz⟩ := hz
          simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz
          simp
        · unfold dummyDepHash dummyKeyStep
          rw [hlk, hlx]
          simp only [bind_map_left, bind_pure_comp]
          let d₀ := s.dep
          let step : ProbComp (G₂ × DummyState F G₁ D M) :=
            ($ᵗ F : ProbComp F) >>= fun u =>
              (fun r => (r • g₂,
                ⟨{ d₀ with depTable := d₀.depTable ++ [(p, r)], depCalls := d₀.depCalls + 1 },
                  s.keyTable ++ [(p.1, u)], s.keyCalls + 1⟩)) <$> ($ᵗ F)
          have hsub : Pr{let z ← step}[ZeroKeyAll z.2] ≤
              Pr{let u ← ($ᵗ F : ProbComp F)}[u = 0] := by
            let : MeasurableSpace F := ⊤
            dsimp only [step]
            rw [prEvent_bind_eq_lintegral_of_discrete]
            conv_rhs => rw [← bind_pure ($ᵗ F : ProbComp F), prEvent_bind_eq_lintegral_of_discrete]
            refine lintegral_mono fun u => ?_
            rw [prEvent_map]
            by_cases hu : u = 0
            · subst hu
              classical
              rw [prEvent_pure]
              simp [prEvent_le_one]
            · have hfalse : ∀ r : F, ¬ZeroKeyAll (DummyState.mk
                  ⟨d₀.msg, d₀.depTable ++ [(p, r)], d₀.depCalls + 1⟩
                  (s.keyTable ++ [(p.1, u)]) (s.keyCalls + 1)) := by
                intro r ⟨e, he, he0⟩
                rcases List.mem_append.1 he with he | he
                · exact hs ⟨e, he, he0⟩
                · rw [List.mem_singleton.1 he] at he0
                  exact hu he0
              simp [hfalse]
          exact hsub.trans (SampleableType.prEvent_uniformSample_eq_singleton_natCard 0).le
  refine ⟨fun q s z hz => ?_, fun q s hs => ?_⟩
  · rcases q with n | (m | p) | (m | d)
    · change z ∈ support ((·, s) <$> _) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact le_rfl
    · change z ∈ support ((fun w => _) <$> hash g₂ m s.dep.msg) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact le_rfl
    · rcases mem_support_dummyDepHash hz with ⟨-, hkt, -⟩ | ⟨_, -, -, hkt⟩
      · rw [hkt]
      · rcases hkt with ⟨hkt, -⟩ | ⟨_, hkt, -⟩
        · rw [hkt]
        · simp [hkt]
    · change z ∈ support ((fun w => _) <$> sign g₂ a m s.dep.msg) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact le_rfl
    · change z ∈ support ((fun w => (a • w.1, w.2)) <$> dummyDepHash g₂ (pk, d) s) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rcases mem_support_dummyDepHash hw with ⟨-, hkt, -⟩ | ⟨_, -, -, hkt⟩
      · rw [hkt]
      · rcases hkt with ⟨hkt, -⟩ | ⟨_, hkt, -⟩
        · rw [hkt]
        · simp [hkt]
  · rcases q with n | (m | p) | (m | d)
    · left
      intro z hz
      change z ∈ support ((·, s) <$> _) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact ⟨rfl, hs⟩
    · left
      intro z hz
      change z ∈ support ((fun w => _) <$> hash g₂ m s.dep.msg) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact ⟨rfl, hs⟩
    · exact hdep_step p s hs
    · left
      intro z hz
      change z ∈ support ((fun w => _) <$> sign g₂ a m s.dep.msg) at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨_, -, rfl⟩ := hz
      exact ⟨rfl, hs⟩
    · rcases hdep_step (pk, d) s hs with hstay | ⟨hgrow, hε⟩
      · left
        intro z hz
        change z ∈ support ((fun w => (a • w.1, w.2)) <$> dummyDepHash g₂ (pk, d) s) at hz
        simp only [support_map, Set.mem_image] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact hstay w hw
      · right
        refine ⟨fun z hz => ?_, ?_⟩
        · change z ∈ support ((fun w => (a • w.1, w.2)) <$> dummyDepHash g₂ (pk, d) s) at hz
          simp only [support_map, Set.mem_image] at hz
          obtain ⟨w, hw, rfl⟩ := hz
          exact hgrow w hw
        · change Pr{let z ← (fun w => (a • w.1, w.2)) <$> dummyDepHash g₂ (pk, d) s}[
              ZeroKeyAll z.2] ≤ _
          rw [prEvent_map]
          exact hε

/-! ## Projection from `DummyState` to `SimState` and coupling to `popSimImpl` -/

/-- Divide each deposit scalar by its key's scalar to project to the combined state. -/
private def projectDummy (g₂ : G₂) (st : DummyState F G₁ D M) : SimState F G₁ G₂ D M :=
  (st.dep.depTable.map fun e =>
      let s := dummyKeyScalar e.1.1 st.keyTable
      (e.1, (e.2 * s⁻¹, s • g₂)),
    ⟨st.dep.msg, st.keyTable, st.keyCalls⟩)

omit [AddCommGroup G₁] [Module F G₁] in
/-- Before a zero key scalar, one deposit hash step projects to one of the combined oracles. -/
private theorem dominated_dummyDepHash (g₂ : G₂) (a : F) (pk : G₁) (t : F) (p : G₁ × D)
    (st : DummyState F G₁ D M) (hinv : DummyInv pk t st) (hgood : ¬ZeroKeyAll st)
    (Q : G₂ × SimState F G₁ G₂ D M → Prop) :
    Pr{let w ← dummyDepHash g₂ p st}[Q (w.1, projectDummy g₂ w.2) ∧ ¬ZeroKeyAll w.2] ≤
      Pr{let w ← ((popSimImpl g₂ a pk (a • (t • g₂)) (.inr (.inl (.inr p)))).run
        (projectDummy g₂ st))}[Q w] := by
  have hlk_proj : lookup p (projectDummy g₂ st).1 =
      (lookup p st.dep.depTable).map fun q =>
        let s := dummyKeyScalar p.1 st.keyTable
        (q.1, (q.2 * s⁻¹, s • g₂)) := by
    simpa [projectDummy] using lookup_map_snd
      (fun e : (G₁ × D) × F =>
        let s := dummyKeyScalar e.1.1 st.keyTable
        (e.2 * s⁻¹, s • g₂)) p st.dep.depTable
  rw [popSimImpl_depHash]
  unfold dummyDepHash simDepHash
  cases hdp : lookup p st.dep.depTable with
  | some qr =>
    obtain ⟨k, r⟩ := qr
    rw [hdp, Option.map_some] at hlk_proj
    rw [hlk_proj]
    have hmem : (p, r) ∈ st.dep.depTable := List.mem_of_getElem? (getElem?_of_lookup hdp)
    obtain ⟨i, s, hlk_x⟩ := hinv.2.1 _ hmem
    have hs0 : s ≠ 0 := fun h0 =>
      hgood ⟨(p.1, s), List.mem_of_getElem? (getElem?_of_lookup hlk_x), h0⟩
    have hsc : dummyKeyScalar p.1 st.keyTable = s := by simp [dummyKeyScalar, hlk_x]
    have hval : (r * s⁻¹) • (s • g₂) = r • g₂ := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
    classical
    rw [prEvent_def, prEvent_def, evalDist_pure, evalDist_pure]
    simp only [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,
      Set.mem_singleton_iff, eq_iff_iff, iff_true]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (by simpa [hsc, hval, projectDummy] using h1.1)).elim
    · simp
    · exact le_rfl
  | none =>
    rw [hdp, Option.map_none] at hlk_proj
    rw [hlk_proj]
    simp only [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind, map_bind]
    unfold dummyKeyStep
    cases hkx : lookup p.1 st.keyTable with
    | some is =>
      obtain ⟨i, s⟩ := is
      have hs0 : s ≠ 0 := fun h0 =>
        hgood ⟨(p.1, s), List.mem_of_getElem? (getElem?_of_lookup hkx), h0⟩
      have hsc : dummyKeyScalar p.1 st.keyTable = s := by simp [dummyKeyScalar, hkx]
      have hkey : (Pop.impl g₂ a (.inr (.inr p.1))).run (projectDummy g₂ st).2 =
          pure (s • g₂, ⟨st.dep.msg, st.keyTable, st.keyCalls + 1⟩) :=
        Pop.keyHash_of_lookup_some hkx
      rw [hkey]
      simp only [pure_bind, pop_simulateQ_liftM, simulateQ_pure, StateT.run_pure,
        map_pure, bind_pure_comp, prEvent_map]
      conv_rhs =>
        rw [← SampleableType.prEvent_uniformSample_equiv
          (Equiv.mulRight₀ s⁻¹ (inv_ne_zero hs0))]
      refine prEvent_mono _ _ _ fun r hr => ?_
      have hval : (r * s⁻¹) • (s • g₂) = r • g₂ := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
      simpa [Equiv.mulRight₀, projectDummy, List.map_append, hsc, hval] using hr.1
    | none =>
      have hkey : (Pop.impl g₂ a (.inr (.inr p.1))).run (projectDummy g₂ st).2 =
          (fun s => (s • g₂, ⟨st.dep.msg, st.keyTable ++ [(p.1, s)], st.keyCalls + 1⟩)) <$>
            ($ᵗ F) :=
        Pop.keyHash_of_lookup_none hkx
      rw [hkey]
      simp only [bind_map_left, pop_simulateQ_liftM, simulateQ_pure, StateT.run_pure, map_pure]
      let : MeasurableSpace F := ⊤
      rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
      refine lintegral_mono fun s => ?_
      simp only [bind_pure_comp]
      by_cases hs0 : s = 0
      · subst hs0
        have hbad : ∀ r : F, ZeroKeyAll (DummyState.mk
            ⟨st.dep.msg, st.dep.depTable ++ [(p, r)], st.dep.depCalls + 1⟩
            (st.keyTable ++ [(p.1, 0)]) (st.keyCalls + 1)) := fun _ =>
          ⟨(p.1, 0), by simp, rfl⟩
        simp [hbad]
      · conv_rhs =>
          rw [← SampleableType.prEvent_uniformSample_equiv
            (Equiv.mulRight₀ s⁻¹ (inv_ne_zero hs0))]
        refine prEvent_mono _ _ _ fun r hr => ?_
        have hval : (r * s⁻¹) • (s • g₂) = r • g₂ := by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
        have hsc : dummyKeyScalar p.1 (st.keyTable ++ [(p.1, s)]) = s := by
          simp [dummyKeyScalar, lookup_append_of_none hkx s]
        have hmap_eq : st.dep.depTable.map (fun e =>
              let s' := dummyKeyScalar e.1.1 (st.keyTable ++ [(p.1, s)])
              (e.1, (e.2 * s'⁻¹, s' • g₂))) =
            st.dep.depTable.map (fun e =>
              let s' := dummyKeyScalar e.1.1 st.keyTable
              (e.1, (e.2 * s'⁻¹, s' • g₂))) := by
          refine List.map_congr_left fun e he => ?_
          obtain ⟨i', s', hlk'⟩ := hinv.2.1 e he
          have hlk'' := lookup_append_of_some [(p.1, s)] hlk'
          simp [dummyKeyScalar, hlk', hlk'']
        simpa [Equiv.mulRight₀, projectDummy, List.map_append, hmap_eq, hsc, hval] using hr.1

omit [AddCommGroup G₁] [Module F G₁] in
/-- Before a zero key scalar, every step is dominated by the combined oracles under the projection.
-/
private theorem dominatedUntilBad_dummy (g₂ : G₂) (a : F) (pk : G₁) (t : F) :
    QueryImpl.DominatedUntilBad (dummyImpl (M := M) (D := D) g₂ a pk)
      (popSimImpl g₂ a pk (a • (t • g₂))) (projectDummy g₂) (DummyInv pk t) ZeroKeyAll := by
  intro q st hinv hgood Q
  rcases q with n | (m | p) | (m | d)
  · rw [popSimImpl_unif]
    change Pr{let w ← (·, st) <$> _}[_] ≤ Pr{let w ← (·, projectDummy g₂ st) <$> _}[_]
    rw [prEvent_map, prEvent_map]
    exact prEvent_mono _ _ _ fun _ h => h.1
  · rw [popSimImpl_msgHash]
    change Pr{let w ← (fun z => _) <$> hash g₂ m st.dep.msg}[_] ≤ _
    rw [prEvent_map, prEvent_map]
    exact prEvent_mono _ _ _ fun _ h => h.1
  · exact dominated_dummyDepHash g₂ a pk t p st hinv hgood Q
  · rw [popSimImpl_msgSign]
    change Pr{let w ← (fun z => _) <$> sign g₂ a m st.dep.msg}[_] ≤ _
    rw [prEvent_map, prEvent_map]
    exact prEvent_mono _ _ _ fun _ h => h.1
  · have ht0 : t ≠ 0 := fun h0 =>
      hgood ⟨(pk, t), List.mem_of_getElem? (getElem?_of_lookup hinv.1), h0⟩
    have hsc : dummyKeyScalar pk st.keyTable = t := by simp [dummyKeyScalar, hinv.1]
    have hlk_proj : lookup (pk, d) (projectDummy g₂ st).1 =
        (lookup (pk, d) st.dep.depTable).map fun q => (q.1, (q.2 * t⁻¹, t • g₂)) := by
      simpa [projectDummy, hsc] using lookup_map_snd
        (fun e : (G₁ × D) × F =>
          let s := dummyKeyScalar e.1.1 st.keyTable
          (e.2 * s⁻¹, s • g₂)) (pk, d) st.dep.depTable
    rw [popSimImpl_depSign]
    change Pr{let w ← (fun z => (a • z.1, z.2)) <$> dummyDepHash g₂ (pk, d) st}[_] ≤ _
    rw [prEvent_map]
    unfold dummyDepHash simDepHash
    cases hdp : lookup (pk, d) st.dep.depTable with
    | some qr =>
      obtain ⟨k, r⟩ := qr
      rw [hdp, Option.map_some] at hlk_proj
      rw [hlk_proj]
      have hval : (r * t⁻¹) • (a • (t • g₂)) = a • (r • g₂) := by
        rw [smul_smul, smul_smul, mul_comm (r * t⁻¹) a, mul_assoc, mul_assoc, inv_mul_cancel₀ ht0,
          mul_one, ← smul_smul]
      simp only [simulateQ_pure, StateT.run_pure, map_pure]
      classical
      rw [prEvent_def, prEvent_def, evalDist_pure, evalDist_pure]
      simp only [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,
        Set.mem_singleton_iff, eq_iff_iff, iff_true]
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (by simpa [hval, projectDummy] using h1.1)).elim
      · simp
      · exact le_rfl
    | none =>
      rw [hdp, Option.map_none] at hlk_proj
      rw [hlk_proj]
      simp only [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind, map_bind]
      have hkey : (Pop.impl g₂ a (.inr (.inr pk))).run (projectDummy g₂ st).2 =
          pure (t • g₂, ⟨st.dep.msg, st.keyTable, st.keyCalls + 1⟩) :=
        Pop.keyHash_of_lookup_some hinv.1
      unfold dummyKeyStep
      rw [hinv.1, hkey]
      simp only [pure_bind, pop_simulateQ_liftM, simulateQ_pure, StateT.run_pure,
        map_pure, bind_pure_comp, prEvent_map]
      conv_rhs =>
        rw [← SampleableType.prEvent_uniformSample_equiv
          (Equiv.mulRight₀ t⁻¹ (inv_ne_zero ht0))]
      refine prEvent_mono _ _ _ fun r hr => ?_
      have hval : (r * t⁻¹) • (a • (t • g₂)) = a • (r • g₂) := by
        rw [smul_smul, smul_smul, mul_comm (r * t⁻¹) a, mul_assoc, mul_assoc, inv_mul_cancel₀ ht0,
          mul_one, ← smul_smul]
      simpa [Equiv.mulRight₀, projectDummy, List.map_append, hsc, hval] using hr.1

/-! ## Winning preservation and the main security bound -/

omit [DecidableEq M] [DecidableEq G₁] [DecidableEq D] [Field F] [SampleableType F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂] in
/-- Zipping two mapped lists satisfies `all P` whenever `P (f k, g k)` holds for every `k`. -/
private theorem all_zip_map {α β γ : Type} (l : List α) (f : α → β) (g : α → γ)
    (P : β × γ → Bool) (h : ∀ k ∈ l, P (f k, g k) = true) :
    ((l.map f).zip (l.map g)).all P = true := by
  induction l with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨h k (List.mem_cons_self ..), ih fun k' hk' => h k' (List.mem_cons_of_mem _ hk')⟩

/-- A winning deposit-game run without zero scalars yields a winning proof-of-possession run. -/
private theorem wins_toPop_of_wins {scheme : Scheme G₁ G₂} (hsound : scheme.Sound F)
    (hgen : ∀ x : G₁, ∃ sk : F, x = sk • scheme.g₁) {adversary : Adversary G₁ G₂ M D}
    {a t : F}
    {w : ((List (G₁ × D × G₂) × M × G₂) × G₂ × List G₂) × DummyState F G₁ D M}
    (hw : w ∈ support ((simulateQ (dummyImpl scheme.g₂ a (a • scheme.g₁))
      (run adversary (a • scheme.g₁))).run (DummyState.withKey (a • scheme.g₁) t)))
    (hwin : wins scheme (a • scheme.g₁) w.2.dep.msg.signed w.1 = true)
    (hzk : ¬ZeroKeyAll w.2) (hzd : ¬ZeroDep w.2) :
    let out := toPopOutcome scheme.g₂ (w.1, projectDummy scheme.g₂ w.2)
    Pop.wins scheme (a • scheme.g₁) out.2.msg.signed out.1 = true := by
  have hinv : DummyInv (M := M) (D := D) (a • scheme.g₁) t w.2 :=
    simulateQ_run_preservesInv _ _ (dummyImpl_preservesInv scheme.g₂ a (a • scheme.g₁) t) _ _
      ⟨by simp [DummyState.withKey, lookup], by simp [DummyState.withKey, State.init],
        by simp [DummyState.withKey, State.init], by simp [DummyState.withKey, State.init]⟩ w hw
  have hdep := mem_support_impl_of_dummyImpl hw
  obtain ⟨hhs, hlk_dep, -⟩ := mem_support_run_impl hdep
  rcases w with ⟨⟨⟨keys, m, σ⟩, h, hs⟩, st⟩
  dsimp only at hhs hlk_dep hinv hzk hzd
  simp only [wins, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwin
  obtain ⟨⟨⟨⟨hmem, hm⟩, -⟩, hdeps⟩, hagg⟩ := hwin
  have hfst_scale : (scaleProofs (projectDummy scheme.g₂ st).1 keys).map Prod.fst =
      keys.map Prod.fst := by
    simp only [scaleProofs, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    dsimp only [Function.comp_def]
    split <;> rfl
  simp only [toPopOutcome, Pop.wins, hfst_scale, List.length_map, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨⟨⟨⟨hmem, decide_eq_true hm⟩, ?_⟩, ?_⟩, hagg⟩
  · simp [scaleProofs]
  · refine all_zip_map keys _ _ _ fun k₁ hk_mem => ?_
    obtain ⟨j, r, hdp⟩ := hlk_dep k₁ hk_mem
    have hmem_dp : ((k₁.1, k₁.2.1), r) ∈ st.dep.depTable :=
      List.mem_of_getElem? (getElem?_of_lookup hdp)
    obtain ⟨i, s, hkx⟩ := hinv.2.1 _ hmem_dp
    have hs0 : s ≠ 0 := fun h0 =>
      hzk ⟨(k₁.1, s), List.mem_of_getElem? (getElem?_of_lookup hkx), h0⟩
    have hr0 : r ≠ 0 := fun h0 => hzd ⟨((k₁.1, k₁.2.1), r), hmem_dp, h0⟩
    have hsc_dummy : dummyKeyScalar k₁.1 st.keyTable = s := by simp [dummyKeyScalar, hkx]
    have hsc_pop : Pop.keyScalar k₁.1 (projectDummy scheme.g₂ st).2 = s := by
      simp [Pop.keyScalar, projectDummy, hkx]
    have hlk_cache : lookup (k₁.1, k₁.2.1) (projectDummy scheme.g₂ st).1 =
        some (j, (r * s⁻¹, s • scheme.g₂)) := by
      have := lookup_map_snd
        (fun e : (G₁ × D) × F =>
          let s' := dummyKeyScalar e.1.1 st.keyTable
          (e.2 * s'⁻¹, s' • scheme.g₂)) (k₁.1, k₁.2.1) st.dep.depTable
      simpa [projectDummy, hdp, hsc_dummy] using this
    have hisDh : scheme.isDh k₁.1 (r • scheme.g₂) k₁.2.2 = true := by
      have hmem_zip : (k₁, depScalar (k₁.1, k₁.2.1) st.dep • scheme.g₂) ∈ keys.zip hs := by
        rw [hhs, ← List.map_prod_left_eq_zip]
        exact List.mem_map_of_mem hk_mem
      have hd := hdeps _ hmem_zip
      simpa [depScalar, hdp] using hd
    -- The deposit signature is `sk • r • g2` for the key's secret `sk`.
    obtain ⟨sk, hsk⟩ := hgen k₁.1
    have hpi : k₁.2.2 = sk • (r • scheme.g₂) := (hsound sk (r • scheme.g₂) k₁.2.2).mp (hsk ▸ hisDh)
    dsimp only
    rw [hlk_cache, hsc_pop]
    dsimp only
    rw [hsk]
    apply (hsound sk (s • scheme.g₂) _).mpr
    -- Rescaled by `s / r`, it is `sk • s • g2`, a proof under the key hash `s • g2`.
    rw [hpi, smul_comm (r * s⁻¹)⁻¹ sk, smul_smul, mul_inv, inv_inv, smul_smul, mul_assoc,
      mul_comm r⁻¹ s, mul_assoc, inv_mul_cancel₀ hr0, mul_one, ← smul_smul]

/-- The deposit advantage is at most the transformed forger's plus `(2 * qD + 1) / |F|`. -/
theorem forgeAdvantage_le_pop (scheme : Scheme G₁ G₂) (hsound : scheme.Sound F)
    (hgen : ∀ x : G₁, ∃ sk : F, x = sk • scheme.g₁) (adversary : Adversary G₁ G₂ M D)
    {q qD : ℕ} (hq : HashCallBound F scheme adversary q qD) :
    forgeAdvantage F scheme adversary ≤
      Pop.forgeAdvantage F scheme (adversary.toPop F) +
        ((2 * qD + 1 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace F := ⊤
  -- Both games run with honest secret `a` and the scalar `t` of the honest key hash.
  --
  -- The deposit game carries an extra, unused key table; the other game is the simulation.
  let dummyRun (a t : F) := (simulateQ (dummyImpl scheme.g₂ a (a • scheme.g₁))
    (run adversary (a • scheme.g₁))).run (DummyState.withKey (a • scheme.g₁) t)
  let popRun (a t : F) := (simulateQ (popSimImpl scheme.g₂ a (a • scheme.g₁)
    (a • (t • scheme.g₂))) (run adversary (a • scheme.g₁))).run
      ([], Pop.State.withKey (a • scheme.g₁) t)
  -- The deposit advantage is the average over `a` and `t` of the run with the extra key table.
  have hdep_eq : forgeAdvantage F scheme adversary = ∫⁻ a, ∫⁻ t,
      Pr{let w ← dummyRun a t}[
        wins scheme (a • scheme.g₁) w.2.dep.msg.signed w.1 = true] ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F] := by
    unfold forgeAdvantage experiment
    rw [prEvent_bind_eq_lintegral_of_discrete]
    refine lintegral_congr fun a => ?_
    change Pr{let z ← ((simulateQ (impl scheme.g₂ a (a • scheme.g₁))
          (run adversary (a • scheme.g₁))).run State.init >>= fun x =>
            pure (wins scheme (a • scheme.g₁) x.2.msg.signed x.1, x.2))}[z.1 = true] = _
    rw [bind_pure_comp, prEvent_map]
    have hconst : Pr{let x ← ((simulateQ (impl scheme.g₂ a (a • scheme.g₁))
          (run adversary (a • scheme.g₁))).run State.init)}[
          wins scheme (a • scheme.g₁) x.2.msg.signed x.1 = true] =
        ∫⁻ _ : F, Pr{let x ← ((simulateQ (impl scheme.g₂ a (a • scheme.g₁))
          (run adversary (a • scheme.g₁))).run State.init)}[
          wins scheme (a • scheme.g₁) x.2.msg.signed x.1 = true] ∂𝒟[$ᵗ F] := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [hconst]
    refine lintegral_congr fun t => ?_
    have heq := (evalDistEq_dummyImpl_dep scheme.g₂ a (a • scheme.g₁)
      (run adversary (a • scheme.g₁)) (DummyState.withKey (a • scheme.g₁) t)).prEvent_eq
      (fun x => wins scheme (a • scheme.g₁) x.2.msg.signed x.1 = true)
    rw [prEvent_map] at heq
    exact heq.symm
  -- The proof-of-possession advantage is the same average of the simulated run.
  have hpop_eq : Pop.forgeAdvantage F scheme (adversary.toPop F) = ∫⁻ a, ∫⁻ t,
      Pr{let w ← popRun a t}[
        let out := toPopOutcome scheme.g₂ w
        Pop.wins scheme (a • scheme.g₁) out.2.msg.signed out.1 = true] ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F] := by
    rw [Pop.forgeAdvantage_eq_lintegral]
    refine lintegral_congr fun a => lintegral_congr fun t => ?_
    rw [pop_run_toPop_eq, prEvent_map]
  -- For fixed `a` and `t`, a win either wins the simulation or meets a zero scalar.
  --
  -- A zero deposit or key scalar has probability at most `2 * qD / |F|`, and `t = 0` adds one.
  have hstep : ∀ a t : F,
      Pr{let w ← dummyRun a t}[
        wins scheme (a • scheme.g₁) w.2.dep.msg.signed w.1 = true] ≤
      Pr{let y ← (pure t : ProbComp F)}[y = 0] +
        ((2 * qD : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ +
        Pr{let w ← popRun a t}[
          let out := toPopOutcome scheme.g₂ w
          Pop.wins scheme (a • scheme.g₁) out.2.msg.signed out.1 = true] := by
    intro a t
    by_cases ht : t = 0
    · subst ht
      classical
      rw [prEvent_pure]
      simp only [↓reduceIte, add_assoc]
      exact (prEvent_le_one _).trans (by simp)
    · have hcalls : ∀ w ∈ support (dummyRun a t), w.2.dep.depCalls ≤ qD := by
        intro w hw
        have hdep := mem_support_impl_of_dummyImpl hw
        refine (hq (wins scheme (a • scheme.g₁) w.2.dep.msg.signed w.1, w.2.dep) ?_).2
        unfold experiment
        rw [mem_support_bind_iff]
        refine ⟨a, by simp, ?_⟩
        rw [mem_support_bind_iff]
        exact ⟨(w.1, w.2.dep), hdep, by simp⟩
      have hinv0 : DummyInv (M := M) (D := D) (a • scheme.g₁) t
          (DummyState.withKey (M := M) (D := D) (a • scheme.g₁) t) :=
        ⟨by simp [DummyState.withKey, lookup], by simp [DummyState.withKey, State.init],
          by simp [DummyState.withKey, State.init], by simp [DummyState.withKey, State.init]⟩
      have hinv_all : ∀ w ∈ support (dummyRun a t), DummyInv (a • scheme.g₁) t w.2 :=
        simulateQ_run_preservesInv _ _ (dummyImpl_preservesInv scheme.g₂ a (a • scheme.g₁) t) _ _
          hinv0
      have hzd : Pr{let w ← dummyRun a t}[ZeroDep w.2] ≤
          (qD : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ := by
        have h := (badOnGrowth_zeroDep (M := M) (D := D) scheme.g₂ a (a • scheme.g₁)).prEvent_bad_le
          (run adversary (a • scheme.g₁)) (DummyState.withKey (a • scheme.g₁) t)
          (fun ⟨_, h, _⟩ => List.not_mem_nil h)
          (n := qD) (fun w hw => (hinv_all w hw).2.2.1.trans (hcalls w hw))
        simpa [dummyRun, DummyState.withKey, State.init] using h
      have hzk : Pr{let w ← dummyRun a t}[ZeroKeyAll w.2] ≤
          (qD : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ := by
        have h := (badOnGrowth_zeroKeyAll (M := M) (D := D) scheme.g₂ a
            (a • scheme.g₁)).prEvent_bad_le
          (run adversary (a • scheme.g₁)) (DummyState.withKey (a • scheme.g₁) t)
          (fun ⟨e, he, he0⟩ => by
            simp only [DummyState.withKey, List.mem_singleton] at he
            rw [he] at he0
            exact ht he0)
          (n := qD + 1) (fun w hw => by
            have := (hinv_all w hw).2.2.2
            have := (hinv_all w hw).2.2.1
            have := hcalls w hw
            omega)
        simpa [dummyRun, DummyState.withKey] using h
      have hgood : Pr{let w ← dummyRun a t}[
          wins scheme (a • scheme.g₁) w.2.dep.msg.signed w.1 = true ∧
            ¬ZeroKeyAll w.2 ∧ ¬ZeroDep w.2] ≤
        Pr{let w ← popRun a t}[
          let out := toPopOutcome scheme.g₂ w
          Pop.wins scheme (a • scheme.g₁) out.2.msg.signed out.1 = true] := by
        have hproj0 : projectDummy scheme.g₂ (DummyState.withKey (M := M) (D := D)
            (a • scheme.g₁) t) = ([], Pop.State.withKey (a • scheme.g₁) t) := rfl
        dsimp only [dummyRun, popRun]
        rw [← hproj0]
        let P : ((List (G₁ × D × G₂) × M × G₂) × G₂ × List G₂) × SimState F G₁ G₂ D M → Prop :=
          fun w =>
            let out := toPopOutcome scheme.g₂ w
            Pop.wins scheme (a • scheme.g₁) out.2.msg.signed out.1 = true
        refine (prEvent_mono_of_support _ _ (fun w => P (w.1, projectDummy scheme.g₂ w.2) ∧
          ¬ZeroKeyAll w.2) fun w hw ⟨hwin, hzk', hzd'⟩ =>
          ⟨wins_toPop_of_wins hsound hgen hw hwin hzk' hzd', hzk'⟩).trans ?_
        exact (dominatedUntilBad_dummy scheme.g₂ a (a • scheme.g₁) t)
          |>.prEvent_simulateQ_run_map_and_not_bad_le
          (dummyImpl_preservesInv scheme.g₂ a (a • scheme.g₁) t)
          (dummyImpl_preservesInv_zeroKeyAll scheme.g₂ a (a • scheme.g₁))
          (run adversary (a • scheme.g₁)) (DummyState.withKey (a • scheme.g₁) t) hinv0 P
      have hsplit : Pr{let w ← dummyRun a t}[
          wins scheme (a • scheme.g₁) w.2.dep.msg.signed w.1 = true] ≤
        Pr{let w ← dummyRun a t}[ZeroKeyAll w.2] +
        Pr{let w ← dummyRun a t}[ZeroDep w.2] +
        Pr{let w ← dummyRun a t}[
          wins scheme (a • scheme.g₁) w.2.dep.msg.signed w.1 = true ∧
            ¬ZeroKeyAll w.2 ∧ ¬ZeroDep w.2] := by
        refine (prEvent_mono _ _ (fun w => ZeroKeyAll w.2 ∨ ZeroDep w.2 ∨
          (wins scheme (a • scheme.g₁) w.2.dep.msg.signed w.1 = true ∧
            ¬ZeroKeyAll w.2 ∧ ¬ZeroDep w.2)) fun w hw => ?_).trans ?_
        · by_cases h1 : ZeroKeyAll w.2
          · exact Or.inl h1
          · by_cases h2 : ZeroDep w.2
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨hw, h1, h2⟩)
        · refine (prEvent_or_le _ _ _).trans ?_
          rw [add_assoc]
          exact add_le_add le_rfl (prEvent_or_le _ _ _)
      have h2qD : (qD : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ + (qD : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ =
          ((2 * qD : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ := by
        rw [← add_mul, ← Nat.cast_add, two_mul]
      calc _ ≤ ((2 * qD : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ +
              Pr{let w ← popRun a t}[
                let out := toPopOutcome scheme.g₂ w
                Pop.wins scheme (a • scheme.g₁) out.2.msg.signed out.1 = true] :=
            hsplit.trans (add_le_add ((add_le_add hzk hzd).trans_eq h2qD) hgood)
        _ ≤ _ := by
            rw [add_assoc]
            exact le_add_self
  -- Average the pointwise bound; the term `t = 0` integrates to `1 / |F|`.
  rw [hdep_eq, hpop_eq]
  calc _ ≤ ∫⁻ a, ∫⁻ t, (Pr{let y ← (pure t : ProbComp F)}[y = 0] +
          ((2 * qD : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ +
          Pr{let w ← popRun a t}[
            let out := toPopOutcome scheme.g₂ w
            Pop.wins scheme (a • scheme.g₁) out.2.msg.signed out.1 = true]) ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F] :=
        lintegral_mono fun a => lintegral_mono fun t => hstep a t
    _ = _ := by
      have hinner : ∀ a : F,
          ∫⁻ t, (Pr{let y ← (pure t : ProbComp F)}[y = 0] +
              ((2 * qD : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ +
              Pr{let w ← popRun a t}[
                let out := toPopOutcome scheme.g₂ w
                Pop.wins scheme (a • scheme.g₁) out.2.msg.signed out.1 = true]) ∂𝒟[$ᵗ F] =
            ((2 * qD + 1 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ +
              ∫⁻ t, Pr{let w ← popRun a t}[
                let out := toPopOutcome scheme.g₂ w
                Pop.wins scheme (a • scheme.g₁) out.2.msg.signed out.1 = true] ∂𝒟[$ᵗ F] := by
        intro a
        rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left Measurable.of_discrete,
          ← prEvent_bind_eq_lintegral_of_discrete, bind_pure,
          SampleableType.prEvent_uniformSample_eq_singleton_natCard 0,
          lintegral_const, measure_univ, mul_one]
        congr 1
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      simp_rw [hinner]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, add_comm]

/-- **Unforgeability of BLS aggregates registered by deposits, from co-CDH.**

Assume at most `q >= 1` message and `qD` deposit hash calls, and `2 * qD + 1 <= ringChar F`.

Assume the scheme is sound and every element of `G1` is a multiple of `g1`.

Then the advantage is at most `q * coCdhAdvantage + (q + 4 * qD + 1) / |F|`. -/
theorem forgeAdvantage_le [DecidableEq G₂] (scheme : Scheme G₁ G₂) (hsound : scheme.Sound F)
    (hgen : ∀ x : G₁, ∃ sk : F, x = sk • scheme.g₁) (adversary : Adversary G₁ G₂ M D)
    {q qD : ℕ} (hq0 : 0 < q) (hchar : 2 * qD + 1 ≤ ringChar F)
    (hq : HashCallBound F scheme adversary q qD) :
    forgeAdvantage F scheme adversary ≤
      q * coCdhAdvantage F scheme.g₁ scheme.g₂
        (Pop.reduction (F := F) scheme.g₂ (adversary.toPop F) q) +
        ((q + 4 * qD + 1 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ := by
  have h1 := forgeAdvantage_le_pop scheme hsound hgen adversary hq
  have h2 := Pop.forgeAdvantage_le scheme hsound hgen (adversary.toPop F) hq0 hchar
    (hashCallBound_toPop hq)
  refine h1.trans ((add_le_add h2 le_rfl).trans (le_of_eq ?_))
  rw [add_assoc, ← add_mul, ← Nat.cast_add]
  congr 3
  omega

end EthLib.Cryptography.Bls.Security.Deposit
