module

public import EthLib.Cryptography.Proofs.Bls.Security.DepositReduction
public import EthLib.Cryptography.Proofs.Bls.Security.PopBound

/-!
# Proofs: BLS aggregates registered by deposits are unforgeable, from co-CDH

A deposit-signature forger wins about as often as its proof-of-possession reduction.

Each new scalar is 0 with probability `1 / |F|`; the zero scalars cost at most `(2 * qD + 1) / |F|`.

Combining with the proof-of-possession bound gives a linear bound in the deposit hash calls.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security.Deposit

open OracleComp OracleSpec ENNReal MeasureTheory

variable {F G₁ G₂ M D : Type} [DecidableEq M] [DecidableEq G₁] [DecidableEq D]
  [Field F] [SampleableType F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]

/-! ## Dummy key-table coupling and bad-event bounds -/

/-- The deposit-game state with an unused key table like the proof-of-possession key oracle. -/
private structure DummyState (F G₁ D M : Type) where
  dep : State F G₁ D M
  keyTable : List (G₁ × F)
  keyCalls : ℕ

/-- The initial dummy state after drawing scalar `t` for the honest key `pk`. -/
private def DummyState.withKey (pk : G₁) (t : F) : DummyState F G₁ D M :=
  ⟨State.init, [(pk, t)], 1⟩

/-- One dummy key-table step: keep the table if `x` is present, else draw a uniform scalar. -/
private def dummyKeyStep (x : G₁) (kt : List (G₁ × F)) (kc : ℕ) :
    ProbComp (List (G₁ × F) × ℕ) :=
  match lookup x kt with
  | some _ => pure (kt, kc + 1)
  | none => (fun s => (kt ++ [(x, s)], kc + 1)) <$> ($ᵗ F)

/-- Deposit hash with a side key-table update on every new deposit pair. -/
private def dummyDepHash (g₂ : G₂) (p : G₁ × D) :
    StateT (DummyState F G₁ D M) ProbComp G₂ := fun st =>
  match lookup p st.dep.dep.table with
  | some (_, r) =>
    pure (r • g₂,
      { st with dep := { st.dep with dep :=
          ⟨st.dep.dep.table, st.dep.dep.signed, st.dep.dep.calls + 1⟩ } })
  | none => do
    let kt' ← dummyKeyStep p.1 st.keyTable st.keyCalls
    let r ← $ᵗ F
    return (r • g₂,
      ⟨{ st.dep with dep :=
          ⟨st.dep.dep.table ++ [(p, r)], st.dep.dep.signed, st.dep.dep.calls + 1⟩ },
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
    unfold dummyDepHash depHash hash
    cases lookup p s.dep.dep.table with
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
      unfold depHash hash
      cases hl : lookup p st.dep.dep.table with
      | some qr =>
        rw [hl] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp
      | none =>
        rw [hl] at hz
        simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨_, -, r, hr, rfl⟩ := hz
        simp [Functor.map_map]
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
private def ZeroDep (st : DummyState F G₁ D M) : Prop := ∃ e ∈ st.dep.dep.table, e.2 = 0

/-- Some key in the dummy key table has the scalar 0. -/
private def ZeroKeyAll (st : DummyState F G₁ D M) : Prop := ∃ e ∈ st.keyTable, e.2 = 0

/-- The honest key sits at index 0 with scalar `t`, and every deposit key is in the key table. -/
private def DummyInv (pk : G₁) (t : F) (st : DummyState F G₁ D M) : Prop :=
  lookup pk st.keyTable = some (0, t) ∧
  (∀ e ∈ st.dep.dep.table, ∃ i s, lookup e.1.1 st.keyTable = some (i, s)) ∧
  st.dep.dep.table.length ≤ st.dep.dep.calls ∧
  st.keyTable.length ≤ st.dep.dep.table.length + 1

omit [DecidableEq M] [AddCommGroup G₁] [Module F G₁] in
/-- One deposit hash keeps the invariant and grows each table by at most one entry. -/
private theorem mem_support_dummyDepHash {g₂ : G₂} {p : G₁ × D} {st : DummyState F G₁ D M}
    {w : G₂ × DummyState F G₁ D M} (hw : w ∈ support (dummyDepHash g₂ p st)) :
    (w.2.dep.dep.table = st.dep.dep.table ∧ w.2.keyTable = st.keyTable ∧
      w.2.dep.dep.calls = st.dep.dep.calls + 1) ∨
    (∃ r, w.2.dep.dep.table = st.dep.dep.table ++ [(p, r)] ∧
      w.2.dep.dep.calls = st.dep.dep.calls + 1 ∧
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
    BadOnGrowth (dummyImpl (M := M) (D := D) g₂ a pk) (fun st => st.dep.dep.table.length)
      ZeroDep (Nat.card F : ℝ≥0∞)⁻¹ := by
  have hdep_step : ∀ (p : G₁ × D) (s : DummyState F G₁ D M), ¬ZeroDep s →
      (∀ z ∈ support (dummyDepHash g₂ p s),
        z.2.dep.dep.table.length = s.dep.dep.table.length ∧ ¬ZeroDep z.2) ∨
      ((∀ z ∈ support (dummyDepHash g₂ p s),
        z.2.dep.dep.table.length = s.dep.dep.table.length + 1) ∧
        Pr{let z ← dummyDepHash g₂ p s}[ZeroDep z.2] ≤ (Nat.card F : ℝ≥0∞)⁻¹) := by
    intro p s hs
    cases hlk : lookup p s.dep.dep.table with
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
        exact prEvent_map_append_uniform_zero_le hs (fun _ h => h) _
          (fun z : G₂ × DummyState F G₁ D M => z.2.dep.dep.table) fun _ => rfl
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
    cases hlk : lookup p s.dep.dep.table with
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
          exact prEvent_bind_append_uniform_zero_le hs (fun _ h => h) _
            (fun z : G₂ × DummyState F G₁ D M => z.2.keyTable) fun u z hz => by
              simp only [support_map, Set.mem_image] at hz
              obtain ⟨_, -, rfl⟩ := hz
              rfl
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
  (st.dep.dep.table.map fun e =>
      let s := scalarLookup e.1.1 st.keyTable
      (e.1, (e.2 * s⁻¹, s • g₂)),
    ⟨st.dep.msg, ⟨st.keyTable, [], st.keyCalls⟩⟩)

omit [AddCommGroup G₁] [Module F G₁] in
/-- Before a zero key scalar, one deposit hash step projects to one of the combined oracles. -/
private theorem dominated_dummyDepHash (g₂ : G₂) (a : F) (pk : G₁) (t : F) (p : G₁ × D)
    (st : DummyState F G₁ D M) (hinv : DummyInv pk t st) (hgood : ¬ZeroKeyAll st)
    (Q : G₂ × SimState F G₁ G₂ D M → Prop) :
    Pr{let w ← dummyDepHash g₂ p st}[Q (w.1, projectDummy g₂ w.2) ∧ ¬ZeroKeyAll w.2] ≤
      Pr{let w ← ((popSimImpl g₂ a pk (a • (t • g₂)) (.inr (.inl (.inr p)))).run
        (projectDummy g₂ st))}[Q w] := by
  have hlk_proj : lookup p (projectDummy g₂ st).1 =
      (lookup p st.dep.dep.table).map fun q =>
        let s := scalarLookup p.1 st.keyTable
        (q.1, (q.2 * s⁻¹, s • g₂)) := by
    simpa [projectDummy] using lookup_map_snd
      (fun e : (G₁ × D) × F =>
        let s := scalarLookup e.1.1 st.keyTable
        (e.2 * s⁻¹, s • g₂)) p st.dep.dep.table
  rw [popSimImpl_depHash]
  unfold dummyDepHash simDepHash
  cases hdp : lookup p st.dep.dep.table with
  | some qr =>
    obtain ⟨k, r⟩ := qr
    rw [hdp, Option.map_some] at hlk_proj
    rw [hlk_proj]
    have hmem : (p, r) ∈ st.dep.dep.table := List.mem_of_getElem? (getElem?_of_lookup hdp)
    obtain ⟨i, s, hlk_x⟩ := hinv.2.1 _ hmem
    have hs0 : s ≠ 0 := fun h0 =>
      hgood ⟨(p.1, s), List.mem_of_getElem? (getElem?_of_lookup hlk_x), h0⟩
    have hsc : scalarLookup p.1 st.keyTable = s := by simp [scalarLookup, hlk_x]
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
      have hsc : scalarLookup p.1 st.keyTable = s := by simp [scalarLookup, hkx]
      have hkey : (Pop.impl g₂ a (.inr (.inr p.1))).run (projectDummy g₂ st).2 =
          pure (s • g₂, ⟨st.dep.msg, ⟨st.keyTable, [], st.keyCalls + 1⟩⟩) := by
        change Pop.keyHash g₂ p.1 (projectDummy g₂ st).2 = _
        unfold Pop.keyHash
        rw [hash_of_lookup_some (st := (projectDummy g₂ st).2.key) hkx, map_pure]
        rfl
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
          (fun s => (s • g₂,
            ⟨st.dep.msg, ⟨st.keyTable ++ [(p.1, s)], [], st.keyCalls + 1⟩⟩)) <$> ($ᵗ F) := by
        change Pop.keyHash g₂ p.1 (projectDummy g₂ st).2 = _
        unfold Pop.keyHash
        rw [hash_of_lookup_none (st := (projectDummy g₂ st).2.key) hkx, Functor.map_map]
        rfl
      rw [hkey]
      simp only [bind_map_left, pop_simulateQ_liftM, simulateQ_pure, StateT.run_pure, map_pure]
      let : MeasurableSpace F := ⊤
      rw [prEvent_bind_of_discrete, prEvent_bind_of_discrete]
      refine lintegral_mono fun s => ?_
      simp only [bind_pure_comp]
      by_cases hs0 : s = 0
      · subst hs0
        have hbad : ∀ r : F, ZeroKeyAll (DummyState.mk
            ⟨st.dep.msg, ⟨st.dep.dep.table ++ [(p, r)], st.dep.dep.signed, st.dep.dep.calls + 1⟩⟩
            (st.keyTable ++ [(p.1, 0)]) (st.keyCalls + 1)) := fun _ =>
          ⟨(p.1, 0), by simp, rfl⟩
        simp [hbad]
      · conv_rhs =>
          rw [← SampleableType.prEvent_uniformSample_equiv
            (Equiv.mulRight₀ s⁻¹ (inv_ne_zero hs0))]
        refine prEvent_mono _ _ _ fun r hr => ?_
        have hval : (r * s⁻¹) • (s • g₂) = r • g₂ := by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
        have hsc : scalarLookup p.1 (st.keyTable ++ [(p.1, s)]) = s := by
          simp [scalarLookup, lookup_append_of_none hkx s]
        have hmap_eq : st.dep.dep.table.map (fun e =>
              let s' := scalarLookup e.1.1 (st.keyTable ++ [(p.1, s)])
              (e.1, (e.2 * s'⁻¹, s' • g₂))) =
            st.dep.dep.table.map (fun e =>
              let s' := scalarLookup e.1.1 st.keyTable
              (e.1, (e.2 * s'⁻¹, s' • g₂))) := by
          refine List.map_congr_left fun e he => ?_
          obtain ⟨i', s', hlk'⟩ := hinv.2.1 e he
          have hlk'' := lookup_append_of_some [(p.1, s)] hlk'
          simp [scalarLookup, hlk', hlk'']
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
    have hsc : scalarLookup pk st.keyTable = t := by simp [scalarLookup, hinv.1]
    have hlk_proj : lookup (pk, d) (projectDummy g₂ st).1 =
        (lookup (pk, d) st.dep.dep.table).map fun q => (q.1, (q.2 * t⁻¹, t • g₂)) := by
      simpa [projectDummy, hsc] using lookup_map_snd
        (fun e : (G₁ × D) × F =>
          let s := scalarLookup e.1.1 st.keyTable
          (e.2 * s⁻¹, s • g₂)) (pk, d) st.dep.dep.table
    rw [popSimImpl_depSign]
    change Pr{let w ← (fun z => (a • z.1, z.2)) <$> dummyDepHash g₂ (pk, d) st}[_] ≤ _
    rw [prEvent_map]
    unfold dummyDepHash simDepHash
    cases hdp : lookup (pk, d) st.dep.dep.table with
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
          pure (t • g₂, ⟨st.dep.msg, ⟨st.keyTable, [], st.keyCalls + 1⟩⟩) := by
        change Pop.keyHash g₂ pk (projectDummy g₂ st).2 = _
        unfold Pop.keyHash
        rw [hash_of_lookup_some (st := (projectDummy g₂ st).2.key) hinv.1, map_pure]
        rfl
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
      ⟨by simp [DummyState.withKey, lookup],
        by simp [DummyState.withKey, State.init, Security.State.init],
        by simp [DummyState.withKey, State.init, Security.State.init],
        by simp [DummyState.withKey, State.init, Security.State.init]⟩ w hw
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
    have hmem_dp : ((k₁.1, k₁.2.1), r) ∈ st.dep.dep.table :=
      List.mem_of_getElem? (getElem?_of_lookup hdp)
    obtain ⟨i, s, hkx⟩ := hinv.2.1 _ hmem_dp
    have hs0 : s ≠ 0 := fun h0 =>
      hzk ⟨(k₁.1, s), List.mem_of_getElem? (getElem?_of_lookup hkx), h0⟩
    have hr0 : r ≠ 0 := fun h0 => hzd ⟨((k₁.1, k₁.2.1), r), hmem_dp, h0⟩
    have hsc_dummy : scalarLookup k₁.1 st.keyTable = s := by simp [scalarLookup, hkx]
    have hsc_pop : scalarLookup k₁.1 (projectDummy scheme.g₂ st).2.key.table = s := by
      simp [scalarLookup, projectDummy, hkx]
    have hlk_cache : lookup (k₁.1, k₁.2.1) (projectDummy scheme.g₂ st).1 =
        some (j, (r * s⁻¹, s • scheme.g₂)) := by
      have := lookup_map_snd
        (fun e : (G₁ × D) × F =>
          let s' := scalarLookup e.1.1 st.keyTable
          (e.2 * s'⁻¹, s' • scheme.g₂)) (k₁.1, k₁.2.1) st.dep.dep.table
      simpa [projectDummy, hdp, hsc_dummy] using this
    have hisDh : scheme.isDh k₁.1 (r • scheme.g₂) k₁.2.2 = true := by
      have hmem_zip : (k₁, scalarLookup (k₁.1, k₁.2.1) st.dep.dep.table • scheme.g₂) ∈
          keys.zip hs := by
        rw [hhs, ← List.map_prod_left_eq_zip]
        exact List.mem_map_of_mem hk_mem
      have hd := hdeps _ hmem_zip
      simpa [scalarLookup, hdp] using hd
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
    · have hcalls : ∀ w ∈ support (dummyRun a t), w.2.dep.dep.calls ≤ qD := by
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
        ⟨by simp [DummyState.withKey, lookup],
          by simp [DummyState.withKey, State.init, Security.State.init],
          by simp [DummyState.withKey, State.init, Security.State.init],
          by simp [DummyState.withKey, State.init, Security.State.init]⟩
      have hinv_all : ∀ w ∈ support (dummyRun a t), DummyInv (a • scheme.g₁) t w.2 :=
        simulateQ_run_preservesInv _ _ (dummyImpl_preservesInv scheme.g₂ a (a • scheme.g₁) t) _ _
          hinv0
      have hzd : Pr{let w ← dummyRun a t}[ZeroDep w.2] ≤
          (qD : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ := by
        have h := (badOnGrowth_zeroDep (M := M) (D := D) scheme.g₂ a (a • scheme.g₁)).prEvent_bad_le
          (run adversary (a • scheme.g₁)) (DummyState.withKey (a • scheme.g₁) t)
          (fun ⟨_, h, _⟩ => List.not_mem_nil h)
          (n := qD) (fun w hw => (hinv_all w hw).2.2.1.trans (hcalls w hw))
        simpa [dummyRun, DummyState.withKey, State.init, Security.State.init] using h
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
