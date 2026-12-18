module

public import EthLib.Cryptography.Proofs.BadOnGrowth
public import EthLib.Cryptography.Proofs.Bls.Security.PopGame
public import EthLib.Cryptography.Proofs.Bls.Security.PopReduction

/-!
# Proofs: a key hash scalar of the aggregate game is rarely zero

A key whose hash has the scalar 0 hashes to 0, so its proof 0 verifies for any secret.

The reduction for aggregates needs every key other than the honest one to have a nonzero scalar.

The module also bounds the message table, and the hash calls of a run after the honest key hash.

It also bounds the chance that appending a uniform scalar creates a zero entry.
-/

@[expose] public section

namespace EthLib.Cryptography.Bls.Security

open OracleComp OracleSpec ENNReal

/-- Appending a uniform scalar hits a zero-only predicate with probability at most `1 / |F|`. -/
theorem prEvent_bind_append_uniform_zero_le {α F β : Type} [Zero F] [SampleableType F]
    {table : List (α × F)} {P : α × F → Prop}
    (hno : ¬∃ e ∈ table, P e) {x : α} (hP : ∀ u, P (x, u) → u = 0)
    (k : F → ProbComp β) (getTable : β → List (α × F))
    (hk : ∀ u, ∀ z ∈ support (k u), getTable z = table ++ [(x, u)]) :
    Pr{let z ← ($ᵗ F : ProbComp F) >>= k}[∃ e ∈ getTable z, P e] ≤
      (Nat.card F : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace F := ⊤
  have hsub : Pr{let z ← ($ᵗ F : ProbComp F) >>= k}[∃ e ∈ getTable z, P e] ≤
      Pr{let u ← ($ᵗ F : ProbComp F)}[u = 0] := by
    rw [prEvent_bind_eq_lintegral_of_discrete]
    conv_rhs => rw [← bind_pure ($ᵗ F : ProbComp F), prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_mono fun u => ?_
    by_cases hu : u = 0
    · subst hu
      classical
      rw [prEvent_pure]
      simp [prEvent_le_one]
    · have hfalse : ∀ z ∈ support (k u), ¬∃ e ∈ getTable z, P e := by
        intro z hz ⟨e, he, hpe⟩
        rw [hk u z hz] at he
        rcases List.mem_append.1 he with he | he
        · exact hno ⟨e, he, hpe⟩
        · rw [List.mem_singleton.1 he] at hpe
          exact hu (hP u hpe)
      have hzero : Pr{let z ← k u}[∃ e ∈ getTable z, P e] ≤ Pr{let z ← k u}[False] :=
        prEvent_mono_of_support _ _ _ fun z hz he => hfalse z hz he
      exact hzero.trans (by simp)
  exact hsub.trans (SampleableType.prEvent_uniformSample_eq_singleton_natCard 0).le

/-- The same bound when the appended entry is a pure function of the uniform scalar. -/
theorem prEvent_map_append_uniform_zero_le {α F β : Type} [Zero F] [SampleableType F]
    {table : List (α × F)} {P : α × F → Prop}
    (hno : ¬∃ e ∈ table, P e) {x : α} (hP : ∀ u, P (x, u) → u = 0)
    (f : F → β) (getTable : β → List (α × F))
    (hf : ∀ u, getTable (f u) = table ++ [(x, u)]) :
    Pr{let z ← f <$> ($ᵗ F : ProbComp F)}[∃ e ∈ getTable z, P e] ≤
      (Nat.card F : ℝ≥0∞)⁻¹ := by
  have heq : f <$> ($ᵗ F : ProbComp F) = ($ᵗ F : ProbComp F) >>= fun u => pure (f u) :=
    (bind_pure_comp f ($ᵗ F : ProbComp F)).symm
  rw [heq]
  exact prEvent_bind_append_uniform_zero_le hno hP (fun u => pure (f u)) getTable fun u z hz => by
    simp only [support_pure, Set.mem_singleton_iff] at hz
    rw [hz, hf u]

end EthLib.Cryptography.Bls.Security

namespace EthLib.Cryptography.Bls.Security.Pop

open OracleComp OracleSpec ENNReal

section CommRingScalars

variable {F G₁ G₂ M : Type} [DecidableEq M] [DecidableEq G₁] [CommRing F] [SampleableType F]
  [AddCommGroup G₂] [Module F G₂]

/-- Some key other than `pk` hashes with the scalar 0. -/
def ZeroKey (pk : G₁) (st : State F G₁ M) : Prop := ∃ e ∈ st.key.table, e.1 ≠ pk ∧ e.2 = 0

omit [DecidableEq M] in
/-- The hash of the honest key, from the empty state, draws its scalar `t` into the key table. -/
theorem keyHash_run_init (g₂ : G₂) (pk : G₁) :
    (keyHash (M := M) g₂ pk).run State.init =
      (fun t : F => (t • g₂, State.withKey pk t)) <$> ($ᵗ F) := by
  simp [StateT.run, keyHash, hash, State.init, State.withKey, Security.State.init, lookup,
    Functor.map_map]

variable [AddCommGroup G₁] [Module F G₁] in
/-- The forger's advantage averages a win over the secret `a` and the honest key scalar `t`.

The run starts after the honest key hash, which draws `t`. -/
theorem forgeAdvantage_eq_lintegral (scheme : Scheme G₁ G₂) (adversary : Adversary G₁ G₂ M) :
    letI : MeasurableSpace F := ⊤
    forgeAdvantage F scheme adversary = ∫⁻ a, ∫⁻ t,
      Pr{let p ← (simulateQ (impl scheme.g₂ a)
        (run adversary (a • scheme.g₁) (a • (t • scheme.g₂)))).run
          (State.withKey (a • scheme.g₁) t)}[
        wins scheme (a • scheme.g₁) p.2.msg.signed p.1 = true] ∂𝒟[$ᵗ F] ∂𝒟[$ᵗ F] := by
  let : MeasurableSpace F := ⊤
  unfold forgeAdvantage experiment
  rw [prEvent_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_congr fun a => ?_
  dsimp only
  rw [StateT.run_bind, keyHash_run_init, bind_map_left, bind_assoc,
    prEvent_bind_eq_lintegral_of_discrete]
  refine MeasureTheory.lintegral_congr fun t => ?_
  change Pr{let z ← ((simulateQ (impl scheme.g₂ a)
        (run adversary (a • scheme.g₁) (a • (t • scheme.g₂)))).run
          (State.withKey (a • scheme.g₁) t) >>= fun x =>
            pure (wins scheme (a • scheme.g₁) x.2.msg.signed x.1, x.2))}[z.1 = true] = _
  rw [bind_pure_comp, prEvent_map]

/-- A query other than the hash of a new key keeps the key table, and does not lower the calls. -/
theorem keyTable_eq_of_mem_support_impl {g₂ : G₂} {a : F} {t : (Spec M G₁ G₂).Domain}
    {st : State F G₁ M} {z : (Spec M G₁ G₂).Range t × State F G₁ M}
    (hz : z ∈ support ((impl g₂ a t).run st))
    (ht : ∀ x, t = .inr (.inr x) → lookup x st.key.table ≠ none) :
    z.2.key.table = st.key.table ∧ st.key.calls ≤ z.2.key.calls := by
  rcases t with n | (m | m) | x
  · change z ∈ support ((·, st) <$> _) at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact ⟨rfl, le_rfl⟩
  · change z ∈ support ((fun w => _) <$> hash g₂ m st.msg) at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact ⟨rfl, le_rfl⟩
  · change z ∈ support ((fun w => _) <$> ((fun w => _) <$> hash g₂ m st.msg)) at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨_, ⟨w, -, rfl⟩, rfl⟩ := hz
    exact ⟨rfl, le_rfl⟩
  · obtain ⟨⟨k, s⟩, hl⟩ := Option.ne_none_iff_exists'.mp (ht x rfl)
    change z ∈ support (keyHash g₂ x st) at hz
    rw [keyHash_of_lookup_some hl] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, Nat.le_succ _⟩

/-- A step keeps the key table and does not lower the key calls, or adds one entry and one call. -/
theorem keyTable_grows_of_mem_support_impl {g₂ : G₂} {a : F} {t : (Spec M G₁ G₂).Domain}
    {st : State F G₁ M} {z : (Spec M G₁ G₂).Range t × State F G₁ M}
    (hz : z ∈ support ((impl g₂ a t).run st)) :
    (z.2.key.table = st.key.table ∧ st.key.calls ≤ z.2.key.calls) ∨
      (∃ e, z.2.key.table = st.key.table ++ [e] ∧ z.2.key.calls = st.key.calls + 1) := by
  by_cases hnew : ∃ x, t = .inr (.inr x) ∧ lookup x st.key.table = none
  · obtain ⟨x, rfl, hl⟩ := hnew
    change z ∈ support (keyHash g₂ x st) at hz
    rw [keyHash_of_lookup_none hl] at hz
    simp only [support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact Or.inr ⟨(x, u), rfl, rfl⟩
  · exact Or.inl (keyTable_eq_of_mem_support_impl hz fun x hx hl => hnew ⟨x, hx, hl⟩)

/-- The key table never has more entries than there were key hash calls. -/
theorem impl_preservesInv_keyLength (g₂ : G₂) (a : F) :
    QueryImpl.PreservesInv (impl (M := M) (G₁ := G₁) g₂ a)
      fun st => st.key.table.length ≤ st.key.calls := by
  intro t st hst z hz
  rcases keyTable_grows_of_mem_support_impl hz with ⟨h₁, h₂⟩ | ⟨e, h₁, h₂⟩
  · rw [h₁]
    omega
  · rw [h₁, List.length_append, h₂, List.length_singleton]
    omega

/-- Only a new key changes the key table, and its scalar is 0 with probability `1 / |F|`. -/
theorem badOnGrowth_impl (g₂ : G₂) (a : F) (pk : G₁) :
    BadOnGrowth (impl (M := M) g₂ a) (fun st => st.key.table.length) (ZeroKey pk)
      (Nat.card F : ℝ≥0∞)⁻¹ := by
  refine ⟨fun t s z hz => ?_, fun t s hs => ?_⟩
  · rcases keyTable_grows_of_mem_support_impl hz with ⟨h₁, -⟩ | ⟨e, h₁, -⟩
    · rw [h₁]
    · simp [h₁]
  · by_cases hnew : ∃ x, t = .inr (.inr x) ∧ lookup x s.key.table = none
    · obtain ⟨x, rfl, hl⟩ := hnew
      right
      have he : (impl (M := M) g₂ a (.inr (.inr x))).run s = (fun u : F => (u • g₂,
          { s with key :=
            { s.key with table := s.key.table ++ [(x, u)], calls := s.key.calls + 1 } })) <$>
            ($ᵗ F) :=
        keyHash_of_lookup_none hl
      rw [he]
      refine ⟨fun z hz => ?_, ?_⟩
      · simp only [support_map, Set.mem_image] at hz
        obtain ⟨_, -, rfl⟩ := hz
        simp
      -- Each new key gets a fresh uniform scalar, which is 0 with probability `1 / |F|`.
      · exact prEvent_map_append_uniform_zero_le hs (fun _ h => h.2) _
          (fun z : G₂ × State F G₁ M => z.2.key.table) fun _ => rfl
    · left
      intro z hz
      have h := (keyTable_eq_of_mem_support_impl hz fun x hx hl => hnew ⟨x, hx, hl⟩).1
      exact ⟨by rw [h], by unfold ZeroKey; rw [h]; exact hs⟩

end CommRingScalars

section FieldScalars

variable {F G₁ G₂ M : Type} [DecidableEq M] [DecidableEq G₁] [Field F] [SampleableType F]
  [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]

omit [AddCommGroup G₁] [Module F G₁] in
/-- The message table never has more entries than there were message hash calls. -/
theorem impl_preservesInv_msgLength (g₂ : G₂) (a : F) :
    QueryImpl.PreservesInv (impl (M := M) (G₁ := G₁) g₂ a)
      fun st => st.msg.table.length ≤ st.msg.calls := by
  intro t st hst x hx
  rcases t with n | (m | m) | y
  · change x ∈ support ((·, st) <$> _) at hx
    simp only [support_map, Set.mem_image] at hx
    obtain ⟨_, -, rfl⟩ := hx
    exact hst
  · change x ∈ support ((fun w => _) <$> hash g₂ m st.msg) at hx
    simp only [support_map, Set.mem_image] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Security.impl_preservesInv_length g₂ a (.inr (.inl m)) st.msg hst w hw
  · change x ∈ support ((fun w => _) <$> ((fun w => _) <$> hash g₂ m st.msg)) at hx
    simp only [support_map, Set.mem_image] at hx
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hx
    exact Security.impl_preservesInv_length g₂ a (.inr (.inl m)) st.msg hst w hw
  · change x ∈ support (keyHash g₂ y st) at hx
    rw [(Pop.mem_support_keyHash hx).2.2.1]
    exact hst

/-- A run after the honest key hash stays within the bounds on hash calls. -/
theorem HashCallBound.calls_le_of_mem_support
    -- A scheme, an adversary, and the bounds `q` and `qK` on hash calls.
    {scheme : Scheme G₁ G₂}
    {adversary : Adversary G₁ G₂ M} {q qK : ℕ}
    -- Every run of the game makes at most `q` message and `qK` key hash calls.
    (hq : HashCallBound F scheme adversary q qK)
    -- A secret key `a`, the scalar `t` of the honest key hash, and an outcome `p`.
    {a t : F}
    {p : _ × State F G₁ M}
    -- The outcome is possible for the run on the key `a • g1` and its proof `a • (t • g2)`.
    (hp : p ∈ support ((simulateQ (impl scheme.g₂ a)
      (run adversary (a • scheme.g₁) (a • (t • scheme.g₂)))).run
        -- The run starts from the state after the honest key hash with scalar `t`.
        (State.withKey (a • scheme.g₁) t))) :
    -- The outcome makes at most `q` message hash calls.
    p.2.msg.calls ≤ q ∧
      -- It makes at most `qK` key hash calls.
      p.2.key.calls ≤ qK := by
  -- Its outputs are outputs of the game, whose runs make at most `q` and `qK` calls.
  refine hq (wins scheme (a • scheme.g₁) p.2.msg.signed p.1, p.2) ?_
  unfold experiment
  rw [mem_support_bind_iff]
  refine ⟨a, by simp, ?_⟩
  rw [mem_support_bind_iff]
  refine ⟨p, ?_, by simp⟩
  rw [StateT.run_bind, keyHash_run_init, bind_map_left, mem_support_bind_iff]
  exact ⟨t, by simp, hp⟩

/-- **A key other than the honest one has the scalar 0 with probability at most `(qK - 1) / |F|`.**

This holds in a game within `qK` key hash calls.

It holds for the run after the honest key hash, for every secret `a` and honest scalar `t`. -/
theorem prEvent_zeroKey_le (scheme : Scheme G₁ G₂) (adversary : Adversary G₁ G₂ M) {q qK : ℕ}
    (hq : HashCallBound F scheme adversary q qK) (a t : F) :
    Pr{let w ← (simulateQ (impl scheme.g₂ a)
        (run adversary (a • scheme.g₁) (a • (t • scheme.g₂)))).run
          (State.withKey (a • scheme.g₁) t)}[ZeroKey (a • scheme.g₁) w.2] ≤
      ((qK - 1 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ := by
  -- In a game within `qK` key hash calls, the key table has at most `qK` entries.
  have hsz : ∀ z ∈ support ((simulateQ (impl scheme.g₂ a)
      (run adversary (a • scheme.g₁) (a • (t • scheme.g₂)))).run
        (State.withKey (a • scheme.g₁) t)), z.2.key.table.length ≤ qK := by
    intro z hz
    exact (simulateQ_run_preservesInv _ _ (impl_preservesInv_keyLength scheme.g₂ a) _ _
      (by simp [State.withKey]) z hz).trans (hq.calls_le_of_mem_support hz).2
  -- The bound is the union bound over the new entries of a table, proved for any stateful oracle.
  --
  -- The honest key is the first entry of the key table.
  --
  -- So some other key gets the scalar 0 with probability at most `(qK - 1) / |F|`.
  have h := (badOnGrowth_impl (M := M) scheme.g₂ a (a • scheme.g₁)).prEvent_bad_le _
    (State.withKey (a • scheme.g₁) t) (fun ⟨e, he, hne, _⟩ => hne (by
      simp only [State.withKey, List.mem_singleton] at he
      rw [he])) hsz
  simpa [State.withKey] using h

end FieldScalars

end EthLib.Cryptography.Bls.Security.Pop
