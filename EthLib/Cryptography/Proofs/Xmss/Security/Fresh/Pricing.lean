module

public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Potentials
public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Classify
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Fresh leanXMSS proof: pricing probes and hits

L10 (`prEvent_bad_le`): `bad` costs `1/N` per probe. L11 (`prEvent_hit_le`): `Hit` costs `1/N` per
cold target query.

Both are first-moment bounds. L11 is VCVio's `expected_credit_of_increments` on `G2`'s handler at
each table: a cold target query draws a fresh answer, which hits its target with probability
`1/N`. L10 runs through `G3`: L5 (`G2_eq_G3`) turns `bad` into V2's flag, V2
(`prEvent_annotated_flag_le`) bounds the flag by the expected charge, and the charge is at most
the probes over `N`, because a hidden cell is charged once, by the payloads recorded at it.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Fresh

/-! ## Expectations -/

/-- The expectation after a bind is the average of the expectations. -/
theorem expect_bind {α β : Type} (mx : ProbComp α) (my : α → ProbComp β) (f : β → ℝ≥0∞) :
    expect (mx >>= my) f = ∑' x, Pr{let u ← mx}[u = x] * expect (my x) f :=
  tsum_prEvent_bind_mul mx my f

/-- The expectation of a map is the expectation of the composed observation. -/
theorem expect_map {α β : Type} (mx : ProbComp α) (h : α → β) (f : β → ℝ≥0∞) :
    expect (h <$> mx) f = expect mx (f ∘ h) :=
  tsum_prEvent_map_mul mx h f

/-- Two computations with the same law have the same expectations. -/
theorem expect_congr {α : Type} {mx my : ProbComp α}
    (h : ∀ z, Pr{let u ← mx}[u = z] = Pr{let u ← my}[u = z]) (f : α → ℝ≥0∞) :
    expect mx f = expect my f :=
  tsum_congr fun z => by rw [h z]

/-- A constant factor leaves the expectation. -/
theorem expect_mul_const {α : Type} (mx : ProbComp α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    expect mx (fun z => f z * c) = expect mx f * c := by
  unfold expect
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun z => (mul_assoc _ _ _).symm

/-- `G2`'s outcomes are a uniform table and the run at it. -/
theorem prEvent_G2 (A : Adversary) (P : Outcome → Prop) :
    Pr{let z ← G2 A}[P z] = ∑' g, Pr{let u ← $ᵗ Table}[u = g] * Pr{let z ← run2 A g}[P (g, z)] := by
  unfold G2
  rw [prEvent_bind_eq_tsum]
  refine tsum_congr fun g => congrArg _ ?_
  simp only [prEvent_norm]

/-- An expectation over `G2` averages the expectations of the runs over the tables. -/
theorem expect_G2 (A : Adversary) (f : Outcome → ℝ≥0∞) :
    expect (G2 A) f = ∑' g, Pr{let u ← $ᵗ Table}[u = g] * expect (run2 A g) fun z => f (g, z) := by
  unfold G2
  rw [expect_bind]
  refine tsum_congr fun g => congrArg _ ?_
  rw [bind_pure_comp, expect_map]
  rfl

/-- A uniform answer truncates to a given digest with probability `1/N`. -/
theorem prEvent_truncateHash_eq (v : Digest) :
    Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[truncateHash u = v] = digestCount⁻¹ := by
  rw [← prEvent_map ($ᵗ HashOutput) truncateHash (· = v),
    EvalDistEq.prEvent_eq EthLib.Cryptography.HashSig.evalDist_truncate_uniformHashOutput,
    SampleableType.prEvent_uniformSample]
  rw [Finset.filter_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.card_singleton, Fintype.card_bitVec, Nat.cast_one, one_div, digestCount,
    show digestBits = 128 from rfl]

/-! ## L11: hits -/

/-- A step of `G2`'s run state at a cold hash input either keeps the cache or draws a fresh
answer and writes it at the input. -/
theorem hashStep_table_cold (g : Table) (x : HashInput) (s : RunState) (hc : s.cache x = none) :
    (∀ z ∈ support (simulateQ (tableAnswer g) ((hashStep true true x).run s)),
        z.2.cache = s.cache) ∨
    ∃ F : HashOutput → RunState,
      simulateQ (tableAnswer g) ((hashStep true true x).run s) =
        (fun u => (u, F u)) <$> ($ᵗ HashOutput) ∧ ∀ u, (F u).cache = s.cache.cacheQuery x u := by
  rcases hp : (chainSlot (g (.inr .parameter)) x).filter (fun hv => s.hidden hv.1) with
    _ | ⟨h, v⟩
  · rw [hashStep_table_free g true true x s hc hp]
    rcases hkx : keygenCache g x with _ | w
    · exact Or.inr ⟨_, rfl, fun _ => rfl⟩
    · left
      intro z hz
      rw [mem_support_pure_iff] at hz
      subst hz
      rfl
  · rw [hashStep_table_probe g true true x s hc hp]
    simp only [Bool.true_or, ↓reduceIte]
    exact Or.inr ⟨_, rfl, fun _ => rfl⟩

/-- A ghost update that changes neither the hit flag nor the count of cold target queries. -/
def GhostIdle (gh gh' : Ghost) : Prop := gh'.hit = gh.hit ∧ gh'.targetQueries = gh.targetQueries

/-- A hash step that leaves the cache at its input leaves the ghost record idle. -/
theorem ghostUpdate_hash_idle (g : Table) (x : HashInput) (s s' : RunState) (u : HashOutput)
    (gh : Ghost) (h : s'.cache x = s.cache x) :
    GhostIdle gh (ghostUpdate g (.inl (.inr x)) s u s' gh) := by
  simp only [ghostUpdate]
  split
  · rename_i hw
    exact absurd (h ▸ hw.2) (by rw [hw.1]; simp)
  · exact ⟨rfl, rfl⟩

/-- A fresh answer written at a cold input with a target counts the query and tests the hit. -/
theorem ghostUpdate_hash_target (g : Table) (x : HashInput) (s s' : RunState) (u : HashOutput)
    (gh : Ghost) (hc : s.cache x = none) (hw : s'.cache x = some u) {v : Digest}
    (ht : targetAt g s x = some v) :
    ghostUpdate g (.inl (.inr x)) s u s' gh = { gh with
      targetQueries := gh.targetQueries + 1
      hit := gh.hit || decide (truncateHash u = v) } := by
  simp only [ghostUpdate, hc, hw, ht, and_self, ↓reduceIte]

/-- A hash step at an input without a target leaves the ghost record. -/
theorem ghostUpdate_hash_untargeted (g : Table) (x : HashInput) (s s' : RunState)
    (u : HashOutput) (gh : Ghost) (ht : targetAt g s x = none) :
    ghostUpdate g (.inl (.inr x)) s u s' gh = gh := by
  simp only [ghostUpdate, ht]
  split <;> rfl

/-- No step lowers the count of cold target queries. -/
theorem ghostUpdate_targetQueries_le (g : Table) (t : (OracleWorld + SigningSpec).Domain)
    (s : RunState) (u : (OracleWorld + SigningSpec).Range t) (s' : RunState) (gh : Ghost) :
    gh.targetQueries ≤ (ghostUpdate g t s u s' gh).targetQueries := by
  rcases t with (n | x) | req
  · exact le_rfl
  · simp only [ghostUpdate]
    split
    · split
      · exact Nat.le_succ _
      · exact le_rfl
    · exact le_rfl
  · simp only [ghostUpdate]
    split <;> exact le_rfl

/-- The count of cold target queries, in units of `1/N`. -/
noncomputable def hitCredit (s : RunState × Ghost) : ℝ≥0∞ :=
  (s.2.targetQueries : ℝ≥0∞) * digestCount⁻¹

/-- One step of `G2` at a table, from a state without a hit: the hit flag is set with probability
at most the step's increase of `hitCredit`. -/
theorem impl2_hit_step (g : Table) (t : (OracleWorld + SigningSpec).Domain) (s : RunState × Ghost)
    (hs : ¬s.2.hit = true) :
    ∃ w, Pr{let z ← (impl2 g t).run s}[z.2.2.hit = true] ≤ w ∧
      ∀ z ∈ support ((impl2 g t).run s), w + hitCredit s ≤ hitCredit z.2 := by
  obtain ⟨rs, gh⟩ := s
  have hmem : ∀ z ∈ support ((impl2 g t).run (rs, gh)),
      (z.1, z.2.1) ∈ support ((implAt true g t).run rs) ∧
        z.2.2 = ghostUpdate g t rs z.1 z.2.1 gh := fun z hz =>
    (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz
  -- A step that leaves both ghost fields is priced at zero.
  have idle (h : ∀ z ∈ support ((impl2 g t).run (rs, gh)), GhostIdle gh z.2.2) : ∃ w,
      Pr{let z ← (impl2 g t).run (rs, gh)}[z.2.2.hit = true] ≤ w ∧
        ∀ z ∈ support ((impl2 g t).run (rs, gh)), w + hitCredit (rs, gh) ≤ hitCredit z.2 := by
    refine ⟨0, (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_).le, fun z hz => ?_⟩
    · rw [(h z hz).1]
      exact hs
    · simp [hitCredit, (h z hz).2]
  rcases t with (n | x) | req
  · refine idle fun z hz => ?_
    rw [(hmem z hz).2]
    exact ⟨rfl, rfl⟩
  · have hrun : (implAt true g (.inl (.inr x))).run rs =
        simulateQ (tableAnswer g) ((hashStep true true x).run rs) := rfl
    rcases hc : rs.cache x with _ | u0
    · rcases hashStep_table_cold g x rs hc with keep | ⟨F, hF, hFc⟩
      · refine idle fun z hz => ?_
        obtain ⟨h1, h2⟩ := hmem z hz
        rw [hrun] at h1
        rw [h2]
        exact ghostUpdate_hash_idle g x rs z.2.1 z.1 gh (by rw [keep _ h1])
      · -- A fresh answer written at the input: priced by its target, if any.
        have hw : ∀ u, (F u).cache x = some u := fun u => by
          rw [hFc]
          exact QueryCache.cacheQuery_self _ _ _
        have hrun2 : (impl2 g (.inl (.inr x))).run (rs, gh) =
            (fun u => (u, F u, ghostUpdate g (.inl (.inr x)) rs u (F u) gh)) <$>
              ($ᵗ HashOutput) := by
          simp only [impl2, QueryImpl.extendState_apply]
          erw [hrun, hF]
          simp [map_eq_bind_pure_comp]
        rcases ht : targetAt g rs x with _ | v
        · refine idle fun z hz => ?_
          rw [hrun2] at hz
          simp only [support_map, support_uniformSample, Set.image_univ, Set.mem_range] at hz
          obtain ⟨u, rfl⟩ := hz
          rw [ghostUpdate_hash_untargeted g x rs _ u gh ht]
          exact ⟨rfl, rfl⟩
        · refine ⟨digestCount⁻¹, ?_, fun z hz => ?_⟩
          · rw [hrun2]
            simp only [ghostUpdate_hash_target g x rs _ _ gh hc (hw _) ht, prEvent_norm]
            have hf : gh.hit = false := by simpa using hs
            simp only [hf, Bool.false_or, decide_eq_true_eq]
            exact (prEvent_truncateHash_eq v).le
          · rw [hrun2] at hz
            simp only [support_map, support_uniformSample, Set.image_univ, Set.mem_range] at hz
            obtain ⟨u, rfl⟩ := hz
            simp only [hitCredit, ghostUpdate_hash_target g x rs _ _ gh hc (hw u) ht, Nat.cast_add,
              Nat.cast_one, add_mul, one_mul]
            rw [add_comm]
    · refine idle fun z hz => ?_
      obtain ⟨h1, h2⟩ := hmem z hz
      rw [hrun, hashStep_table_warm g true true x rs hc, mem_support_pure_iff] at h1
      rw [h2]
      refine ghostUpdate_hash_idle g x rs z.2.1 z.1 gh ?_
      rw [(Prod.mk.inj h1).2]
      split <;> rfl
  · refine idle fun z hz => ?_
    rw [(hmem z hz).2]
    obtain ⟨h1, -⟩ := ghostUpdate_sign g req rs z.2.1 z.1 gh
    refine ⟨h1, ?_⟩
    simp only [ghostUpdate]
    split <;> rfl

/-- L11 at a table: `Hit` costs `1/N` per cold target query. -/
theorem run2_hit_le (A : Adversary) (g : Table) :
    Pr{let z ← run2 A g}[z.2.2.hit = true] ≤
      expect (run2 A g) (fun z => (z.2.2.targetQueries : ℝ≥0∞)) * digestCount⁻¹ := by
  classical
  have credit := expected_credit_of_increments (impl2 g) (fun s => s.2.hit = true) hitCredit
    (fun t s z hz => by
      simp only [hitCredit]
      rw [((QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz).2]
      gcongr
      exact ghostUpdate_targetQueries_le g t _ _ _ _)
    (impl2_hit_step g) (advPrime A (publicKeyOfRest g.rest)) (RunState.init, Ghost.init)
  have hP := prEvent_le_expected_of_credit (run2 A g) (fun z => z.2.2.hit = true)
    (fun z => hitCredit z.2) (le_trans (by simp [hitCredit, Ghost.init]) credit)
  rw [← expect_mul_const]
  exact hP

/-- L11: `Hit` costs one `1/N` per cold target query. -/
theorem prEvent_hit_le (A : Adversary) :
    Pr{let z ← G2 A}[Run.hit z.2] ≤
      expect (G2 A) (fun z => (z.2.2.2.targetQueries : ℝ≥0∞)) / digestCount := by
  rw [prEvent_G2, expect_G2, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun g => ?_
  rw [mul_assoc]
  gcongr
  exact run2_hit_le A g

/-! ## L10: probes

`G3`'s charge is at most the probes over `N`. A hidden cell is charged once, at its first read, by
its annotation, which is the payloads recorded at it so far; every step of `G3` reads hidden cells
only with the records of its pre-state, and a record grows by one payload per probe. -/

/-- The payloads recorded at the hidden cells that V2's cache holds. -/
noncomputable def cachedRecords (Y : HidDom → Finset Digest) (c : PlainHid.QueryCache) : ℕ :=
  ∑ h, if (c h).isSome then (Y h).card else 0

/-- The number of recorded payloads. -/
noncomputable def recordCount (Y : HidDom → Finset Digest) : ℕ := ∑ h, (Y h).card

/-- V2's charge is at most the payloads recorded at the cached hidden cells, over `N`. -/
def PaidInv (Y : HidDom → Finset Digest) (q : AnnState) : Prop :=
  q.2.2 ≤ (cachedRecords Y q.1 : ℝ≥0∞) * digestCount⁻¹

/-- Caching a hidden cell adds its records to `cachedRecords`. -/
theorem cachedRecords_cacheQuery (Y : HidDom → Finset Digest) (c : PlainHid.QueryCache)
    (h : HidDom) (u : Digest) (hc : c h = none) :
    cachedRecords Y (c.cacheQuery h u) = cachedRecords Y c + (Y h).card := by
  unfold cachedRecords
  have hk : ∀ k, (if ((c.cacheQuery h u) k).isSome then (Y k).card else 0) =
      (if (c k).isSome then (Y k).card else 0) + if k = h then (Y h).card else 0 := by
    intro k
    by_cases e : k = h
    · subst e
      simp [QueryCache.cacheQuery_self, hc]
    · simp [e]
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib]
  simp

/-- The records at cached cells are among all records. -/
theorem cachedRecords_le_recordCount (Y : HidDom → Finset Digest) (c : PlainHid.QueryCache) :
    cachedRecords Y c ≤ recordCount Y :=
  Finset.sum_le_sum fun h _ => by split <;> simp

/-- `cachedRecords` grows with the records. -/
theorem cachedRecords_mono {Y Y' : HidDom → Finset Digest} (hY : ∀ h, Y h ⊆ Y' h)
    (c : PlainHid.QueryCache) : cachedRecords Y c ≤ cachedRecords Y' c :=
  Finset.sum_le_sum fun h _ => by split <;> simp [Finset.card_le_card (hY h)]

/-- `PaidInv` survives a growth of the records. -/
theorem PaidInv.mono {Y Y' : HidDom → Finset Digest} {q : AnnState} (hq : PaidInv Y q)
    (hY : ∀ h, Y h ⊆ Y' h) : PaidInv Y' q :=
  hq.trans (by gcongr; exact cachedRecords_mono hY q.1)

/-- One step of V2's handler keeps `PaidInv` at a query annotated by the records. -/
theorem paidInv_annotated (Y : HidDom → Finset Digest) (E : HidDom → Prop) :
    ∀ t, Allowed Y E t → ∀ q, PaidInv Y q →
      ∀ z ∈ support (((annotated fun _ : HidDom => Digest) t).run q), PaidInv Y z.2 := by
  intro t ht q hq z hz
  rw [annotated, QueryImpl.mem_support_extendState_run_iff] at hz
  obtain ⟨hz, hq'⟩ := hz
  rcases t with n | ⟨h, Y'⟩
  · change (z.1, z.2.1) ∈ support ((unifFwdImpl PlainHid n).run q.1) at hz
    simp [unifFwdImpl] at hz
    obtain ⟨z1, c, f, p⟩ := z
    simp only at hz hq' ⊢
    subst hz
    simp only [annotatedUpdate] at hq'
    rw [hq']
    exact hq
  · change (z.1, z.2.1) ∈ support ((PlainHid.randomOracle h).run q.1) at hz
    rw [randomOracle.run_eq] at hz
    obtain ⟨hY, -⟩ := ht
    simp only at hY
    subst hY
    obtain ⟨z1, c, f, p⟩ := z
    obtain ⟨c0, f0, p0⟩ := q
    simp only at hz hq' hq ⊢
    cases hc : c0 h with
    | some u =>
      rw [hc] at hz
      simp at hz
      obtain ⟨rfl, rfl⟩ := hz
      simp [annotatedUpdate, hc] at hq'
      rw [hq'.2]
      exact hq
    | none =>
      rw [hc] at hz
      simp at hz
      obtain ⟨rfl, rfl⟩ := hz
      simp [annotatedUpdate, hc] at hq'
      rw [hq'.2]
      unfold PaidInv at hq ⊢
      rw [cachedRecords_cacheQuery _ _ _ _ hc, Nat.cast_add, add_mul]
      refine add_le_add hq (le_of_eq ?_)
      rw [div_eq_mul_inv, digestCount, Nat.cast_pow, Nat.cast_ofNat,
        show digestBits = 128 from rfl]

/-- `PaidInv` over a run whose queries are all annotated by the records. -/
theorem paidInv_run (Y : HidDom → Finset Digest) (E : HidDom → Prop) {α : Type}
    {W : OracleComp (unifSpec + HidSpec) α} (hW : AllQueriesSatisfy W (Allowed Y E)) {q : AnnState}
    (hq : PaidInv Y q) {z : α × AnnState}
    (hz : z ∈ support ((simulateQ (annotated fun _ : HidDom => Digest) W).run q)) :
    PaidInv Y z.2 :=
  hW.holds_of_mem_support_run_simulateQ (PaidInv Y) (paidInv_annotated Y E) hq hz

/-- The joint invariant of `G3` for the charge: `PaidInv`, and at most one payload per probe. -/
def ChargeInv (s : RunState) (q : AnnState) : Prop :=
  PaidInv s.recorded q ∧ recordCount s.recorded ≤ s.probes

/-- An untested probe only adds to the records. -/
theorem recorded_sub_noteProbe (s : RunState) (h : HidDom) (v : Digest) :
    ∀ k, s.recorded k ⊆ (s.noteProbe false h v).recorded k := by
  intro k
  simp only [RunState.noteProbe, Bool.false_eq_true, ite_false]
  by_cases e : k = h
  · subst e
    simp [Finset.subset_insert]
  · simp [Function.update_of_ne e]

/-- An untested probe adds at most one payload, and counts one probe. -/
theorem recordCount_noteProbe (s : RunState) (h : HidDom) (v : Digest)
    (hs : recordCount s.recorded ≤ s.probes) :
    recordCount (s.noteProbe false h v).recorded ≤ (s.noteProbe false h v).probes := by
  simp only [RunState.noteProbe, Bool.false_eq_true, ite_false]
  unfold recordCount at hs ⊢
  have hk : ∀ k, (Function.update s.recorded h (insert v (s.recorded h)) k).card ≤
      (s.recorded k).card + if k = h then 1 else 0 := by
    intro k
    by_cases e : k = h
    · subst e
      simpa using Finset.card_insert_le v (s.recorded k)
    · simp [e]
  calc ∑ k, (Function.update s.recorded h (insert v (s.recorded h)) k).card
      ≤ ∑ k, ((s.recorded k).card + if k = h then 1 else 0) := Finset.sum_le_sum fun k _ => hk k
    _ = ∑ k, (s.recorded k).card + 1 := by simp [Finset.sum_add_distrib]
    _ ≤ s.probes + 1 := by omega

/-- A hash step of `G3` keeps `ChargeInv`: it reads hidden cells only with the records of its
pre-state, and records at most one payload per probe. -/
theorem hashStep_chargeInv (gR : RestTable) (x : HashInput) (s : RunState) (q : AnnState)
    (hs : ChargeInv s q) :
    ∀ z ∈ support ((simulateQ (annotated fun _ : HidDom => Digest)
      (simulateQ (restFix gR) ((hashStep false true x).run s))).run q), ChargeInv z.1.2 z.2 := by
  intro z hz
  have coin : ∀ {Y E}, AllQueriesSatisfy (simulateQ (restFix gR) (sampleIn HashOutput))
      (Allowed Y E) :=
    AllQueriesSatisfy.restFix gR (allQueriesSatisfy_sampleIn (AllowedQ _ _) (fun _ => trivial) _)
  have hP : simulateQ (restFix gR) (qread s (.inr .parameter) : OracleComp QSpec PublicParameter) =
      pure (gR .parameter) := restFix_qread_inr gR s .parameter
  rcases hc : s.cache x with _ | u
  · rcases hp : (chainSlot (gR .parameter) x).filter (fun hv => s.hidden hv.1) with _ | ⟨h, v⟩
    · -- Cold and not a probe: keygen's decision reads with the pre-state's records.
      rw [hashStep_run_free _ _ _ x s hP hc hp] at hz
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨y, hy, hz⟩ := hz
      rw [restFix_qread] at hy
      have hy' := paidInv_run s.recorded (fun h => s.hidden h = false)
        (AllQueriesSatisfy.annotY s.recorded (keygenAnswer_hidReads_exposed gR s x hp)) hs.1 hy
      rcases y with ⟨_ | u, q'⟩
      · simp only [map_eq_bind_pure_comp, Function.comp_apply, simulateQ_bind, simulateQ_pure,
          StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact ⟨paidInv_run _ (fun _ => True) coin hy' hw, hs.2⟩
      · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
        subst hz
        exact ⟨hy', hs.2⟩
    · -- A cold probe: a coin, and one payload recorded.
      rw [hashStep_run_probe _ _ _ x s hP hc hp] at hz
      simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind, Bool.or_false,
        map_eq_bind_pure_comp, Function.comp_apply, simulateQ_bind, simulateQ_pure,
        StateT.run_bind, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨(paidInv_run _ (fun _ => True) coin hs.1 hw).mono (recorded_sub_noteProbe s h v),
        recordCount_noteProbe s h v hs.2⟩
  · -- A warm input: no read, and a probe records one payload.
    rw [hashStep_run_warm _ _ _ x s hP hc] at hz
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst hz
    rcases hp : (chainSlot (gR .parameter) x).filter (fun hv => s.hidden hv.1) with
      _ | ⟨h, v⟩ <;> simp only [hp]
    · exact hs
    · exact ⟨hs.1.mono (recorded_sub_noteProbe s h v), recordCount_noteProbe s h v hs.2⟩

/-- A signing step of `G3` keeps `ChargeInv`: it changes neither the records nor the probes, and
reads hidden cells only with the records. -/
theorem signStep_chargeInv (gR : RestTable) (req : SignRequest) (s : RunState) (q : AnnState)
    (hs : ChargeInv s q) :
    ∀ z ∈ support ((simulateQ (annotated fun _ : HidDom => Digest)
      (simulateQ (restFix gR) ((signStep req).run s))).run q), ChargeInv z.1.2 z.2 := by
  intro z hz
  have coin : ∀ {Y E}, AllQueriesSatisfy (simulateQ (restFix gR) (sampleIn Randomness))
      (Allowed Y E) :=
    AllQueriesSatisfy.restFix gR (allQueriesSatisfy_sampleIn (AllowedQ _ _) (fun _ => trivial) _)
  obtain ⟨-, hrec, hprobes, -⟩ := signStep_support (joinTable (fun _ => 0) gR)
    (restFix gR) (fun _ => rfl) req s z.1 (mem_support_of_mem_support_simulateQ_run _ _ _ hz)
  refine ⟨?_, by rw [hrec, hprobes]; exact hs.2⟩
  have h0 : PaidInv z.1.2.recorded q := by
    rw [hrec]
    exact hs.1
  clear hrec hprobes
  simp only [signStep, StateT.run_mk] at hz
  split at hz
  · simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst hz
    exact h0
  simp only [simulateQ_bind] at hz
  erw [restFix_qread_inr] at hz
  simp only [simulateQ_pure, pure_bind, StateT.run_bind, mem_support_bind_iff,
    restFix_qread_topSigned] at hz
  obtain ⟨y1, hy1, ⟨⟨found, s2⟩, q2⟩, hy2, hz⟩ := hz
  have hq1 := paidInv_run _ (fun _ => True) coin h0 hy1
  have hq2 := paidInv_run _ (fun _ => True) (AllQueriesSatisfy.restFix gR
    (allQueriesSatisfy_scanTrials (AllowedQ _ _) (fun _ => trivial) _ _ _ _ _ _ _)) hq1 hy2
  rcases found with _ | ⟨ρ, D, x⟩ <;>
    rcases hts : Id.run (topSigned (M := Id) (joinTable (fun _ => 0) gR) (topKeyOf req.leafIndex))
      with _ | ⟨ρt, xt⟩
  rotate_left 3
  · simp only [hts, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact paidInv_run _ (fun _ => True) (AllQueriesSatisfy.restFix gR (AllQueriesSatisfy.qread _
      (fun _ _ => trivial) (allQueriesSatisfy_buildSig req.leafIndex ρ x ρt xt))) hq2 hw
  all_goals
    simp only [hts, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst hz
    exact hq2

/-- Every step of `G3`'s run keeps `ChargeInv`. -/
theorem g3Step_chargeInv (gR : RestTable) :
    ∀ t s q, ChargeInv s q →
      ∀ z ∈ support ((simulateQ (g3Answer gR) ((implO false true t).run s)).run q),
        ChargeInv z.1.2 z.2 := by
  intro t s q hs z hz
  rw [QueryImpl.simulateQ_compose] at hz
  rcases t with (n | x) | req
  · have hz1 := support_simulateQ_subset _ _ (mem_support_of_mem_support_simulateQ_run _ _ _ hz)
    simp [implO] at hz1
    obtain ⟨_, hz1⟩ := hz1
    have hW : AllQueriesSatisfy (simulateQ (restFix gR) ((implO false true (.inl (.inl n))).run s))
        (Allowed s.recorded fun _ => True) := by
      refine AllQueriesSatisfy.restFix gR ?_
      simp only [implO, StateT.run_monadLift]
      exact allQueriesSatisfy_bind
        ((allQueriesSatisfy_query_iff (spec := QSpec) (.inl n) _).2 trivial) fun _ =>
          allQueriesSatisfy_pure _ _
    have := paidInv_run _ _ hW hs.1 hz
    rw [← hz1]
    exact ⟨this, hs.2⟩
  · exact hashStep_chargeInv gR x s q hs z hz
  · exact signStep_chargeInv gR req s q hs z hz

/-- `finalize` reads every hidden cell with its record. -/
theorem allQueriesSatisfy_finalize {α : Type} (z : α × RunState) :
    AllQueriesSatisfy (finalize z) (AllowedQ z.2.recorded fun _ => True) := by
  unfold finalize
  refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
  induction allHid with
  | nil => exact allQueriesSatisfy_pure _ _
  | cons h l ih =>
    rw [List.mapM_cons]
    refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_bind ih fun _ =>
      allQueriesSatisfy_pure _ _
    rw [allQueriesSatisfy_map_iff]
    exact (allQueriesSatisfy_query_iff (spec := QSpec) (.inr (.inl ⟨h, z.2.recorded h⟩)) _).2
      ⟨rfl, trivial⟩

/-- At the end of `G3`, the charge is at most the probes over `N`. -/
theorem G3_paid_le (A : Adversary) (gR : RestTable) :
    ∀ w ∈ support (G3 A gR), w.2.2.2 ≤ (w.1.1.2.probes : ℝ≥0∞) * digestCount⁻¹ := by
  intro w hw
  rw [G3, ← QueryImpl.simulateQ_compose, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hw
  obtain ⟨y, hy, hw⟩ := hw
  have hJ := simulateQ_run_simulateQ_run_preservesInv (g3Answer gR) (implO false true) ChargeInv
    (g3Step_chargeInv gR) _ RunState.init (∅, (false, 0))
    ⟨(zero_le : (0 : ℝ≥0∞) ≤ _), by simp [recordCount, RunState.init]⟩ hy
  have hF : PaidInv y.1.2.recorded w.2 := by
    rw [QueryImpl.simulateQ_compose] at hw
    exact paidInv_run _ _ (AllQueriesSatisfy.restFix gR (allQueriesSatisfy_finalize y.1)) hJ.1 hw
  have hw1 : w.1.1 = y.1 := by
    simp only [finalize, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, mem_support_pure_iff] at hw
    obtain ⟨v, -, rfl⟩ := hw
    rfl
  rw [hw1]
  refine hF.trans ?_
  gcongr
  exact (cachedRecords_le_recordCount _ _).trans hJ.2

/-- L10 in `G3`: V2's flag costs one `1/N` per probe. -/
theorem G3_flag_le (A : Adversary) (gR : RestTable) :
    Pr{let w ← G3 A gR}[w.2.2.1 = true] ≤
      expect (G3 A gR) (fun w => (w.1.1.2.probes : ℝ≥0∞)) * digestCount⁻¹ := by
  refine (prEvent_annotated_flag_le _ _ _).trans ?_
  change expect (G3 A gR) (fun w => w.2.2.2) ≤ _
  rw [← expect_mul_const]
  refine tsum_le_tsum fun w => ?_
  by_cases hw : w ∈ support (G3 A gR)
  · exact mul_le_mul_right (G3_paid_le A gR w hw) _
  · rw [prEvent_eq_zero_of_not_mem_support _ hw, zero_mul, zero_mul]

/-! ### From `G3` to `G2` -/

/-- L5, first step: a uniform table is a uniform hidden part and a uniform remaining part. -/
theorem evalDist_table_eq_join :
    ∀ g, Pr{let u ← $ᵗ Table}[u = g] = Pr{let u ← do
      let gH ← $ᵗ HidTable
      let gR ← $ᵗ RestTable
      pure (joinTable gH gR)}[u = g] := by
  have hb : Function.Bijective (Function.uncurry joinTable) := by
    refine ⟨fun a b h => ?_, fun g => ⟨(g.hid, g.rest), ?_⟩⟩
    · obtain ⟨gH, gR⟩ := a
      obtain ⟨gH', gR'⟩ := b
      simp only [Function.uncurry_apply_pair] at h
      exact Prod.ext (funext fun k => congrFun h (.inl k)) (funext fun r => congrFun h (.inr r))
    · funext d
      rcases d with k | r <;> rfl
  intro g
  simpa only [prEvent_norm] using
    ((SampleableType.evalDistEq_uniformSample_pair_of_bijective hb).prEvent_eq (· = g)).symm

/-- An average over uniform tables is an average over the remaining part of the average over the
hidden part. -/
theorem tsum_table (F : Table → ℝ≥0∞) :
    ∑' g, Pr{let u ← $ᵗ Table}[u = g] * F g =
      ∑' gR, Pr{let u ← $ᵗ RestTable}[u = gR] *
        ∑' gH, Pr{let u ← $ᵗ HidTable}[u = gH] * F (joinTable gH gR) := by
  calc ∑' g, Pr{let u ← $ᵗ Table}[u = g] * F g
      = expect (do
          let gH ← $ᵗ HidTable
          let gR ← $ᵗ RestTable
          pure (joinTable gH gR)) F :=
        tsum_congr fun g => by
          rw [evalDist_table_eq_join g]
          simp only [prEvent_norm]
    _ = ∑' gH, Pr{let u ← $ᵗ HidTable}[u = gH] *
          ∑' gR, Pr{let u ← $ᵗ RestTable}[u = gR] * F (joinTable gH gR) := by
        rw [expect_bind]
        refine tsum_congr fun gH => congrArg _ ?_
        rw [expect_bind]
        exact tsum_congr fun gR => congrArg _ (tsum_prEvent_pure_mul _ _)
    _ = _ := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        exact tsum_congr fun gR => tsum_congr fun gH => mul_left_comm _ _ _

/-- `run2`'s run state, without the ghost record, is the run of `implAt true`. -/
theorem map_run2 (A : Adversary) (g : Table) :
    Prod.map id Prod.fst <$> run2 A g =
      (simulateQ (implAt true g) (advPrime A (publicKeyOfRest g.rest))).run RunState.init :=
  extendState_run_proj_eq (implAt true g) (ghostUpdate g) _ RunState.init Ghost.init

/-- L10 at fixed remaining cells: `bad`, averaged over the hidden cells, costs `1/N` per probe. -/
theorem bad_le_probes_rest (A : Adversary) (gR : RestTable) :
    let M := $ᵗ HidTable >>= fun gH =>
      (simulateQ (implAt true (joinTable gH gR)) (advPrime A (publicKeyOfRest gR))).run
        RunState.init
    Pr{let z ← M}[z.2.bad = true] ≤ expect M (fun z => (z.2.probes : ℝ≥0∞)) * digestCount⁻¹ := by
  intro M
  have hlaw := G2_eq_G3 A gR
  have hP : Pr{let z ← M}[z.2.bad = true] = Pr{let w ← G3 A gR}[w.2.2.1 = true] := by
    have h1 := prEvent_map M (fun z : (Forgery × Bool) × RunState => (z.1, z.2.bad, z.2.probes))
      (fun y => y.2.1 = true)
    have h2 := prEvent_map (G3 A gR) (fun w => (w.1.1.1, w.2.2.1, w.1.1.2.probes))
      (fun y => y.2.1 = true)
    simp only at h1 h2
    rw [← h1, ← h2, prEvent_eq_tsum_ite, prEvent_eq_tsum_ite]
    exact tsum_congr fun y => by rw [hlaw y]
  have hE : expect M (fun z => (z.2.probes : ℝ≥0∞)) =
      expect (G3 A gR) (fun w => (w.1.1.2.probes : ℝ≥0∞)) := by
    let o2 := fun z : (Forgery × Bool) × RunState => (z.1, z.2.bad, z.2.probes)
    let o3 := fun w : (((Forgery × Bool) × RunState) × List (HidDom × Digest)) ×
        ((ofFn fun _ : HidDom => Digest).QueryCache × (Bool × ℝ≥0∞)) =>
      (w.1.1.1, w.2.2.1, w.1.1.2.probes)
    let f := fun y : (Forgery × Bool) × Bool × ℕ => (y.2.2 : ℝ≥0∞)
    calc expect M (fun z => (z.2.probes : ℝ≥0∞))
        = expect (o2 <$> M) f := (expect_map M o2 f).symm
      _ = expect (o3 <$> G3 A gR) f := expect_congr hlaw f
      _ = _ := expect_map (G3 A gR) o3 f
  rw [hP, hE]
  exact G3_flag_le A gR

/-- L10: `bad` costs one `1/N` per probe. -/
theorem prEvent_bad_le (A : Adversary) :
    Pr{let z ← G2 A}[Run.bad z.2] ≤
      expect (G2 A) (fun z => (z.2.2.1.probes : ℝ≥0∞)) / digestCount := by
  have hP : ∀ g, Pr{let z ← run2 A g}[Run.bad z] =
      Pr{let z ← ((simulateQ (implAt true g) (advPrime A (publicKeyOfRest g.rest))).run
        RunState.init)}[z.2.bad = true] := fun g => by
    rw [← map_run2, prEvent_map]
    rfl
  have hE : ∀ g, expect (run2 A g) (fun z => (z.2.1.probes : ℝ≥0∞)) =
      expect ((simulateQ (implAt true g) (advPrime A (publicKeyOfRest g.rest))).run
        RunState.init) (fun z => (z.2.probes : ℝ≥0∞)) := fun g => by
    rw [← map_run2, expect_map]
    rfl
  rw [prEvent_G2, expect_G2, div_eq_mul_inv]
  simp_rw [hP, hE]
  rw [tsum_table, tsum_table, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun gR => ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  have h := bad_le_probes_rest A gR
  simp only [prEvent_bind_eq_tsum, expect_bind] at h
  exact h

end XmssSecurity.Fresh
