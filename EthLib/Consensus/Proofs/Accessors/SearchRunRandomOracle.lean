module

public import EthLib.Consensus.Proofs.Accessors.ProposerRandomOracle

/-!
# Proofs: multi-search balance-weighted random-oracle bounds and slot-seed collisions

Composes balance-weighted search and proposer-search failure bounds over a shared cached oracle.

Also bounds interleaved slot-seed derivation with the exact birthday-and-cross collision term.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base OracleComp OracleSpec ENNReal

private theorem queryCache_preserved_of_mem_support_run_randomOracle {ι α : Type} [DecidableEq ι]
    {spec : OracleSpec ι} [∀ t : spec.Domain, SampleableType (spec.Range t)] {P : ι → Prop}
    {oa : OracleComp spec α} (h : oa.AllQueriesSatisfy P) {cache : spec.QueryCache}
    {z : α × spec.QueryCache}
    (hz : z ∈ support ((simulateQ spec.randomOracle oa).run cache)) :
    ∀ x, ¬P x → z.2 x = cache x :=
  h.holds_of_mem_support_run_simulateQ (fun c => ∀ x, ¬P x → c x = cache x)
    (fun t ht c hc w hw x hx => by
      have apart : x ≠ t := fun same => hx (same ▸ ht)
      rw [QueryImpl.withCaching_run_eq_cacheQuery _ hw, QueryCache.cacheQuery_of_ne _ _ apart]
      exact hc x hx) (fun _ _ => rfl) hz

private theorem allQueriesSatisfy_true {ι α : Type} {spec : OracleSpec ι}
    (oa : OracleComp spec α) : oa.AllQueriesSatisfy (fun _ => True) := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact allQueriesSatisfy_pure x _
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff]
    exact ⟨trivial, ih⟩

private theorem queryCache_isSome_mono_of_mem_support_run_randomOracle {ι α : Type} [DecidableEq ι]
    {spec : OracleSpec ι} [∀ t : spec.Domain, SampleableType (spec.Range t)]
    {oa : OracleComp spec α} {cache : spec.QueryCache} {x : ι}
    (hsome : (cache x).isSome = true) {z : α × spec.QueryCache}
    (hz : z ∈ support ((simulateQ spec.randomOracle oa).run cache)) :
    (z.2 x).isSome = true :=
  (allQueriesSatisfy_true oa).holds_of_mem_support_run_simulateQ
    (fun c => (c x).isSome = true)
    (fun t _ c hc w hw => by
      rw [QueryImpl.withCaching_run_eq_cacheQuery _ hw]
      by_cases hxt : x = t
      · subst hxt
        simp [QueryCache.cacheQuery_self]
      · rw [QueryCache.cacheQuery_of_ne _ _ hxt]
        exact hc) hsome hz

private theorem allQueriesSatisfy_map {ι α β : Type} {spec : OracleSpec ι}
    {P : ι → Prop} {f : α → β} {oa : OracleComp spec α}
    (h : oa.AllQueriesSatisfy P) : (f <$> oa).AllQueriesSatisfy P := by
  rw [map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind h fun _ => allQueriesSatisfy_pure _ P

private theorem allQueriesSatisfy_mapM {ι α β : Type} {spec : OracleSpec ι}
    {P : ι → Prop} {f : α → OracleComp spec β} {L : List α}
    (hf : ∀ a ∈ L, (f a).AllQueriesSatisfy P) :
    (L.mapM f).AllQueriesSatisfy P := by
  induction L with
  | nil => exact allQueriesSatisfy_pure _ P
  | cons a L ih =>
    rw [List.mapM_cons]
    refine allQueriesSatisfy_bind (hf a List.mem_cons_self) fun _ =>
      allQueriesSatisfy_bind (ih fun b hb => hf b (List.mem_cons_of_mem a hb)) fun _ =>
        allQueriesSatisfy_pure _ P

private theorem allQueriesSatisfy_queryProposerDraw (preset : Preset) (fork : Fork)
    (seed : Bytes32) (i : Nat) (balance : Gwei) :
    (queryProposerDraw preset fork seed i balance).AllQueriesSatisfy
      (fun x => x = drawInput seed (i / drawsPerHash fork)) := by
  unfold queryProposerDraw
  exact allQueriesSatisfy_map ((allQueriesSatisfy_query_iff _ _).mpr rfl)

private theorem allQueriesSatisfy_queryDraws (preset : Preset) (fork : Fork)
    (seed : Bytes32) (balance : Nat → Gwei) (n : Nat) :
    (queryDraws preset fork seed balance n).AllQueriesSatisfy
      (fun x => ∃ i < n, x = drawInput seed (i / drawsPerHash fork)) := by
  unfold queryDraws
  refine allQueriesSatisfy_mapM fun i hi => ?_
  have hlt : i < n := List.mem_range.mp hi
  exact (allQueriesSatisfy_queryProposerDraw preset fork seed i (balance i)).mono
    fun _ hx => ⟨i, hlt, hx⟩

private theorem queryDraws_cache_preserved (preset : Preset) (fork : Fork)
    (seed : Bytes32) (balance : Nat → Gwei) (n : Nat) (cache : (ByteArray →ₒ Bytes32).QueryCache)
    {z : List (Except AccessorError Bool) × (ByteArray →ₒ Bytes32).QueryCache}
    (hz : z ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle
      (queryDraws preset fork seed balance n)).run cache))
    {x : ByteArray} (hx : ∀ i < n, x ≠ drawInput seed (i / drawsPerHash fork)) :
    z.2 x = cache x :=
  queryCache_preserved_of_mem_support_run_randomOracle
    (allQueriesSatisfy_queryDraws preset fork seed balance n) hz x
    (by rintro ⟨i, hi, rfl⟩; exact hx i hi rfl)

private theorem querySearch_cache_preserved (preset : Preset) (fork : Fork)
    (indices : Array ValidatorIndex) (balances : Array Gwei) (order : Nat → Nat)
    (seed : Bytes32) (size : Nat) (cache : (ByteArray →ₒ Bytes32).QueryCache)
    {z : Except AccessorError (Vector ValidatorIndex size) × (ByteArray →ₒ Bytes32).QueryCache}
    -- The pair `z` lies in the support of running `querySearch` from `cache`.
    (hz : z ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle
      (querySearch preset fork indices balances order seed size)).run cache))
    {x : ByteArray}
    -- The query `x` is not a draw input of `seed`.
    (hx : ∀ i < 2 ^ 64, x ≠ drawInput seed (i / drawsPerHash fork)) :
    -- The cache entry at `x` is unchanged.
    z.2 x = cache x := by
  unfold querySearch at hz
  rw [simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact queryDraws_cache_preserved preset fork seed _ (2 ^ 64) cache hw hx

private theorem queryProposerSearch_cache_preserved (preset : Preset) (fork : Fork)
    (indices : Array ValidatorIndex) (balances : Array Gwei) (order : Nat → Nat)
    (seed : Bytes32) (cache : (ByteArray →ₒ Bytes32).QueryCache)
    {z : Except AccessorError ValidatorIndex × (ByteArray →ₒ Bytes32).QueryCache}
    -- The pair `z` lies in the support of running `queryProposerSearch` from `cache`.
    (hz : z ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle
      (queryProposerSearch preset fork indices balances order seed)).run cache))
    {x : ByteArray}
    -- The query `x` is not a draw input of `seed`.
    (hx : ∀ i < 2 ^ 64, x ≠ drawInput seed (i / drawsPerHash fork)) :
    -- The cache entry at `x` is unchanged.
    z.2 x = cache x := by
  unfold queryProposerSearch at hz
  rw [simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact queryDraws_cache_preserved preset fork seed _ (2 ^ 64) cache hw hx

private theorem drawsPerHash_pos (fork : Fork) : 0 < drawsPerHash fork := by
  unfold drawsPerHash
  split <;> decide

private theorem queryDraws_caches_input (preset : Preset) (fork : Fork)
    (seed : Bytes32) (balance : Nat → Gwei) (n : Nat) (cache : (ByteArray →ₒ Bytes32).QueryCache)
    {slot : Nat} (hslot : slot * drawsPerHash fork < n)
    {z : List (Except AccessorError Bool) × (ByteArray →ₒ Bytes32).QueryCache}
    (hz : z ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle
      (queryDraws preset fork seed balance n)).run cache)) :
    (z.2 (drawInput seed slot)).isSome = true := by
  have hmem : slot * drawsPerHash fork ∈ List.range n := List.mem_range.mpr hslot
  have hdiv : slot * drawsPerHash fork / drawsPerHash fork = slot :=
    Nat.mul_div_cancel slot (drawsPerHash_pos fork)
  have key : ∀ (L : List Nat) (c : (ByteArray →ₒ Bytes32).QueryCache)
      (w : List (Except AccessorError Bool) × (ByteArray →ₒ Bytes32).QueryCache),
      slot * drawsPerHash fork ∈ L →
      w ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle
        (L.mapM fun i => queryProposerDraw preset fork seed i (balance i))).run c) →
      (w.2 (drawInput seed slot)).isSome = true := by
    intro L
    induction L with
    | nil =>
      intro _ _ hm
      cases hm
    | cons a L ih =>
      intro c w hm hw
      simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
      obtain ⟨w1, hw1, w2, hw2, rfl⟩ := hw
      rcases List.mem_cons.mp hm with rfl | hL
      · have hs1 : (w1.2 (drawInput seed slot)).isSome = true := by
          unfold queryProposerDraw at hw1
          rw [hdiv] at hw1
          simp only [simulateQ_map, simulateQ_spec_query, StateT.run_map, randomOracle.run_eq]
            at hw1
          cases hc : c (drawInput seed slot) with
          | some u =>
            simp only [hc, map_pure, support_pure, Set.mem_singleton_iff] at hw1
            subst hw1
            simp [hc]
          | none =>
            simp only [hc, support_map, support_bind, support_pure, Set.mem_image,
              Set.mem_iUnion, Set.mem_singleton_iff] at hw1
            rcases hw1 with ⟨w0, ⟨u, -, rfl⟩, rfl⟩
            simp [QueryCache.cacheQuery_self]
        change (w2.2 (drawInput seed slot)).isSome = true
        exact queryCache_isSome_mono_of_mem_support_run_randomOracle hs1 hw2
      · exact ih w1.2 w2 hL hw2
  exact key (List.range n) cache z hmem hz

private theorem querySearch_caches_slot (preset : Preset) (fork : Fork)
    (indices : Array ValidatorIndex) (balances : Array Gwei) (order : Nat → Nat)
    (seed : Bytes32) (size : Nat) (cache : (ByteArray →ₒ Bytes32).QueryCache)
    {slot : Nat}
    -- The block index is below the number of digest blocks.
    (hslot : slot < 2 ^ 64 / drawsPerHash fork)
    {z : Except AccessorError (Vector ValidatorIndex size) × (ByteArray →ₒ Bytes32).QueryCache}
    -- The pair `z` lies in the support of running `querySearch` from `cache`.
    (hz : z ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle
      (querySearch preset fork indices balances order seed size)).run cache)) :
    -- The cache records an answer for `drawInput seed slot`.
    (z.2 (drawInput seed slot)).isSome = true := by
  unfold querySearch at hz
  rw [simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hmul : slot * drawsPerHash fork < 2 ^ 64 := by
    unfold drawsPerHash at hslot ⊢
    by_cases hp : Fork.pectra ≤ fork <;> simp only [hp, ↓reduceIte] at hslot ⊢ <;> omega
  exact queryDraws_caches_input preset fork seed _ (2 ^ 64) cache hmul hw

private theorem prEvent_bind_or_le {α β : Type} (mx : ProbComp α) (my : α → ProbComp β)
    (P : α → Prop) (Q : β → Prop) (ε : ℝ≥0∞)
    (hQ : ∀ x ∈ support mx, ¬P x → Pr{let y ← my x}[Q y] ≤ ε) :
    Pr{let p ← (do let x ← mx; let y ← my x; pure (x, y))}[P p.1 ∨ Q p.2] ≤
      Pr{let x ← mx}[P x] + ε := by
  classical
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have h1 : Pr{let p ← (do let x ← mx; let y ← my x; pure (x, y))}[P p.1 ∨ Q p.2] =
      ∫⁻ x, Pr{let y ← my x}[P x ∨ Q y] ∂𝒟[mx] := by
    rw [prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr fun x => ?_
    rw [prEvent_bind_eq_lintegral_of_discrete]
    have hpt : Pr{let y ← my x}[P x ∨ Q y] =
        Pr{let y ← my x >>= pure}[P x ∨ Q y] := by simp
    rw [hpt, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr fun y => ?_
    simp
  have h2 : Pr{let x ← mx}[P x] = ∫⁻ x, (if P x then (1 : ℝ≥0∞) else 0) ∂𝒟[mx] := by
    have hpt : Pr{let x ← mx}[P x] = Pr{let x ← mx >>= pure}[P x] := by simp
    rw [hpt, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr fun x => ?_
    simp
  rw [h1, h2]
  calc ∫⁻ x, Pr{let y ← my x}[P x ∨ Q y] ∂𝒟[mx]
      ≤ ∫⁻ x, ((if P x then (1 : ℝ≥0∞) else 0) + ε) ∂𝒟[mx] := by
        refine MeasureTheory.lintegral_mono_ae (OracleComp.ae_evalDist_of_forall_mem_support mx
          fun x hx => ?_)
        by_cases hpx : P x
        · simp only [hpx, ↓reduceIte, true_or]
          exact (prEvent_le_one _).trans le_self_add
        · simp only [hpx, ↓reduceIte, false_or, zero_add]
          exact hQ x hx hpx
    _ = (∫⁻ x, (if P x then (1 : ℝ≥0∞) else 0) ∂𝒟[mx]) + ε * 𝒟[mx] Set.univ := by
        rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const]
    _ ≤ (∫⁻ x, (if P x then (1 : ℝ≥0∞) else 0) ∂𝒟[mx]) + ε := by
        gcongr
        exact mul_le_of_le_one_right' MeasureTheory.prob_le_one

private theorem prEvent_uniformSample_bytes32_mem (F : Finset Bytes32) :
    Pr{let s ← $ᵗ Bytes32}[s ∈ F] = (F.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  have hcard : Fintype.card Bytes32 = 2 ^ 256 := by
    have heq : Bytes32 ≃ (Fin 32 → UInt8) := arrayVectorEquivFin UInt8 32
    have hu8 : Fintype.card UInt8 = 256 := by
      rw [Fintype.card_congr (Equiv.ofBijective (fun x : UInt8 => x.toFin)
        ⟨fun a b h => UInt8.toFin_inj.mp h, fun f => ⟨UInt8.ofFin f, rfl⟩⟩), Fintype.card_fin]
    rw [Fintype.card_congr heq, Fintype.card_fun, Fintype.card_fin, hu8]
    calc (256 : Nat) ^ 32 = (2 ^ 8) ^ 32 := by congr 1
      _ = 2 ^ (8 * 32) := (pow_mul 2 8 32).symm
      _ = 2 ^ 256 := rfl
  rw [SampleableType.prEvent_uniformSample, hcard, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Nat.cast_pow, Nat.cast_ofNat]

private theorem prEvent_run_proposerSearch (preset : Preset) (fork : Fork)
    (indices : Array ValidatorIndex) (balances : Array Gwei) (order : Nat → Nat)
    (seed : Bytes32) (cache : (ByteArray →ₒ Bytes32).QueryCache) :
    -- Running with the cache agrees with projecting the result.
    Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
      (queryProposerSearch preset fork indices balances order seed)).run cache}[z.1.isOk = false] =
      Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
        (queryProposerSearch preset fork indices balances order seed)).run' cache}[
        z.isOk = false] := by
  simp only [StateT.run'_eq, prEvent_map]

private theorem seq_list_union_bound {α γ : Type}
    (step : α → OracleComp (ByteArray →ₒ Bytes32) (Except AccessorError γ))
    (seedOf : α → Bytes32) (boundOf : α → ℝ≥0∞)
    -- Each step preserves cache entries outside its own draw inputs.
    (hpres : ∀ a (c : (ByteArray →ₒ Bytes32).QueryCache) z,
      z ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a)).run c) →
      ∀ x, (∀ b < 2 ^ 64, x ≠ drawInput (seedOf a) b) → z.2 x = c x)
    -- Each step obeys its single-step failure bound on fresh draw inputs.
    (hstep : ∀ a (c : (ByteArray →ₒ Bytes32).QueryCache),
      (∀ b < 2 ^ 64, c (drawInput (seedOf a) b) = none) →
      Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a)).run c}[z.1.isOk = false] ≤
        boundOf a) :
    -- Any list of steps with distinct fresh seeds obeys the sum bound.
    ∀ (L : List α) (cache : (ByteArray →ₒ Bytes32).QueryCache),
      (L.map seedOf).Nodup →
      (∀ a ∈ L, ∀ b < 2 ^ 64, cache (drawInput (seedOf a) b) = none) →
      Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle (L.mapM step)).run' cache}[
        ∃ r ∈ z, r.isOk = false] ≤ (L.map boundOf).sum := by
  intro L
  induction L with
  | nil =>
    intro cache _ _
    simp
  | cons a L ih =>
    intro cache hnodup hfresh
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [List.map_cons, List.sum_cons, List.mapM_cons]
    have hstepBound := hstep a cache (hfresh a List.mem_cons_self)
    have hih : ∀ w1 ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a)).run cache),
        ¬(w1.1.isOk = false) →
        Pr{let y ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle (L.mapM step)).run w1.2}[
          ∃ r ∈ y.1, r.isOk = false] ≤ (L.map boundOf).sum := by
      intro w1 hw1 _
      have hfresh' : ∀ a' ∈ L, ∀ b < 2 ^ 64, w1.2 (drawInput (seedOf a') b) = none := by
        intro a' ha' b hb
        have hne : seedOf a' ≠ seedOf a := fun heq =>
          hnodup.1 (heq ▸ List.mem_map_of_mem ha')
        have hnot : ∀ b' < 2 ^ 64, drawInput (seedOf a') b ≠ drawInput (seedOf a) b' :=
          fun b' hb' heq => hne ((drawInput_eq_iff hb hb').mp heq).1
        rw [hpres a cache w1 hw1 _ hnot]
        exact hfresh a' (List.mem_cons_of_mem a ha') b hb
      simpa [StateT.run'_eq, prEvent_map] using ih w1.2 hnodup.2 hfresh'
    have hmain := (prEvent_bind_or_le
      ((simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a)).run cache)
      (fun x => (simulateQ (ByteArray →ₒ Bytes32).randomOracle (L.mapM step)).run x.2)
      (fun x => x.1.isOk = false) (fun y => ∃ r ∈ y.1, r.isOk = false)
      (L.map boundOf).sum hih).trans (add_le_add hstepBound le_rfl)
    refine (le_of_eq ?_).trans hmain
    simp only [StateT.run'_eq, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      prEvent_map]
    let : MeasurableSpace (Except AccessorError γ × (ByteArray →ₒ Bytes32).QueryCache) := ⊤
    let : MeasurableSpace (List (Except AccessorError γ) × (ByteArray →ₒ Bytes32).QueryCache) := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr fun x => ?_
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr fun y => ?_
    simp

private theorem nat_triangle_step (U n : Nat) :
    U + (n * (U + 1) + n * (n - 1) / 2) = (n + 1) * U + (n + 1) * n / 2 := by
  have h1 : (n + 1) * n / 2 = n + n * (n - 1) / 2 := by
    cases n with
    | zero => simp
    | succ k =>
      have h2 : (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by ring
      rw [h2, Nat.mul_add_div (by decide : 0 < 2)]
      simp
  rw [h1]
  ring

private theorem interleaved_list_union_bound {α γ : Type}
    (step : α → Bytes32 → OracleComp (ByteArray →ₒ Bytes32) (Except AccessorError γ))
    (epochSeedOf : α → Bytes32) (slotOf : α → Nat) (boundOf : α → ℝ≥0∞)
    -- Every slot fits in 64 bits.
    (hslot : ∀ a, slotOf a < 2 ^ 64)
    -- Each step preserves cache entries outside its derived seed draw inputs.
    (hpres : ∀ a s (c : (ByteArray →ₒ Bytes32).QueryCache) z,
      z ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a s)).run c) →
      ∀ x, (∀ b < 2 ^ 64, x ≠ drawInput s b) → z.2 x = c x)
    -- Each step obeys its single-step failure bound on fresh draw inputs.
    (hstep : ∀ a s (c : (ByteArray →ₒ Bytes32).QueryCache),
      (∀ b < 2 ^ 64, c (drawInput s b) = none) →
      Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a s)).run c}[
        z.1.isOk = false] ≤ boundOf a) :
    -- Any interleaved run obeys the collision term plus the sum of step bounds.
    ∀ (L : List α) (cache : (ByteArray →ₒ Bytes32).QueryCache) (F : Finset Bytes32),
      (L.map fun a => (epochSeedOf a, slotOf a)).Nodup →
      (∀ a ∈ L, epochSeedOf a ∈ F) →
      (∀ a ∈ L, cache (drawInput (epochSeedOf a) (slotOf a)) = none) →
      (∀ s b, b < 2 ^ 64 → s ∉ F → cache (drawInput s b) = none) →
      Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle (L.mapM fun a => do
        let s ← liftM ((ByteArray →ₒ Bytes32).query (drawInput (epochSeedOf a) (slotOf a)))
        step a s)).run' cache}[∃ r ∈ z, r.isOk = false] ≤
        ((L.length * F.card + L.length * (L.length - 1) / 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
          (L.map boundOf).sum := by
  intro L
  induction L with
  | nil =>
    intro cache F _ _ _ _
    simp
  | cons a L ih =>
    intro cache F hnodup hF hslotFresh hcacheFresh
    rw [List.map_cons, List.nodup_cons] at hnodup
    have haFresh : cache (drawInput (epochSeedOf a) (slotOf a)) = none :=
      hslotFresh a List.mem_cons_self
    have haF : epochSeedOf a ∈ F := hF a List.mem_cons_self
    let restComp : OracleComp (ByteArray →ₒ Bytes32) (List (Except AccessorError γ)) :=
      L.mapM fun a' => do
        let s ← liftM ((ByteArray →ₒ Bytes32).query (drawInput (epochSeedOf a') (slotOf a')))
        step a' s
    let tailBound : ℝ≥0∞ :=
      ((L.length * (F.card + 1) + L.length * (L.length - 1) / 2 : Nat) : ℝ≥0∞) /
        (2 ^ 256 : ℝ≥0∞) + (L.map boundOf).sum
    let innerComp (s : Bytes32) :
        ProbComp ((Except AccessorError γ × (ByteArray →ₒ Bytes32).QueryCache) ×
          (List (Except AccessorError γ) × (ByteArray →ₒ Bytes32).QueryCache)) := do
      let w1 ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a s)).run
        (cache.cacheQuery (drawInput (epochSeedOf a) (slotOf a)) s)
      let w2 ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle restComp).run w1.2
      pure (w1, w2)
    have houter : Pr{let p ← (do let s ← $ᵗ Bytes32; let q ← innerComp s; pure (s, q))}[
        p.1 ∈ F ∨ (p.2.1.1.isOk = false ∨ ∃ r ∈ p.2.2.1, r.isOk = false)] ≤
        Pr{let s ← $ᵗ Bytes32}[s ∈ F] + (boundOf a + tailBound) := by
      refine prEvent_bind_or_le ($ᵗ Bytes32) innerComp (fun s => s ∈ F)
        (fun q => q.1.1.isOk = false ∨ ∃ r ∈ q.2.1, r.isOk = false) (boundOf a + tailBound) ?_
      intro s _ hsNotF
      let c1 := cache.cacheQuery (drawInput (epochSeedOf a) (slotOf a)) s
      have hsNeA : s ≠ epochSeedOf a := fun heq => hsNotF (heq ▸ haF)
      have hc1Fresh : ∀ b < 2 ^ 64, c1 (drawInput s b) = none := by
        intro b hb
        have hne : drawInput s b ≠ drawInput (epochSeedOf a) (slotOf a) := fun heq =>
          hsNeA ((drawInput_eq_iff hb (hslot a)).mp heq).1
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact hcacheFresh s b hb hsNotF
      have hstepS : Pr{let w1 ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a s)).run c1}[
          w1.1.isOk = false] ≤ boundOf a := hstep a s c1 hc1Fresh
      have hrest : ∀ w1 ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle
          (step a s)).run c1),
          ¬(w1.1.isOk = false) →
          Pr{let w2 ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle restComp).run w1.2}[
            ∃ r ∈ w2.1, r.isOk = false] ≤ tailBound := by
        intro w1 hw1 _
        have hcardIns : (insert s F).card = F.card + 1 := Finset.card_insert_of_notMem hsNotF
        have hF' : ∀ a' ∈ L, epochSeedOf a' ∈ insert s F := fun a' ha' =>
          Finset.mem_insert_of_mem (hF a' (List.mem_cons_of_mem a ha'))
        have hslotFresh' : ∀ a' ∈ L, w1.2 (drawInput (epochSeedOf a') (slotOf a')) = none := by
          intro a' ha'
          have hneS : epochSeedOf a' ≠ s := fun heq =>
            hsNotF (heq ▸ hF a' (List.mem_cons_of_mem a ha'))
          have hnotQ : ∀ b < 2 ^ 64,
              drawInput (epochSeedOf a') (slotOf a') ≠ drawInput s b :=
            fun b hb heq => hneS ((drawInput_eq_iff (hslot a') hb).mp heq).1
          rw [hpres a s c1 w1 hw1 _ hnotQ]
          have hpairNe : (epochSeedOf a', slotOf a') ≠ (epochSeedOf a, slotOf a) := fun heq =>
            hnodup.1 (heq ▸ List.mem_map_of_mem ha')
          have hneA : drawInput (epochSeedOf a') (slotOf a') ≠
              drawInput (epochSeedOf a) (slotOf a) := fun heq => by
            obtain ⟨h1, h2⟩ := (drawInput_eq_iff (hslot a') (hslot a)).mp heq
            exact hpairNe (Prod.ext h1 h2)
          rw [QueryCache.cacheQuery_of_ne _ _ hneA]
          exact hslotFresh a' (List.mem_cons_of_mem a ha')
        have hcacheFresh' : ∀ s' b, b < 2 ^ 64 → s' ∉ insert s F →
            w1.2 (drawInput s' b) = none := by
          intro s' b hb hs'Not
          have hs'NeS : s' ≠ s := fun heq => hs'Not (heq ▸ Finset.mem_insert_self s F)
          have hs'NotF : s' ∉ F := fun hm => hs'Not (Finset.mem_insert_of_mem hm)
          have hnotQ : ∀ b' < 2 ^ 64, drawInput s' b ≠ drawInput s b' :=
            fun b' hb' heq => hs'NeS ((drawInput_eq_iff hb hb').mp heq).1
          rw [hpres a s c1 w1 hw1 _ hnotQ]
          have hneA : drawInput s' b ≠ drawInput (epochSeedOf a) (slotOf a) := fun heq =>
            hs'NotF (((drawInput_eq_iff hb (hslot a)).mp heq).1 ▸ haF)
          rw [QueryCache.cacheQuery_of_ne _ _ hneA]
          exact hcacheFresh s' b hb hs'NotF
        have hrec := ih w1.2 (insert s F) hnodup.2 hF' hslotFresh' hcacheFresh'
        rw [hcardIns] at hrec
        simpa [StateT.run'_eq, prEvent_map, tailBound, restComp] using hrec
      exact (prEvent_bind_or_le
        ((simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a s)).run c1)
        (fun w1 => (simulateQ (ByteArray →ₒ Bytes32).randomOracle restComp).run w1.2)
        (fun w1 => w1.1.isOk = false) (fun w2 => ∃ r ∈ w2.1, r.isOk = false) tailBound hrest).trans
        (add_le_add hstepS le_rfl)
    have hmono : Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
        ((a :: L).mapM fun a' => do
          let s ← liftM ((ByteArray →ₒ Bytes32).query (drawInput (epochSeedOf a') (slotOf a')))
          step a' s)).run' cache}[∃ r ∈ z, r.isOk = false] ≤
        Pr{let p ← (do let s ← $ᵗ Bytes32; let q ← innerComp s; pure (s, q))}[
          p.1 ∈ F ∨ (p.2.1.1.isOk = false ∨ ∃ r ∈ p.2.2.1, r.isOk = false)] := by
      simp only [List.mapM_cons, StateT.run'_eq, simulateQ_bind, simulateQ_pure,
        simulateQ_spec_query, StateT.run_bind, StateT.run_pure, randomOracle.run_eq, haFresh,
        prEvent_map, innerComp, restComp, bind_assoc, pure_bind]
      let : MeasurableSpace Bytes32 := ⊤
      let : MeasurableSpace (Except AccessorError γ × (ByteArray →ₒ Bytes32).QueryCache) := ⊤
      let : MeasurableSpace (List (Except AccessorError γ) × (ByteArray →ₒ Bytes32).QueryCache) := ⊤
      rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
      refine MeasureTheory.lintegral_mono fun s => ?_
      rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
      refine MeasureTheory.lintegral_mono fun w1 => ?_
      rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
      refine MeasureTheory.lintegral_mono fun w2 => ?_
      simp only [prEvent_pure]
      by_cases h1 : w1.1.isOk = false
      · simp [h1]
      · by_cases h2 : ∃ r ∈ w2.1, r.isOk = false
        · simp [h1, h2]
        · simp [h1, h2]
    refine (hmono.trans houter).trans (le_of_eq ?_)
    rw [prEvent_uniformSample_bytes32_mem F]
    simp only [tailBound, List.length_cons, List.map_cons, List.sum_cons]
    have htri := nat_triangle_step F.card L.length
    have hadd : (F.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        ((L.length * (F.card + 1) + L.length * (L.length - 1) / 2 : Nat) : ℝ≥0∞) /
          (2 ^ 256 : ℝ≥0∞) =
        (((L.length + 1) * F.card + (L.length + 1) * L.length / 2 : Nat) : ℝ≥0∞) /
          (2 ^ 256 : ℝ≥0∞) := by
      rw [← ENNReal.add_div, ← Nat.cast_add, htri]
    rw [Nat.add_sub_cancel, ← hadd]
    ac_rfl

private theorem getSeed_input_size (domainType : DomainType) (epoch : Epoch) (mix : Bytes32) :
    (⟨domainType.toArray ++ (ByteOrder.toLE 8 epoch.toNat).toArray ++ mix.toArray⟩ :
      ByteArray).size = 44 := by
  change (domainType.toArray ++ (ByteOrder.toLE 8 epoch.toNat).toArray ++ mix.toArray).size = 44
  rw [Array.size_append, Array.size_append, Vector.size_toArray, Vector.size_toArray,
    Vector.size_toArray]

private theorem getSeed_input_ne_drawInput (domainType : DomainType) (epoch : Epoch)
    (mix seed : Bytes32) (block : Nat) :
    (⟨domainType.toArray ++ (ByteOrder.toLE 8 epoch.toNat).toArray ++ mix.toArray⟩ : ByteArray) ≠
      drawInput seed block := by
  intro heq
  have hs := congrArg ByteArray.size heq
  rw [getSeed_input_size, size_drawInput] at hs
  exact absurd hs (by decide)


/-- Every cache entry outside the draw inputs of `seed` is preserved by a search. -/
theorem querySearch_cache_preserved_outside (preset : Preset) (fork : Fork)
    (indices : Array ValidatorIndex) (balances : Array Gwei) (order : Nat → Nat)
    (seed : Bytes32) (size : Nat) (cache : (ByteArray →ₒ Bytes32).QueryCache)
    {z : Except AccessorError (Vector ValidatorIndex size) × (ByteArray →ₒ Bytes32).QueryCache}
    -- The pair `z` lies in the support of running the oracle search from `cache`.
    (hz : z ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle
      (querySearch preset fork indices balances order seed size)).run cache))
    {x : ByteArray}
    -- The query `x` is not a draw input of `seed` below the block limit.
    (hx : ∀ b < 2 ^ 64 / drawsPerHash fork, x ≠ drawInput seed b) :
    -- The cache entry at `x` is unchanged.
    z.2 x = cache x := by
  have hdivLt : ∀ i < 2 ^ 64, i / drawsPerHash fork < 2 ^ 64 / drawsPerHash fork := by
    intro i hi
    unfold drawsPerHash
    by_cases hp : Fork.pectra ≤ fork <;> simp only [hp, ↓reduceIte] <;> omega
  exact querySearch_cache_preserved preset fork indices balances order seed size cache hz
    (fun i hi => hx _ (hdivLt i hi))

/-- Every draw input block of `seed` below the block limit is cached after a search. -/
theorem querySearch_caches_drawInput (preset : Preset) (fork : Fork)
    (indices : Array ValidatorIndex) (balances : Array Gwei) (order : Nat → Nat)
    (seed : Bytes32) (size : Nat) (cache : (ByteArray →ₒ Bytes32).QueryCache)
    {b : Nat}
    -- The block index is below the number of digest blocks for `2 ^ 64` draws.
    (hb : b < 2 ^ 64 / drawsPerHash fork)
    {z : Except AccessorError (Vector ValidatorIndex size) × (ByteArray →ₒ Bytes32).QueryCache}
    -- The pair `z` lies in the support of running the oracle search from `cache`.
    (hz : z ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle
      (querySearch preset fork indices balances order seed size)).run cache)) :
    -- The cache now stores an entry for `drawInput seed b`.
    (z.2 (drawInput seed b)).isSome = true :=
  querySearch_caches_slot preset fork indices balances order seed size cache hb hz

/-- A 44-byte epoch seed input is distinct from every 40-byte draw input. -/
theorem getSeed_input_ne_drawInput_bytes (domainType : DomainType) (epoch : Epoch)
    (mix seed : Bytes32) (block : Nat) :
    (⟨domainType.toArray ++ (ByteOrder.toLE 8 epoch.toNat).toArray ++ mix.toArray⟩ : ByteArray) ≠
      drawInput seed block :=
  getSeed_input_ne_drawInput domainType epoch mix seed block

/-- Running sequential balance-weighted searches with distinct fresh seeds obeys the union bound. -/
theorem prEvent_querySearch_run_fails_le (preset : Preset)
    (cache : (ByteArray →ₒ Bytes32).QueryCache) (m : Nat) (fork : Fin m → Fork)
    (indices : Fin m → Array ValidatorIndex) (balances : Fin m → Array Gwei)
    (order : Fin m → Nat → Nat) (size : Nat) (seed : Fin m → Bytes32)
    -- Every fork fits draw arithmetic in 64 bits.
    (hfits : ∀ k, DrawFits preset (fork k))
    -- Every fork has a positive draw cap.
    (hpos : ∀ k, 0 < drawCap preset (fork k))
    -- Every search has at least one candidate.
    (hne : ∀ k, 0 < (indices k).size)
    -- Every candidate balance is bounded by the draw cap.
    (hcap : ∀ k j, j < (indices k).size →
      ((balances k).getD (order k j) 0).toNat ≤ drawCap preset (fork k))
    -- The seeds are pairwise distinct.
    (hinj : Function.Injective seed)
    -- No draw input of any seed is in the starting cache.
    (hfresh : ∀ k b, b < 2 ^ 64 → cache (drawInput (seed k) b) = none) :
    -- The chance that any search fails is at most the sum of the single-search bounds.
    Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
      ((List.finRange m).mapM fun k =>
        querySearch preset (fork k) (indices k) (balances k) (order k) (seed k) size)).run' cache}[
      ∃ r ∈ z, r.isOk = false] ≤
      ∑ k : Fin m, (size : ℝ≥0∞) *
        (1 - ((2 : ℝ≥0∞) ^ drawBits (fork k))⁻¹) ^ ((2 ^ 64 - 1) / size) := by
  have hsum : ∀ (f : Fin m → ℝ≥0∞), ((List.finRange m).map f).sum = ∑ k : Fin m, f k := fun f => by
    rw [← Fin.sum_univ_def]
  have hnodup : ((List.finRange m).map seed).Nodup := (List.nodup_finRange m).map hinj
  have hbound := seq_list_union_bound
    (fun k : Fin m =>
      querySearch preset (fork k) (indices k) (balances k) (order k) (seed k) size)
    seed (fun k => (size : ℝ≥0∞) *
      (1 - (2 ^ drawBits (fork k) : ℝ≥0∞)⁻¹) ^ ((2 ^ 64 - 1) / size))
    (fun k c w hw x hx => querySearch_cache_preserved preset (fork k) (indices k)
      (balances k) (order k) (seed k) size c hw
      (fun i hi => hx _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)))
    (fun k c hc => by
      rw [show Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
        (querySearch preset (fork k) (indices k) (balances k) (order k) (seed k) size)).run c}[
        z.1.isOk = false] =
        Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
        (querySearch preset (fork k) (indices k) (balances k) (order k) (seed k) size)).run' c}[
        z.isOk = false] by simp [StateT.run'_eq]]
      exact prEvent_querySearch_fails_le preset (fork k) (hfits k) (hpos k) (indices k)
        (balances k) (order k) (seed k) size c (hne k) (hcap k)
        (fun i hi => hc _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)))
    (List.finRange m) cache hnodup (fun k _ b hb => hfresh k b hb)
  simpa only [hsum] using hbound

/-- Running sequential proposer searches with distinct fresh seeds obeys the union bound. -/
theorem prEvent_queryProposerSearch_run_fails_le (preset : Preset)
    (cache : (ByteArray →ₒ Bytes32).QueryCache) (m : Nat) (fork : Fin m → Fork)
    (indices : Fin m → Array ValidatorIndex) (balances : Fin m → Array Gwei)
    (order : Fin m → Nat → Nat) (seed : Fin m → Bytes32)
    -- Every fork fits draw arithmetic in 64 bits.
    (hfits : ∀ k, DrawFits preset (fork k))
    -- Every fork has a positive draw cap.
    (hpos : ∀ k, 0 < drawCap preset (fork k))
    -- Every search has at least one candidate.
    (hne : ∀ k, 0 < (indices k).size)
    -- Every candidate balance is bounded by the draw cap.
    (hcap : ∀ k j, j < (indices k).size →
      ((balances k).getD (order k j) 0).toNat ≤ drawCap preset (fork k))
    -- The seeds are pairwise distinct.
    (hinj : Function.Injective seed)
    -- No draw input of any seed is in the starting cache.
    (hfresh : ∀ k b, b < 2 ^ 64 → cache (drawInput (seed k) b) = none) :
    -- The chance that any proposer search fails is at most the sum of the single-slot bounds.
    Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
      ((List.finRange m).mapM fun k =>
        queryProposerSearch preset (fork k) (indices k) (balances k) (order k) (seed k))).run'
        cache}[∃ r ∈ z, r.isOk = false] ≤
      ∑ k : Fin m, (1 - ((2 : ℝ≥0∞) ^ drawBits (fork k))⁻¹) ^ (2 ^ 64 - 1) := by
  have hsum : ∀ (f : Fin m → ℝ≥0∞), ((List.finRange m).map f).sum = ∑ k : Fin m, f k := fun f => by
    rw [← Fin.sum_univ_def]
  have hnodup : ((List.finRange m).map seed).Nodup := (List.nodup_finRange m).map hinj
  have hbound := seq_list_union_bound
    (fun k : Fin m =>
      queryProposerSearch preset (fork k) (indices k) (balances k) (order k) (seed k))
    seed (fun k => (1 - (2 ^ drawBits (fork k) : ℝ≥0∞)⁻¹) ^ (2 ^ 64 - 1))
    (fun k c w hw x hx => queryProposerSearch_cache_preserved preset (fork k) (indices k)
      (balances k) (order k) (seed k) c hw
      (fun i hi => hx _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)))
    (fun k c hc => by
      rw [prEvent_run_proposerSearch]
      simpa using prEvent_queryProposerSearch_fails_le preset (fork k) (hfits k) (hpos k)
        (indices k) (balances k) (order k) (seed k) c (hne k) (hcap k)
        (fun i hi => hc _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)))
    (List.finRange m) cache hnodup (fun k _ b hb => hfresh k b hb)
  simpa only [hsum] using hbound

/-- Interleaved slot-seed derivation and balance-weighted searches obey the collision bound. -/
theorem prEvent_interleaved_querySearch_fails_le (preset : Preset)
    (cache : (ByteArray →ₒ Bytes32).QueryCache) (m : Nat) (fork : Fin m → Fork)
    (indices : Fin m → Array ValidatorIndex) (balances : Fin m → Array Gwei)
    (order : Fin m → Nat → Nat) (size : Nat) (epochSeed : Fin m → Bytes32) (slot : Fin m → Nat)
    (F : Finset Bytes32)
    -- Every fork fits draw arithmetic in 64 bits.
    (hfits : ∀ k, DrawFits preset (fork k))
    -- Every fork has a positive draw cap.
    (hpos : ∀ k, 0 < drawCap preset (fork k))
    -- Every search has at least one candidate.
    (hne : ∀ k, 0 < (indices k).size)
    -- Every candidate balance is bounded by the draw cap.
    (hcap : ∀ k j, j < (indices k).size →
      ((balances k).getD (order k j) 0).toNat ≤ drawCap preset (fork k))
    -- Every slot fits in 64 bits.
    (hslot : ∀ k, slot k < 2 ^ 64)
    -- The epoch-seed and slot pairs are pairwise distinct.
    (hinj : Function.Injective fun k => (epochSeed k, slot k))
    -- The forbidden prefix set contains every epoch seed.
    (hFmem : ∀ k, epochSeed k ∈ F)
    -- Every draw input outside `F` is absent from the starting cache.
    (hcacheF : ∀ s b, b < 2 ^ 64 → s ∉ F → cache (drawInput s b) = none)
    -- Every slot-seed input is absent from the starting cache.
    (hslotFresh : ∀ k, cache (drawInput (epochSeed k) (slot k)) = none) :
    -- The failure probability is bounded by the collision term plus the union bound.
    Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
      ((List.finRange m).mapM fun k =>
        liftM ((ByteArray →ₒ Bytes32).query (drawInput (epochSeed k) (slot k))) >>= fun s =>
          querySearch preset (fork k) (indices k) (balances k) (order k) s size)).run' cache}[
      ∃ r ∈ z, r.isOk = false] ≤
      ((m * F.card + m * (m - 1) / 2 : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        ∑ k : Fin m, (size : ℝ≥0∞) *
          (1 - ((2 : ℝ≥0∞) ^ drawBits (fork k))⁻¹) ^ ((2 ^ 64 - 1) / size) := by
  have hsum : ∀ (f : Fin m → ℝ≥0∞), ((List.finRange m).map f).sum = ∑ k : Fin m, f k := fun f => by
    rw [← Fin.sum_univ_def]
  have hnodup : ((List.finRange m).map fun k => (epochSeed k, slot k)).Nodup :=
    (List.nodup_finRange m).map hinj
  have hbound := interleaved_list_union_bound
    (fun (k : Fin m) s =>
      querySearch preset (fork k) (indices k) (balances k) (order k) s size)
    epochSeed slot (fun k => (size : ℝ≥0∞) *
      (1 - (2 ^ drawBits (fork k) : ℝ≥0∞)⁻¹) ^ ((2 ^ 64 - 1) / size))
    hslot
    (fun k s c w hw x hx => querySearch_cache_preserved preset (fork k) (indices k)
      (balances k) (order k) s size c hw
      (fun i hi => hx _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)))
    (fun k s c hc => by
      rw [show Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
        (querySearch preset (fork k) (indices k) (balances k) (order k) s size)).run c}[
        z.1.isOk = false] =
        Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
        (querySearch preset (fork k) (indices k) (balances k) (order k) s size)).run' c}[
        z.isOk = false] by simp [StateT.run'_eq]]
      exact prEvent_querySearch_fails_le preset (fork k) (hfits k) (hpos k) (indices k)
        (balances k) (order k) s size c (hne k) (hcap k)
        (fun i hi => hc _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)))
    (List.finRange m) cache F hnodup (fun k _ => hFmem k) (fun k _ => hslotFresh k) hcacheF
  simpa only [List.length_finRange, hsum] using hbound

/-- Interleaved slot-seed derivation and proposer searches obey the collision bound. -/
theorem prEvent_interleaved_queryProposerSearch_fails_le (preset : Preset)
    (cache : (ByteArray →ₒ Bytes32).QueryCache) (m : Nat) (fork : Fin m → Fork)
    (indices : Fin m → Array ValidatorIndex) (balances : Fin m → Array Gwei)
    (order : Fin m → Nat → Nat) (epochSeed : Fin m → Bytes32) (slot : Fin m → Nat)
    (F : Finset Bytes32)
    -- Every fork fits draw arithmetic in 64 bits.
    (hfits : ∀ k, DrawFits preset (fork k))
    -- Every fork has a positive draw cap.
    (hpos : ∀ k, 0 < drawCap preset (fork k))
    -- Every search has at least one candidate.
    (hne : ∀ k, 0 < (indices k).size)
    -- Every candidate balance is bounded by the draw cap.
    (hcap : ∀ k j, j < (indices k).size →
      ((balances k).getD (order k j) 0).toNat ≤ drawCap preset (fork k))
    -- Every slot fits in 64 bits.
    (hslot : ∀ k, slot k < 2 ^ 64)
    -- The epoch-seed and slot pairs are pairwise distinct.
    (hinj : Function.Injective fun k => (epochSeed k, slot k))
    -- The forbidden prefix set contains every epoch seed.
    (hFmem : ∀ k, epochSeed k ∈ F)
    -- Every draw input outside `F` is absent from the starting cache.
    (hcacheF : ∀ s b, b < 2 ^ 64 → s ∉ F → cache (drawInput s b) = none)
    -- Every slot-seed input is absent from the starting cache.
    (hslotFresh : ∀ k, cache (drawInput (epochSeed k) (slot k)) = none) :
    -- The failure probability is bounded by the collision term plus the union bound.
    Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
      ((List.finRange m).mapM fun k =>
        liftM ((ByteArray →ₒ Bytes32).query (drawInput (epochSeed k) (slot k))) >>= fun s =>
          queryProposerSearch preset (fork k) (indices k) (balances k) (order k) s)).run' cache}[
      ∃ r ∈ z, r.isOk = false] ≤
      ((m * F.card + m * (m - 1) / 2 : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        ∑ k : Fin m, (1 - ((2 : ℝ≥0∞) ^ drawBits (fork k))⁻¹) ^ (2 ^ 64 - 1) := by
  have hsum : ∀ (f : Fin m → ℝ≥0∞), ((List.finRange m).map f).sum = ∑ k : Fin m, f k := fun f => by
    rw [← Fin.sum_univ_def]
  have hnodup : ((List.finRange m).map fun k => (epochSeed k, slot k)).Nodup :=
    (List.nodup_finRange m).map hinj
  have hbound := interleaved_list_union_bound
    (fun (k : Fin m) s =>
      queryProposerSearch preset (fork k) (indices k) (balances k) (order k) s)
    epochSeed slot (fun k => (1 - (2 ^ drawBits (fork k) : ℝ≥0∞)⁻¹) ^ (2 ^ 64 - 1))
    hslot
    (fun k s c w hw x hx => queryProposerSearch_cache_preserved preset (fork k) (indices k)
      (balances k) (order k) s c hw
      (fun i hi => hx _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)))
    (fun k s c hc => by
      rw [prEvent_run_proposerSearch]
      simpa using prEvent_queryProposerSearch_fails_le preset (fork k) (hfits k) (hpos k)
        (indices k) (balances k) (order k) s c (hne k) (hcap k)
        (fun i hi => hc _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hi)))
    (List.finRange m) cache F hnodup (fun k _ => hFmem k) (fun k _ => hslotFresh k) hcacheF
  simpa only [List.length_finRange, hsum] using hbound

end EthLib.Consensus
