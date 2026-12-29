module

public import EthLib.Consensus.Proofs.Accessors.ProposerRandomOracle

/-!
# Proofs: random-oracle bounds for runs of balance-weighted and proposer searches

Several searches share one cached random oracle, and their failure bounds add up over the run.

When each search takes the oracle's answer for its slot as its seed, a collision term is added.

The seed of a slot and a draw both hash a 32-byte seed and an 8-byte number, so inputs can be equal.

The searches have the shape of the proposer, of sync committees and of the timeliness committee.

The proposer runs from Phase 0 to Electra, sync committees from Altair, and the committee at Gloas.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base OracleComp OracleSpec ENNReal

/-- Every query of a list of computations satisfies a predicate when each one's queries do. -/
private theorem allQueriesSatisfy_mapM {ι α β : Type} {spec : OracleSpec ι}
    {P : ι → Prop} {f : α → OracleComp spec β} {L : List α}
    (each : ∀ a ∈ L, (f a).AllQueriesSatisfy P) :
    (L.mapM f).AllQueriesSatisfy P := by
  induction L with
  | nil => exact allQueriesSatisfy_pure _ P
  | cons a L ih =>
    rw [List.mapM_cons]
    refine allQueriesSatisfy_bind (each a List.mem_cons_self) fun _ =>
      allQueriesSatisfy_bind (ih fun b hb => each b (List.mem_cons_of_mem a hb)) fun _ =>
        allQueriesSatisfy_pure _ P

/-- The first `n` draws of a seed query only its draw inputs, one per block of draws. -/
private theorem allQueriesSatisfy_queryDraws (preset : Preset) (fork : Base.Fork)
    (seed : Bytes32) (balance : Nat → Gwei) (n : Nat) :
    (queryDraws preset fork seed balance n).AllQueriesSatisfy
      (fun x => ∃ i < n, x = drawInput seed (i / drawsPerHash fork)) := by
  refine allQueriesSatisfy_mapM fun i hi => ?_
  unfold queryProposerDraw
  exact (allQueriesSatisfy_map_iff _ _ _).mpr
    ((allQueriesSatisfy_query_iff _ _).mpr ⟨i, List.mem_range.mp hi, rfl⟩)

/-- The block of a draw below `2^64` is below `2^64` divided by the draws per hash. -/
private theorem div_drawsPerHash_lt (fork : Base.Fork) {i : Nat} (small : i < 2 ^ 64) :
    i / drawsPerHash fork < 2 ^ 64 / drawsPerHash fork := by
  unfold drawsPerHash
  split <;> omega

/-- A map of the `2^64` draws of a seed keeps the cache outside the draw inputs of the seed.

Both the balance-weighted search and the proposer search have this form. -/
private theorem map_queryDraws_cache_eq {β : Type} (result : List (Except AccessorError Bool) → β)
    (preset : Preset) (fork : Base.Fork) (seed : Bytes32) (balance : Nat → Gwei)
    (cache : (ByteArray →ₒ Bytes32).QueryCache) {z : β × (ByteArray →ₒ Bytes32).QueryCache}
    (reached : z ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle
      (result <$> queryDraws preset fork seed balance (2 ^ 64))).run cache))
    {x : ByteArray} (outside : ∀ b < 2 ^ 64 / drawsPerHash fork, x ≠ drawInput seed b) :
    z.2 x = cache x := by
  rw [simulateQ_map, StateT.run_map, support_map] at reached
  obtain ⟨w, hw, rfl⟩ := reached
  refine cache_apply_eq_of_mem_support_run_randomOracle
    (allQueriesSatisfy_queryDraws preset fork seed balance (2 ^ 64)) hw ?_
  rintro ⟨i, hi, rfl⟩
  exact outside _ (div_drawsPerHash_lt fork hi) rfl

/-- The chance that a step fails is the same whether or not the final cache is kept. -/
private theorem prEvent_run_fails_eq {γ : Type}
    (oa : OracleComp (ByteArray →ₒ Bytes32) (Except AccessorError γ))
    (cache : (ByteArray →ₒ Bytes32).QueryCache) :
    Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle oa).run cache}[z.1.isOk = false] =
      Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle oa).run' cache}[
        z.isOk = false] := by
  simp only [StateT.run'_eq, prEvent_map]

/-- An event, or a later one of chance at most `ε` outside it, has chance at most its own plus `ε`.

The later event is bounded after each draw that the first event misses. -/
private theorem prEvent_bind_or_le {α β : Type} (mx : ProbComp α) (my : α → ProbComp β)
    (P : α → Prop) (Q : β → Prop) (ε : ℝ≥0∞)
    (later : ∀ x ∈ support mx, ¬P x → Pr{let y ← my x}[Q y] ≤ ε) :
    Pr{let p ← (do let x ← mx; let y ← my x; pure (x, y))}[P p.1 ∨ Q p.2] ≤
      Pr{let x ← mx}[P x] + ε :=
  prEvent_bind_le_prEvent_add_of_support mx _ P _ fun x hx hpx => by
    simpa [hpx] using later x hx hpx

/-- A uniform 32-byte value lies in a set `F` with chance `|F| / 2^256`. -/
private theorem prEvent_uniformSample_bytes32_mem (F : Finset Bytes32) :
    Pr{let s ← $ᵗ Bytes32}[s ∈ F] = (F.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  have card : Fintype.card Bytes32 = 2 ^ 256 := by
    have byte : Fintype.card UInt8 = 256 := by
      rw [Fintype.card_congr (Equiv.ofBijective (fun x : UInt8 => x.toFin)
        ⟨fun a b h => UInt8.toFin_inj.mp h, fun f => ⟨UInt8.ofFin f, rfl⟩⟩), Fintype.card_fin]
    rw [Fintype.card_congr (arrayVectorEquivFin UInt8 32), Fintype.card_fun, Fintype.card_fin,
      byte]
    norm_num
  rw [SampleableType.prEvent_uniformSample, card, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Steps with distinct seeds and fresh draw inputs fail with chance at most their summed bounds. -/
private theorem prEvent_mapM_fails_le {α γ : Type}
    (step : α → OracleComp (ByteArray →ₒ Bytes32) (Except AccessorError γ))
    (seedOf : α → Bytes32) (limitOf : α → Nat) (boundOf : α → ℝ≥0∞)
    -- Each step reads draw inputs of its seed below its limit, which is at most `2^64`.
    (limitLe : ∀ a, limitOf a ≤ 2 ^ 64)
    -- Each step keeps the cache outside those draw inputs.
    (keeps : ∀ a (c : (ByteArray →ₒ Bytes32).QueryCache) z,
      z ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a)).run c) →
      ∀ x, (∀ b < limitOf a, x ≠ drawInput (seedOf a) b) → z.2 x = c x)
    -- Each step fails with chance at most its bound when those draw inputs are fresh.
    (stepLe : ∀ a (c : (ByteArray →ₒ Bytes32).QueryCache),
      (∀ b < limitOf a, c (drawInput (seedOf a) b) = none) →
      Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a)).run' c}[
        z.isOk = false] ≤ boundOf a)
    (L : List α) (cache : (ByteArray →ₒ Bytes32).QueryCache)
    -- The seeds of the steps are pairwise distinct.
    (distinct : (L.map seedOf).Nodup)
    -- No draw input of a seed below the limit of its step is in the starting cache.
    (fresh : ∀ a ∈ L, ∀ b < limitOf a, cache (drawInput (seedOf a) b) = none) :
    -- The chance that some step fails is at most the sum of their bounds.
    Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle (L.mapM step)).run' cache}[
      ∃ r ∈ z, r.isOk = false] ≤ (L.map boundOf).sum := by
  induction L generalizing cache with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rw [List.map_cons, List.sum_cons, List.mapM_cons]
    have first := (prEvent_run_fails_eq (step a) cache).trans_le
      (stepLe a cache (fresh a List.mem_cons_self))
    -- After the first step, the draw inputs of the other seeds are still fresh.
    have rest : ∀ w1 ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a)).run cache),
        ¬(w1.1.isOk = false) →
        Pr{let y ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle (L.mapM step)).run w1.2}[
          ∃ r ∈ y.1, r.isOk = false] ≤ (L.map boundOf).sum := by
      intro w1 hw1 _
      have fresh' : ∀ a' ∈ L, ∀ b < limitOf a', w1.2 (drawInput (seedOf a') b) = none := by
        intro a' ha' b hb
        have hne : seedOf a' ≠ seedOf a := fun heq =>
          distinct.1 (heq ▸ List.mem_map_of_mem ha')
        rw [keeps a cache w1 hw1 _ fun b' hb' heq => hne ((drawInput_eq_iff
          (hb.trans_le (limitLe a')) (hb'.trans_le (limitLe a))).mp heq).1]
        exact fresh a' (List.mem_cons_of_mem a ha') b hb
      simpa [StateT.run'_eq, prEvent_map] using ih w1.2 distinct.2 fresh'
    refine (le_of_eq ?_).trans ((prEvent_bind_or_le
      ((simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a)).run cache)
      (fun x => (simulateQ (ByteArray →ₒ Bytes32).randomOracle (L.mapM step)).run x.2)
      (fun x => x.1.isOk = false) (fun y => ∃ r ∈ y.1, r.isOk = false)
      (L.map boundOf).sum rest).trans (add_le_add first le_rfl))
    simp only [StateT.run'_eq, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      prEvent_map]
    let : MeasurableSpace (Except AccessorError γ × (ByteArray →ₒ Bytes32).QueryCache) := ⊤
    let : MeasurableSpace (List (Except AccessorError γ) × (ByteArray →ₒ Bytes32).QueryCache) := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr fun x => ?_
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr fun y => ?_
    simp

/-- Steps that first ask the oracle for their seed fail with chance at most a collision term more.

The term is added to the sum of the bounds of the steps. -/
private theorem prEvent_interleaved_mapM_fails_le {α γ : Type}
    (step : α → Bytes32 → OracleComp (ByteArray →ₒ Bytes32) (Except AccessorError γ))
    (epochSeedOf : α → Bytes32) (slotOf : α → Nat) (limitOf : α → Nat) (boundOf : α → ℝ≥0∞)
    -- Every slot fits in 64 bits.
    (slotLt : ∀ a, slotOf a < 2 ^ 64)
    -- Each step reads draw inputs of its seed below its limit, which is at most `2^64`.
    (limitLe : ∀ a, limitOf a ≤ 2 ^ 64)
    -- Each step keeps the cache outside those draw inputs.
    (keeps : ∀ a s (c : (ByteArray →ₒ Bytes32).QueryCache) z,
      z ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a s)).run c) →
      ∀ x, (∀ b < limitOf a, x ≠ drawInput s b) → z.2 x = c x)
    -- Each step fails with chance at most its bound when those draw inputs are fresh.
    (stepLe : ∀ a s (c : (ByteArray →ₒ Bytes32).QueryCache),
      (∀ b < limitOf a, c (drawInput s b) = none) →
      Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a s)).run' c}[
        z.isOk = false] ≤ boundOf a)
    (L : List α) (cache : (ByteArray →ₒ Bytes32).QueryCache) (F : Finset Bytes32)
    -- The pairs of epoch seed and slot are pairwise distinct.
    (distinct : (L.map fun a => (epochSeedOf a, slotOf a)).Nodup)
    -- The set `F` holds every epoch seed.
    (inF : ∀ a ∈ L, epochSeedOf a ∈ F)
    -- The input hashed for the seed of each slot is not in the starting cache.
    (slotFresh : ∀ a ∈ L, cache (drawInput (epochSeedOf a) (slotOf a)) = none)
    -- No draw input of a seed outside `F` that a step would read is in the starting cache.
    (outsideFresh : ∀ a ∈ L, ∀ s ∉ F, ∀ b < limitOf a, cache (drawInput s b) = none) :
    -- The chance that some step fails, each step first asking for its seed.
    Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle (L.mapM fun a => do
      let s ← liftM ((ByteArray →ₒ Bytes32).query (drawInput (epochSeedOf a) (slotOf a)))
      step a s)).run' cache}[∃ r ∈ z, r.isOk = false] ≤
      -- The collision term for `n` steps, `(n * |F| + C(n, 2)) / 2^256`.
      ((L.length * F.card + L.length.choose 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        -- The sum of the bounds of the steps.
        (L.map boundOf).sum := by
  induction L generalizing cache F with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    have below : ∀ a', ∀ b < limitOf a', b < 2 ^ 64 := fun a' _ hb => hb.trans_le (limitLe a')
    have haF : epochSeedOf a ∈ F := inF a List.mem_cons_self
    let restComp : OracleComp (ByteArray →ₒ Bytes32) (List (Except AccessorError γ)) :=
      L.mapM fun a' => do
        let s ← liftM ((ByteArray →ₒ Bytes32).query (drawInput (epochSeedOf a') (slotOf a')))
        step a' s
    let tailBound : ℝ≥0∞ :=
      ((L.length * (F.card + 1) + L.length.choose 2 : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) +
        (L.map boundOf).sum
    let innerComp (s : Bytes32) :
        ProbComp ((Except AccessorError γ × (ByteArray →ₒ Bytes32).QueryCache) ×
          (List (Except AccessorError γ) × (ByteArray →ₒ Bytes32).QueryCache)) := do
      let w1 ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a s)).run
        (cache.cacheQuery (drawInput (epochSeedOf a) (slotOf a)) s)
      let w2 ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle restComp).run w1.2
      pure (w1, w2)
    -- The bad event is a seed in `F`; outside it, the step and the rest have fresh draw inputs.
    have houter : Pr{let p ← (do let s ← $ᵗ Bytes32; let q ← innerComp s; pure (s, q))}[
        p.1 ∈ F ∨ (p.2.1.1.isOk = false ∨ ∃ r ∈ p.2.2.1, r.isOk = false)] ≤
        Pr{let s ← $ᵗ Bytes32}[s ∈ F] + (boundOf a + tailBound) := by
      refine prEvent_bind_or_le ($ᵗ Bytes32) innerComp (fun s => s ∈ F)
        (fun q => q.1.1.isOk = false ∨ ∃ r ∈ q.2.1, r.isOk = false) (boundOf a + tailBound) ?_
      intro s _ hsNotF
      let c1 := cache.cacheQuery (drawInput (epochSeedOf a) (slotOf a)) s
      have hsNeA : s ≠ epochSeedOf a := fun heq => hsNotF (heq ▸ haF)
      have hc1Fresh : ∀ b < limitOf a, c1 (drawInput s b) = none := by
        intro b hb
        have hne : drawInput s b ≠ drawInput (epochSeedOf a) (slotOf a) := fun heq =>
          hsNeA ((drawInput_eq_iff (below a b hb) (slotLt a)).mp heq).1
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
        exact outsideFresh a List.mem_cons_self s hsNotF b hb
      have hstepS := (prEvent_run_fails_eq (step a s) c1).trans_le (stepLe a s c1 hc1Fresh)
      have hrest : ∀ w1 ∈ support ((simulateQ (ByteArray →ₒ Bytes32).randomOracle
          (step a s)).run c1),
          ¬(w1.1.isOk = false) →
          Pr{let w2 ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle restComp).run w1.2}[
            ∃ r ∈ w2.1, r.isOk = false] ≤ tailBound := by
        intro w1 hw1 _
        have hcardIns : (insert s F).card = F.card + 1 := Finset.card_insert_of_notMem hsNotF
        have hF' : ∀ a' ∈ L, epochSeedOf a' ∈ insert s F := fun a' ha' =>
          Finset.mem_insert_of_mem (inF a' (List.mem_cons_of_mem a ha'))
        have hslotFresh' : ∀ a' ∈ L, w1.2 (drawInput (epochSeedOf a') (slotOf a')) = none := by
          intro a' ha'
          have hneS : epochSeedOf a' ≠ s := fun heq =>
            hsNotF (heq ▸ inF a' (List.mem_cons_of_mem a ha'))
          rw [keeps a s c1 w1 hw1 _ fun b hb heq =>
            hneS ((drawInput_eq_iff (slotLt a') (below a b hb)).mp heq).1]
          have hneA : drawInput (epochSeedOf a') (slotOf a') ≠
              drawInput (epochSeedOf a) (slotOf a) := fun heq => by
            obtain ⟨h1, h2⟩ := (drawInput_eq_iff (slotLt a') (slotLt a)).mp heq
            have pair : (epochSeedOf a', slotOf a') = (epochSeedOf a, slotOf a) := Prod.ext h1 h2
            exact distinct.1 (pair ▸ List.mem_map_of_mem ha')
          rw [QueryCache.cacheQuery_of_ne _ _ hneA]
          exact slotFresh a' (List.mem_cons_of_mem a ha')
        have hcacheFresh' : ∀ a' ∈ L, ∀ s' ∉ insert s F, ∀ b < limitOf a',
            w1.2 (drawInput s' b) = none := by
          intro a' ha' s' hs'Not b hb
          have hs'NeS : s' ≠ s := fun heq => hs'Not (heq ▸ Finset.mem_insert_self s F)
          have hs'NotF : s' ∉ F := fun hm => hs'Not (Finset.mem_insert_of_mem hm)
          rw [keeps a s c1 w1 hw1 _ fun b' hb' heq =>
            hs'NeS ((drawInput_eq_iff (below a' b hb) (below a b' hb')).mp heq).1]
          have hneA : drawInput s' b ≠ drawInput (epochSeedOf a) (slotOf a) := fun heq =>
            hs'NotF (((drawInput_eq_iff (below a' b hb) (slotLt a)).mp heq).1 ▸ haF)
          rw [QueryCache.cacheQuery_of_ne _ _ hneA]
          exact outsideFresh a' (List.mem_cons_of_mem a ha') s' hs'NotF b hb
        have hrec := ih w1.2 (insert s F) distinct.2 hF' hslotFresh' hcacheFresh'
        rw [hcardIns] at hrec
        simpa [StateT.run'_eq, prEvent_map, tailBound, restComp] using hrec
      exact (prEvent_bind_or_le
        ((simulateQ (ByteArray →ₒ Bytes32).randomOracle (step a s)).run c1)
        (fun w1 => (simulateQ (ByteArray →ₒ Bytes32).randomOracle restComp).run w1.2)
        (fun w1 => w1.1.isOk = false) (fun w2 => ∃ r ∈ w2.1, r.isOk = false) tailBound hrest).trans
        (add_le_add hstepS le_rfl)
    -- The run is the uniform answer for the slot seed, then the step and the rest.
    have hmono : Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
        ((a :: L).mapM fun a' => do
          let s ← liftM ((ByteArray →ₒ Bytes32).query (drawInput (epochSeedOf a') (slotOf a')))
          step a' s)).run' cache}[∃ r ∈ z, r.isOk = false] ≤
        Pr{let p ← (do let s ← $ᵗ Bytes32; let q ← innerComp s; pure (s, q))}[
          p.1 ∈ F ∨ (p.2.1.1.isOk = false ∨ ∃ r ∈ p.2.2.1, r.isOk = false)] := by
      simp only [List.mapM_cons, StateT.run'_eq, simulateQ_bind, simulateQ_pure,
        simulateQ_spec_query, StateT.run_bind, StateT.run_pure, randomOracle.run_eq,
        slotFresh a List.mem_cons_self, prEvent_map, innerComp, restComp, bind_assoc, pure_bind]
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
    -- The count `n * |F| + C(n, 2)` grows by `|F| + n` with the step: `C(n + 1, 2) = n + C(n, 2)`.
    have htri : F.card + (L.length * (F.card + 1) + L.length.choose 2) =
        (L.length + 1) * F.card + (L.length + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    rw [← htri, Nat.cast_add _ (L.length * (F.card + 1) + L.length.choose 2), ENNReal.add_div]
    ac_rfl

/-- Balance-weighted searches with distinct seeds and uncached draws fail at most with their bounds.

Each bound is `n * (1 - 2^-b)^⌊(2^64 - 1) / n⌋`, for `n` members and `b` bits per draw. -/
theorem prEvent_querySearch_run_fails_le (preset : Preset)
    (cache : (ByteArray →ₒ Bytes32).QueryCache) (m : Nat) (fork : Fin m → Base.Fork)
    (indices : Fin m → Array ValidatorIndex) (balances : Fin m → Array Gwei)
    (order : Fin m → Nat → Nat) (size : Nat) (seed : Fin m → Bytes32)
    -- The products of a draw fit in 64 bits, and the shuffle has at most 256 rounds, unused here.
    (fits : ∀ k, DrawFits preset (fork k))
    -- Every fork has a positive draw cap.
    (positive : ∀ k, 0 < drawCap preset (fork k))
    -- Every search has at least one candidate.
    (nonempty : ∀ k, 0 < (indices k).size)
    -- Every balance read is at most the draw cap.
    (capped : ∀ k, ∀ j < (indices k).size,
      ((balances k).getD (order k j) 0).toNat ≤ drawCap preset (fork k))
    -- The seeds are pairwise distinct.
    (distinct : Function.Injective seed)
    -- No draw input of a seed is in the starting cache, below block `2^64 / k` for `k` per hash.
    (fresh : ∀ k, ∀ b < 2 ^ 64 / drawsPerHash (fork k), cache (drawInput (seed k) b) = none) :
    -- The chance that some search fails, the searches run in order from that cache.
    Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
      ((List.finRange m).mapM fun k =>
        querySearch preset (fork k) (indices k) (balances k) (order k) (seed k) size)).run' cache}[
      ∃ r ∈ z, r.isOk = false] ≤
      -- That chance is at most the sum of the bounds of the single searches.
      ∑ k : Fin m, (size : ℝ≥0∞) *
        (1 - (2 ^ drawBits (fork k) : ℝ≥0∞)⁻¹) ^ ((2 ^ 64 - 1) / size) := by
  rw [Fin.sum_univ_def]
  exact prEvent_mapM_fails_le
    (fun k => querySearch preset (fork k) (indices k) (balances k) (order k) (seed k) size) seed
    (fun k => 2 ^ 64 / drawsPerHash (fork k)) _
    (fun _ => Nat.div_le_self _ _)
    (fun k c _ hw _ outside => map_queryDraws_cache_eq _ preset (fork k) (seed k) _ c hw outside)
    (fun k c hc => prEvent_querySearch_fails_le preset (fork k) (fits k) (positive k) (indices k)
      (balances k) (order k) (seed k) size c (nonempty k) (capped k)
      fun i hi => hc _ (div_drawsPerHash_lt (fork k) hi))
    (List.finRange m) cache ((List.nodup_finRange m).map distinct)
    (fun k _ => fresh k)

/-- Searches seeded by the oracle's answer for their slot add a collision term to their bounds.

For `m` searches, the term is `(m * |F| + C(m, 2)) / 2^256`.

`F` holds the epoch seeds and every seed with a draw input in the cache. -/
theorem prEvent_interleaved_querySearch_fails_le (preset : Preset)
    (cache : (ByteArray →ₒ Bytes32).QueryCache) (m : Nat) (fork : Fin m → Base.Fork)
    (indices : Fin m → Array ValidatorIndex) (balances : Fin m → Array Gwei)
    -- The order of the candidates may depend on the seed, as a shuffle does.
    (order : Fin m → Bytes32 → Nat → Nat) (size : Nat)
    (epochSeed : Fin m → Bytes32) (slot : Fin m → Nat) (F : Finset Bytes32)
    -- The products of a draw fit in 64 bits, and the shuffle has at most 256 rounds, unused here.
    (fits : ∀ k, DrawFits preset (fork k))
    -- Every fork has a positive draw cap.
    (positive : ∀ k, 0 < drawCap preset (fork k))
    -- Every search has at least one candidate.
    (nonempty : ∀ k, 0 < (indices k).size)
    -- Every balance read is at most the draw cap, for every seed.
    (capped : ∀ k s, ∀ j < (indices k).size,
      ((balances k).getD (order k s j) 0).toNat ≤ drawCap preset (fork k))
    -- Every slot fits in 64 bits.
    (slotLt : ∀ k, slot k < 2 ^ 64)
    -- The pairs of epoch seed and slot are pairwise distinct.
    (distinct : Function.Injective fun k => (epochSeed k, slot k))
    -- The set `F` holds every epoch seed.
    (epochSeedMem : ∀ k, epochSeed k ∈ F)
    -- No draw input of a seed outside `F` is in the cache, below block `2^64 / k` for `k` per hash.
    (freshOutside : ∀ k, ∀ s ∉ F, ∀ b < 2 ^ 64 / drawsPerHash (fork k),
      cache (drawInput s b) = none)
    -- The input hashed for the seed of each slot is not in the starting cache.
    (slotFresh : ∀ k, cache (drawInput (epochSeed k) (slot k)) = none) :
    -- Search `k` first asks for the hash of its epoch seed and its slot as 8 bytes, 40 bytes.
    --
    -- The seed of a slot hashes those bytes: Phase 0, §`get_beacon_proposer_index`.
    --
    -- The payload timeliness committee does so per slot: Gloas, §New `compute_ptc`.
    --
    -- Gloas proposers hash those bytes too, all seeds first: §Modified `compute_proposer_indices`.
    Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
      ((List.finRange m).mapM fun k =>
        liftM ((ByteArray →ₒ Bytes32).query (drawInput (epochSeed k) (slot k))) >>= fun s =>
          querySearch preset (fork k) (indices k) (balances k) (order k s) s size)).run' cache}[
      ∃ r ∈ z, r.isOk = false] ≤
      -- The collision term: a new seed in `F` or equal to an earlier seed.
      ((m * F.card + m.choose 2 : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        -- The sum of the bounds of the single searches.
        ∑ k : Fin m, (size : ℝ≥0∞) *
          (1 - (2 ^ drawBits (fork k) : ℝ≥0∞)⁻¹) ^ ((2 ^ 64 - 1) / size) := by
  rw [Fin.sum_univ_def]
  simpa only [List.length_finRange] using prEvent_interleaved_mapM_fails_le
    (fun k s => querySearch preset (fork k) (indices k) (balances k) (order k s) s size)
    epochSeed slot (fun k => 2 ^ 64 / drawsPerHash (fork k)) _ slotLt (fun _ => Nat.div_le_self _ _)
    (fun k s c _ hw _ outside => map_queryDraws_cache_eq _ preset (fork k) s _ c hw outside)
    (fun k s c hc => prEvent_querySearch_fails_le preset (fork k) (fits k) (positive k)
      (indices k) (balances k) (order k s) s size c (nonempty k) (capped k s)
      fun i hi => hc _ (div_drawsPerHash_lt (fork k) hi))
    (List.finRange m) cache F ((List.nodup_finRange m).map distinct) (fun k _ => epochSeedMem k)
    (fun k _ => slotFresh k) (fun k _ => freshOutside k)

/-- Proposer searches seeded by the oracle's answer for their slot add a collision term.

For `m` searches, the term `(m * |F| + C(m, 2)) / 2^256` adds to the sum of their bounds. -/
theorem prEvent_interleaved_queryProposerSearch_fails_le (preset : Preset)
    (cache : (ByteArray →ₒ Bytes32).QueryCache) (m : Nat) (fork : Fin m → Base.Fork)
    (indices : Fin m → Array ValidatorIndex) (balances : Fin m → Array Gwei)
    -- The order of the candidates may depend on the seed, as a shuffle does.
    (order : Fin m → Bytes32 → Nat → Nat)
    (epochSeed : Fin m → Bytes32) (slot : Fin m → Nat) (F : Finset Bytes32)
    -- The products of a draw fit in 64 bits, and the shuffle has at most 256 rounds, unused here.
    (fits : ∀ k, DrawFits preset (fork k))
    -- Every fork has a positive draw cap.
    (positive : ∀ k, 0 < drawCap preset (fork k))
    -- Every search has at least one candidate.
    (nonempty : ∀ k, 0 < (indices k).size)
    -- Every balance read is at most the draw cap, for every seed.
    (capped : ∀ k s, ∀ j < (indices k).size,
      ((balances k).getD (order k s j) 0).toNat ≤ drawCap preset (fork k))
    -- Every slot fits in 64 bits.
    (slotLt : ∀ k, slot k < 2 ^ 64)
    -- The pairs of epoch seed and slot are pairwise distinct.
    (distinct : Function.Injective fun k => (epochSeed k, slot k))
    -- The set `F` holds every epoch seed.
    (epochSeedMem : ∀ k, epochSeed k ∈ F)
    -- No draw input of a seed outside `F` is in the cache, below block `2^64 / k` for `k` per hash.
    (freshOutside : ∀ k, ∀ s ∉ F, ∀ b < 2 ^ 64 / drawsPerHash (fork k),
      cache (drawInput s b) = none)
    -- The input hashed for the seed of each slot is not in the starting cache.
    (slotFresh : ∀ k, cache (drawInput (epochSeed k) (slot k)) = none) :
    -- Search `k` first asks for the hash of its epoch seed and its slot as 8 bytes, 40 bytes.
    --
    -- The seed of a slot hashes those bytes: Phase 0, §`get_beacon_proposer_index`.
    --
    -- Fulu hashes the same bytes, all seeds of an epoch first: §New `compute_proposer_indices`.
    Pr{let z ← (simulateQ (ByteArray →ₒ Bytes32).randomOracle
      ((List.finRange m).mapM fun k =>
        liftM ((ByteArray →ₒ Bytes32).query (drawInput (epochSeed k) (slot k))) >>= fun s =>
          queryProposerSearch preset (fork k) (indices k) (balances k) (order k s) s)).run'
        cache}[∃ r ∈ z, r.isOk = false] ≤
      -- The collision term: a new seed in `F` or equal to an earlier seed.
      ((m * F.card + m.choose 2 : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
        -- The sum of the bounds of the single proposer searches.
        ∑ k : Fin m, (1 - (2 ^ drawBits (fork k) : ℝ≥0∞)⁻¹) ^ (2 ^ 64 - 1) := by
  rw [Fin.sum_univ_def]
  simpa only [List.length_finRange] using prEvent_interleaved_mapM_fails_le
    (fun k s => queryProposerSearch preset (fork k) (indices k) (balances k) (order k s) s)
    epochSeed slot (fun k => 2 ^ 64 / drawsPerHash (fork k)) _ slotLt (fun _ => Nat.div_le_self _ _)
    (fun k s c _ hw _ outside => map_queryDraws_cache_eq _ preset (fork k) s _ c hw outside)
    (fun k s c hc => prEvent_queryProposerSearch_fails_le preset (fork k) (fits k) (positive k)
      (indices k) (balances k) (order k s) s c (nonempty k) (capped k s)
      fun i hi => hc _ (div_drawsPerHash_lt (fork k) hi))
    (List.finRange m) cache F ((List.nodup_finRange m).map distinct) (fun k _ => epochSeedMem k)
    (fun k _ => slotFresh k) (fun k _ => freshOutside k)

end EthLib.Consensus
