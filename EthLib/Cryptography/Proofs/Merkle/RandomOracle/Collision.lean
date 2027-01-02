module

public import EthLib.Cryptography.Proofs.Merkle.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Classical random-oracle collision bounds

A random oracle is a uniformly random function, chosen once for every party.

Source: Bellare and Rogaway, ["Random Oracles are Practical"][ro], CCS 1993, section 2, "Oracles".

The oracle here samples each new input uniformly and remembers its answer.

These are ideal-oracle statements, not claims about the structure of a concrete hash.

## Words used here

- The cache is the table of inputs the oracle has answered so far, with their answers.
- The query budget `q` bounds the oracle calls of a computation, repeated inputs included.
- Private uniform sampling is the computation's own randomness, which makes no oracle call.
- A witness is covered when both inputs it names are in the cache, with the oracle's answers.

[ro]: https://cseweb.ucsd.edu/~mihir/papers/ro.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Merkle.RandomOracle

open OracleComp OracleSpec ENNReal

variable {D R α : Type} [DecidableEq D]

/-- Two different queried inputs have the same cached answer.

This is a collision of the oracle, not of the Merkle node hash.

The theorems below turn a Merkle collision into one of these. -/
def Collision (c : (D →ₒ R).QueryCache) : Prop :=
  ∃ x y r, x ≠ y ∧ c x = some r ∧ c y = some r

omit [DecidableEq D] in
/-- Two different inputs with one answer of a table are a collision of a cache that holds both. -/
theorem collision_of_cached {c : (D →ₒ R).QueryCache} {f : QueryImpl (D →ₒ R) Id} {a b : D}
    (hdistinct : a ≠ b) (hequal : f a = f b)
    -- The cache gives both inputs the answers of the table.
    (ha : c a = some (f a)) (hb : c b = some (f b)) :
    Collision c :=
  ⟨a, b, f a, hdistinct, ha, hb.trans (congrArg some hequal.symm)⟩

/-- A fresh answer can create a collision only by matching an old answer.

So a fresh query creates a collision with probability at most the cache size over `N`. -/
theorem collision_cacheQuery {c : (D →ₒ R).QueryCache} {t : D} {u : R}
    (hc : ¬ Collision c) (_ht : c t = none) :
    Collision (c.cacheQuery t u) → u ∈ Sigma.snd '' c.toSet := by
  rintro ⟨x, y, r, hxy, hx, hy⟩
  -- One of the two colliding inputs must be the new input `t`.
  by_cases hxt : x = t
  · -- The new answer `u` equals the old answer for `y`.
    subst x
    have hyr : c y = some r := by
      rwa [QueryCache.cacheQuery_of_ne _ _ (Ne.symm hxy)] at hy
    have hur : u = r := by simpa using hx
    exact ⟨⟨y, r⟩, hyr, hur.symm⟩
  · rw [QueryCache.cacheQuery_of_ne _ _ hxt] at hx
    by_cases hyt : y = t
    · -- The new answer `u` equals the old answer for `x`.
      subst y
      have hur : u = r := by simpa using hy
      exact ⟨⟨x, r⟩, hx, hur.symm⟩
    · -- Neither input is new, so the collision was already in the old cache.
      rw [QueryCache.cacheQuery_of_ne _ _ hyt] at hy
      exact (hc ⟨x, y, r, hxy, hx, hy⟩).elim

/-- From a cache without collision, a fresh answer at a new input makes a collision rarely.

Its chance is at most the size of the cache over `|R|`. -/
theorem prEvent_collision_cacheQuery_le [SampleableType R] {c : (D →ₒ R).QueryCache} {t : D}
    (hc : ¬ Collision c) (ht : c t = none) :
    Pr{let u ← $ᵗ R}[Collision (c.cacheQuery t u)] ≤ QueryCache.enncard c / Nat.card R :=
  calc
    _ ≤ Pr{let u ← $ᵗ R}[u ∈ Sigma.snd '' c.toSet] :=
      prEvent_mono _ _ _ fun _ h => collision_cacheQuery hc ht h
    _ ≤ _ := by
      let : MeasurableSpace R := ⊤
      rw [prEvent_eq_evalDist_of_discrete]
      apply (SampleableType.evalDist_uniformSample_le_encard_div _).trans
      gcongr
      exact ENat.toENNReal_le.mpr (Set.encard_image_le _ _)

/-- The birthday bound: `q` oracle queries find a collision with probability at most `q * (q / N)`.

The computation is adaptive: each query may depend on the answers before it.

Here `N = Nat.card R`, private uniform sampling is not counted, and the initial cache is empty.

This gives `q^2 / (2N)`, for `N` possible answers.

It exceeds the standard bound `q(q - 1) / (2N)` by the factor `q / (q - 1)`.
-/
theorem prEvent_collision_le [SampleableType R]
    (oa : OracleComp (unifSpec + (D →ₒ R)) α) {q : Nat}
    (hq : IsQueryBoundP oa (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ (D →ₒ R).romImpl oa).run ∅}[Collision z.2] ≤
      (q : ℝ≥0∞) ^ 2 / (2 * Nat.card R) := by
  classical
  have hN0 : (Nat.card R : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.card_pos.ne' : Nat.card R ≠ 0)
  -- The quadratic potential absorbs each fresh-answer charge `n / N`.
  have hpot (n : ℝ≥0∞) :
      n / Nat.card R + n ^ 2 / (2 * Nat.card R) ≤ (n + 1) ^ 2 / (2 * Nat.card R) := by
    have h2n : n / Nat.card R = (2 * n) / (2 * Nat.card R) :=
      (ENNReal.mul_div_mul_left n (Nat.card R : ℝ≥0∞)
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).symm
    have hadd : (2 * n + n ^ 2) / (2 * Nat.card R) =
        2 * n / (2 * Nat.card R) + n ^ 2 / (2 * Nat.card R) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]
    rw [h2n, ← hadd]
    gcongr
    have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    rw [hsq]
    calc 2 * n + n ^ 2 = n ^ 2 + 2 * n := by ring
      _ ≤ n ^ 2 + 2 * n + 1 := le_add_right le_rfl
  -- The budget bounds the cache only on reachable runs, so include it in the bad predicate.
  let P := fun c : (D →ₒ R).QueryCache => Collision c ∧ QueryCache.enncard c ≤ q
  let Φ := fun c : (D →ₒ R).QueryCache => QueryCache.enncard c ^ 2 / (2 * Nat.card R)
  have hmono : ∀ (t : (unifSpec + (D →ₒ R)).Domain) (c : (D →ₒ R).QueryCache),
      ∀ z ∈ support (((D →ₒ R).romImpl t).run c), Φ c ≤ Φ z.2 := by
    intro t c z hz
    have hle : c ≤ z.2 :=
      le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl
        (liftM (OracleSpec.query t) : OracleComp (unifSpec + (D →ₒ R)) _) (by simpa using hz)
    simp only [Φ]
    gcongr
    exact QueryCache.enncard_mono hle
  have hstep : ∀ (t : (unifSpec + (D →ₒ R)).Domain) (c : (D →ₒ R).QueryCache), ¬ P c →
      (∃ a s', ((D →ₒ R).romImpl t).run c = pure (a, s') ∧ ¬ P s') ∨
      (∃ (samp : ProbComp ((unifSpec + (D →ₒ R)).Range t))
        (upd : (unifSpec + (D →ₒ R)).Range t → (D →ₒ R).QueryCache) (w : ℝ≥0∞),
        ((D →ₒ R).romImpl t).run c = (fun u => (u, upd u)) <$> samp ∧
        Pr{let u ← samp}[P (upd u)] ≤ w ∧ ∀ u, w + Φ c ≤ Φ (upd u)) := by
    intro t c hc
    rcases t with i | t
    · obtain ⟨samp, hsamp⟩ :=
        exists_run_unifFwdImpl_add_randomOracle_inl (spec := (D →ₒ R)) i c
      exact Or.inr ⟨samp, fun _ => c, 0, hsamp, by simp [hc], fun _ => by simp⟩
    · rcases hct : c t with _ | u
      · by_cases hsize : QueryCache.enncard c ≤ q
        · have hnoc : ¬ Collision c := fun h => hc ⟨h, hsize⟩
          refine Or.inr ⟨$ᵗ R, fun u => c.cacheQuery t u, QueryCache.enncard c / Nat.card R,
            QueryImpl.withCaching_run_none _ hct, ?_, fun u => ?_⟩
          · exact (prEvent_mono _ _ _ fun _ h => h.1).trans
              (prEvent_collision_cacheQuery_le hnoc hct)
          · simp only [Φ, QueryCache.enncard_cacheQuery c t u hct]
            exact hpot _
        · refine Or.inr ⟨$ᵗ R, fun u => c.cacheQuery t u, 0,
            QueryImpl.withCaching_run_none _ hct, ?_, fun u => ?_⟩
          · have hfalse : ∀ u : R, ¬ P (c.cacheQuery t u) := by
              intro u h
              exact hsize ((QueryCache.enncard_mono (QueryCache.le_cacheQuery c hct)).trans h.2)
            simp only [hfalse, prEvent_false]
            exact zero_le
          · simp only [zero_add, Φ, QueryCache.enncard_cacheQuery c t u hct]
            gcongr
            exact le_add_right le_rfl
      · exact Or.inl ⟨u, c, QueryImpl.withCaching_run_some _ hct, hc⟩
  have hK : (q : ℝ≥0∞) ^ 2 / (2 * Nat.card R) ≠ ⊤ :=
    ENNReal.div_ne_top (by simp) (mul_ne_zero (by norm_num) hN0)
  have h := prEvent_and_le_of_potential (D →ₒ R).romImpl P Φ hmono hstep oa
    ((q : ℝ≥0∞) ^ 2 / (2 * Nat.card R)) hK ∅ (by simp [P, Collision])
  -- Every reachable cache respects the budget, so the bounded event loses no collisions.
  refine (prEvent_mono_of_support _ _ (fun z => P z.2 ∧ Φ z.2 ≤
      (q : ℝ≥0∞) ^ 2 / (2 * Nat.card R)) fun z hz hcol => ?_).trans ?_
  · have henn : QueryCache.enncard z.2 ≤ q :=
      enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle hq hz
    refine ⟨⟨hcol, henn⟩, ?_⟩
    simp only [Φ]
    gcongr
  · simpa [Φ, QueryCache.enncard] using h

/-- An experiment is won with probability at most `q^2 / (2N)`. -/
theorem prEvent_experimentWith_le [SampleableType R] {γ β : Type}
    -- An extraction that only calls the oracle, and a condition on its outcome to win.
    (extraction : γ → OracleComp (D →ₒ R) β) (wins : β → Prop)
    -- Each replay of the extraction that ends in a win exposes a collision of the cache.
    (collision : ∀ {cache : (D →ₒ R).QueryCache} {claim : γ} {outcome : β},
      -- A replay from the cache, which fails on an input the cache lacks, ends in a win.
      simulateQ cache.toPartialImpl (extraction claim) = some outcome → wins outcome →
        -- The cache then holds a collision.
        Collision cache)
    -- An adversary with private uniform sampling and oracle calls, and a budget `q`.
    (adversary : OracleComp (unifSpec + (D →ₒ R)) γ) {q : Nat}
    -- The experiment makes at most `q` oracle calls, repeats included, sampling not counted.
    (hq : IsQueryBoundP (experimentWith extraction adversary) (fun t => t.isRight = true) q) :
    -- From an empty cache, a win has probability at most `q^2 / (2N)`, for `N` the size of `R`.
    Pr{let z ← (simulateQ (D →ₒ R).romImpl (experimentWith extraction adversary)).run ∅}[
      wins z.1] ≤ (q : ℝ≥0∞) ^ 2 / (2 * Nat.card R) := by
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    (prEvent_collision_le (experimentWith extraction adversary) hq)
  intro z hz hwins
  simp only [experimentWith, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨claim, cache⟩, -, hz⟩ := hz
  -- The extraction calls only the oracle, which answers with caching.
  rw [QueryImpl.simulateQ_add_liftComp_right] at hz
  -- The final cache replays the extraction without sampling again.
  exact collision (QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching
    _ (extraction claim) hz) hwins

/-- An experiment is won with probability zero when no replay of the extraction wins.

The hypothesis: no replay of the extraction ends in a win, from any cache.

The initial cache is empty, and no count of oracle calls is needed. -/
theorem prEvent_experimentWith_eq_zero [SampleableType R] {γ β : Type}
    (extraction : γ → OracleComp (D →ₒ R) β) (wins : β → Prop)
    (noWin : ∀ {cache : (D →ₒ R).QueryCache} {claim : γ} {outcome : β},
      simulateQ cache.toPartialImpl (extraction claim) = some outcome → ¬wins outcome)
    (adversary : OracleComp (unifSpec + (D →ₒ R)) γ) :
    Pr{let z ← (simulateQ (D →ₒ R).romImpl (experimentWith extraction adversary)).run ∅}[
      wins z.1] = 0 := by
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hwins => ?_
  simp only [experimentWith, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨claim, cache⟩, -, hz⟩ := hz
  rw [QueryImpl.simulateQ_add_liftComp_right] at hz
  -- Every outcome is a replay of the extraction from the final cache.
  exact noWin (QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching
    _ (extraction claim) hz) hwins

/-- A successful collision search whose witness is covered gives a collision of the cache.

The search runs against a complete table that agrees with the cache on the two inputs.

The coverage hypothesis must include the search's queries, not only the adversary's queries.
-/
theorem collision_of_findCollision [DecidableEq R] (g : NodeInput R → R)
    (c : (NodeInput R →ₒ R).QueryCache) (s t : List R) (p : Position) (a b : R)
    (hcovered : ∀ w, findCollision (nodeHash g) p a b s t = some w →
      c (w.position, w.x.1, w.x.2) = some (g (w.position, w.x.1, w.x.2)) ∧
      c (w.position, w.y.1, w.y.2) = some (g (w.position, w.y.1, w.y.2)))
    (h : (findCollision (nodeHash g) p a b s t).isSome) : Collision c := by
  -- The search found a valid collision: two different pairs with one hash.
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨hne, heq⟩ := (findCollision_valid (nodeHash g) s t p a b w hw).1
  -- Both oracle inputs are in the cache, with the table's answers.
  obtain ⟨hx, hy⟩ := hcovered w hw
  refine ⟨(w.position, w.x.1, w.x.2), (w.position, w.y.1, w.y.2),
    g (w.position, w.x.1, w.x.2), ?_, hx, ?_⟩
  · -- The inputs share the position, so different pairs make different inputs.
    intro hxy
    exact hne (by simpa using congrArg (fun x : NodeInput R => x.2) hxy)
  · -- The two cached answers are the two equal hashes.
    simpa [nodeHash] using hy.trans (congrArg some heq.symm)

/-- A successful second-preimage search whose witness is covered gives a collision of the cache. -/
theorem collision_of_findSecondPreimage [DecidableEq R]
    -- A complete table of the oracle.
    (g : NodeInput R → R)
    -- A cache, and the leaves of the honest tree.
    (c : (NodeInput R →ₒ R).QueryCache) (leaves : Nat → Id R)
    -- The siblings, the start position and the start node of a climb.
    (t : List R) (p : Position) (b : R)
    -- The witness of the search over the table is covered.
    (hcovered : ∀ w, findSecondPreimage (nodeHash g) leaves p b t = some w →
      -- The honest children of its node are computed with the same table as their parent.
      let x := ((node (nodeHash g) leaves w.position.left).run,
        (node (nodeHash g) leaves w.position.right).run)
      -- The cache holds the honest children and the forged pair, with the answers of the table.
      c (w.position, x.1, x.2) = some (g (w.position, x.1, x.2)) ∧
      c (w.position, w.y.1, w.y.2) = some (g (w.position, w.y.1, w.y.2)))
    -- The search over the table succeeds.
    (h : (findSecondPreimage (nodeHash g) leaves p b t).isSome) :
    -- The cache holds a collision.
    Collision c := by
  -- The search found a valid second preimage: a wrong pair that hashes to the honest node.
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨⟨hlevel, hne, heq⟩, -, -⟩ := findSecondPreimage_valid (nodeHash g) leaves t p b w hw
  -- Both oracle inputs are in the cache, with the table's answers.
  obtain ⟨hx, hy⟩ := hcovered w hw
  let x := ((node (nodeHash g) leaves w.position.left).run,
    (node (nodeHash g) leaves w.position.right).run)
  -- The two colliding inputs are the forged pair and the honest children, at one position.
  refine ⟨(w.position, w.y.1, w.y.2), (w.position, x.1, x.2),
    g (w.position, w.y.1, w.y.2), ?_, hy, ?_⟩
  · -- The inputs share the position, so different pairs make different inputs.
    intro hxy
    exact hne (by simpa [x] using congrArg (fun z : NodeInput R => z.2) hxy)
  · -- The honest node lies above the leaves, so it is the hash of its honest children.
    rw [node_children_run _ leaves hlevel] at heq
    change g (w.position, w.y.1, w.y.2) = g (w.position, x.1, x.2) at heq
    exact hx.trans (congrArg some heq.symm)

omit [DecidableEq D] in
/-- Replaying a successful search of any node hash from a cache exposes a collision in the cache. -/
theorem collision_of_replay_findCollision [DecidableEq R]
    -- A node hash that calls the oracle, and the oracle input of each node and its children.
    {hash : (position : Position) → (left right : R) → OracleComp (D →ₒ R) R}
    {input : (position : Position) → (left right : R) → D}
    -- A cache of oracle answers.
    {c : (D →ₒ R).QueryCache}
    -- Each replayed node hash returns the cached answer of the input of its children.
    (hstep : ∀ p a b v, simulateQ c.toPartialImpl (hash p a b) = some v →
      c (input p a b) = some v)
    -- At one position, an input determines its two children.
    (hinput : ∀ p, Function.Injective2 (input p)) :
    -- A replay from the cache of the search over two climbs returns a collision `w`.
    ∀ (s t : List R) (p : Position) (a b : R) (w : Merkle.Collision R),
      simulateQ c.toPartialImpl (findCollision hash p a b s t) = some (some w) →
        -- The cache then holds a collision.
        Collision c := by
  intro s
  induction s with
  | nil => intro t p a b w hw; simp [findCollision] at hw
  | cons u s ih =>
    intro t p a b w hw
    cases t with
    | nil => simp [findCollision] at hw
    | cons v t =>
      -- The replay read both parents of this level from the cache.
      simp only [findCollision, simulateQ_bind] at hw
      obtain ⟨x, hx, hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨y, hy, hw⟩ := Option.bind_eq_some_iff.mp hw
      split at hw
      · -- The search stopped here: two different pairs have one cached answer.
        rename_i h
        refine ⟨input p.parent (ordered p a u).1 (ordered p a u).2,
          input p.parent (ordered p b v).1 (ordered p b v).2, x, fun heq => h.1 ?_,
          hstep _ _ _ _ hx, ?_⟩
        · exact Prod.ext (hinput _ heq).1 (hinput _ heq).2
        · rw [h.2]
          exact hstep _ _ _ _ hy
      · -- The search went on, so the collision is in the replay of the rest.
        exact ih t _ x y w hw

/-- With the node oracle, replaying a successful collision search from a cache exposes a collision.

The replay answers each call from the cache, and fails on an input the cache lacks.

So both inputs of the collision it returns are in the cache. -/
theorem collision_of_partial_findCollision [DecidableEq R]
    (c : (NodeInput R →ₒ R).QueryCache) :
    ∀ (s t : List R) (p : Position) (a b : R) (w : Merkle.Collision R),
      simulateQ c.toPartialImpl (findCollision queryNode p a b s t) = some (some w) →
        Collision c :=
  -- A node hash of this oracle is one call, on the position and the two children.
  collision_of_replay_findCollision (input := fun p a b => (p, a, b))
    (fun _ _ _ _ h => by
      simpa only [queryNode, simulateQ_spec_query, QueryCache.toPartialImpl_apply] using h)
    (fun _ _ _ _ _ h => by simpa using h)

/-- The birthday bound for a computation that only calls the oracle.

The Merkle searches run against the oracle only make queries. -/
theorem prEvent_collision_le_total [SampleableType R]
    (oa : OracleComp (D →ₒ R) α) {q : Nat} (hq : IsTotalQueryBound oa q) :
    Pr{let z ← (simulateQ (D →ₒ R).randomOracle oa).run ∅}[Collision z.2] ≤
      (q : ℝ≥0∞) ^ 2 / (2 * Nat.card R) := by
  -- Lifted next to a source of private randomness it never uses, it keeps its query budget.
  have hb : IsQueryBoundP (liftComp oa (unifSpec + (D →ₒ R)))
      (fun t => t.isRight = true) q := by
    induction oa using OracleComp.inductionOn generalizing q with
    | pure x => exact isQueryBoundP_pure _ _ _
    | query_bind t k ih =>
      rw [liftComp_bind, liftComp_query]
      change IsQueryBoundP
        (liftM ((unifSpec + (D →ₒ R)).query (.inr t)) >>= fun u =>
          liftComp (k u) (unifSpec + (D →ₒ R))) _ q
      exact (isQueryBoundP_query_bind_iff _ _ _ _).2
        ⟨Or.inr hq.1, fun u => by simpa using ih u (hq.2 u)⟩
  -- Apply the general bound, then drop the unused source of randomness.
  have h := prEvent_collision_le (liftComp oa (unifSpec + (D →ₒ R))) hb
  simpa only [OracleSpec.romImpl, QueryImpl.simulateQ_add_liftComp_right] using h

/-- The collision search against the oracle succeeds with probability at most `(2h)^2 / (2N)`.

Here `h` is the shorter path length, and the oracle cache starts empty.

The paths and leaves are fixed before the oracle is sampled.

Paths chosen after seeing oracle answers need the bound for covered events.
-/
theorem prEvent_findCollision_queryNode_le [SampleableType R] [DecidableEq R]
    (s t : List R) (p : Position) (a b : R) :
    Pr{let z ← (simulateQ (NodeInput R →ₒ R).randomOracle
      (findCollision queryNode p a b s t)).run ∅}[z.1.isSome] ≤
        ((2 * min s.length t.length : Nat) : ℝ≥0∞) ^ 2 / (2 * Nat.card R) := by
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    (prEvent_collision_le_total _ (findCollision_queryBound s t p a b))
  intro z hz hs
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  -- The final cache replays every query of this run without sampling again.
  have hp := QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching
    uniformSampleImpl (findCollision queryNode p a b s t) hz
  rw [hw] at hp
  exact collision_of_partial_findCollision z.2 s t p a b w hp

/-- Any event that yields a covered Merkle collision has the birthday bound of the whole budget. -/
theorem prEvent_findCollision_le [SampleableType R] [DecidableEq R]
    -- A computation with private uniform sampling and oracle calls, an event, and a budget `Q`.
    (oa : OracleComp (unifSpec + (NodeInput R →ₒ R)) α) (event : α → Prop) {Q : Nat}
    -- The whole computation, extraction and honest tree included, makes at most `Q` oracle calls.
    (hQ : IsQueryBoundP oa (fun t => t.isRight = true) Q)
    -- On each run from an empty cache where the event holds, there is a search as below.
    (hsearch : ∀ z ∈ support ((simulateQ (NodeInput R →ₒ R).romImpl oa).run ∅),
      event z.1 → ∃ (g : NodeInput R → R) (s t : List R) (p : Position) (a b : R),
        -- A collision search over some table `g` succeeds.
        (findCollision (nodeHash g) p a b s t).isSome ∧
        -- Its witness is covered: the final cache holds both inputs, with the answers of `g`.
        ∀ w, findCollision (nodeHash g) p a b s t = some w →
          z.2 (w.position, w.x.1, w.x.2) = some (g (w.position, w.x.1, w.x.2)) ∧
          z.2 (w.position, w.y.1, w.y.2) = some (g (w.position, w.y.1, w.y.2))) :
    -- From an empty cache, the event has probability at most `Q^2 / (2N)`, `N` the size of `R`.
    Pr{let z ← (simulateQ (NodeInput R →ₒ R).romImpl oa).run ∅}[event z.1] ≤
      (Q : ℝ≥0∞) ^ 2 / (2 * Nat.card R) := by
  -- The event implies a collision of the final cache, which has the birthday bound.
  refine (prEvent_mono_of_support _ _ _ ?_).trans (prEvent_collision_le oa hQ)
  intro z hz he
  obtain ⟨g, s, t, p, a, b, hs, hc⟩ := hsearch z hz he
  exact collision_of_findCollision g z.2 s t p a b hc hs

/-- Any event that yields a covered second preimage has the same birthday bound. -/
theorem prEvent_findSecondPreimage_le [SampleableType R] [DecidableEq R]
    -- A computation with private uniform sampling and oracle calls, an event, and a budget `Q`.
    (oa : OracleComp (unifSpec + (NodeInput R →ₒ R)) α) (event : α → Prop) {Q : Nat}
    -- The whole computation makes at most `Q` oracle calls.
    (hQ : IsQueryBoundP oa (fun t => t.isRight = true) Q)
    -- On each run from an empty cache where the event holds, there is a search as below.
    (hsearch : ∀ z ∈ support ((simulateQ (NodeInput R →ₒ R).romImpl oa).run ∅),
      -- Where the event holds, there are a table `g`, the leaves of an honest tree, and a climb.
      event z.1 → ∃ (g : NodeInput R → R) (leaves : Nat → Id R)
        (t : List R) (p : Position) (b : R),
        -- The second-preimage search over the table `g` succeeds.
        (findSecondPreimage (nodeHash g) leaves p b t).isSome ∧
        -- Its witness is covered by the final cache, with the answers of `g`.
        ∀ w, findSecondPreimage (nodeHash g) leaves p b t = some w →
          -- The honest children of its node, computed with the same table.
          let x := ((node (nodeHash g) leaves w.position.left).run,
            (node (nodeHash g) leaves w.position.right).run)
          -- The final cache holds the honest children and the forged pair.
          z.2 (w.position, x.1, x.2) = some (g (w.position, x.1, x.2)) ∧
          z.2 (w.position, w.y.1, w.y.2) = some (g (w.position, w.y.1, w.y.2))) :
    -- From an empty cache, the event has probability at most `Q^2 / (2N)`, `N` the size of `R`.
    Pr{let z ← (simulateQ (NodeInput R →ₒ R).romImpl oa).run ∅}[event z.1] ≤
      -- A collision bound, not `Q / N`: the honest node may depend on earlier answers.
      (Q : ℝ≥0∞) ^ 2 / (2 * Nat.card R) := by
  -- The event implies a collision of the final cache, which has the birthday bound.
  refine (prEvent_mono_of_support _ _ _ ?_).trans (prEvent_collision_le oa hQ)
  intro z hz he
  obtain ⟨g, leaves, t, p, b, hs, hc⟩ := hsearch z hz he
  exact collision_of_findSecondPreimage g z.2 leaves t p b hc hs

/-- Replaying a successful second-preimage search from a cache exposes a collision in that cache.

The two inputs are the forged pair and the honest children, at the same parent position. -/
theorem collision_of_partial_findSecondPreimage [SampleableType R] [DecidableEq R]
    (c : (NodeInput R →ₒ R).QueryCache) (leaves : Nat → R) :
    ∀ (t : List R) (p : Position) (b : R) (w : SecondPreimage R),
      simulateQ c.toPartialImpl
        (findSecondPreimage queryNode (fun j => pure (leaves j)) p b t) = some (some w) →
        Collision c := by
  -- Complete the cache only to identify the repeated honest-child computations.
  obtain ⟨g, hg⟩ := c.exists_agreesWithFn
  intro t
  induction t with
  | nil => intro p b w hw; simp [findSecondPreimage] at hw
  | cons v t ih =>
    intro p b w hw
    -- The replay read the forged parent and the three honest nodes of this level.
    simp only [findSecondPreimage, simulateQ_bind] at hw
    obtain ⟨parent, hp, hw⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨left, hl, hw⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨right, hr, hw⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨honest, hh, hw⟩ := Option.bind_eq_some_iff.mp hw
    split at hw
    · -- The search stopped here: the forged pair and the honest children share one answer.
      rename_i h
      have hg' : c.AgreesWithFn (QueryImpl.ofFn (fun t => g t)) := hg
      have hleft := c.evalWithAnswerFn_eq_of_agreesWithFn hg' _ hl
      have hright := c.evalWithAnswerFn_eq_of_agreesWithFn hg' _ hr
      rw [evalWithAnswerFn_node] at hleft hright
      have hc := cached_parent_of_partial_node (fun t => g t) c hg leaves p honest hh
      rw [hleft, hright] at hc
      refine ⟨(p.parent, (ordered p b v).1, (ordered p b v).2),
        (p.parent, left, right), parent, ?_, ?_, ?_⟩
      · intro heq
        exact h.1 (by simpa using congrArg (fun z : NodeInput R => z.2) heq)
      · simpa [queryNode, simulateQ_spec_query, QueryCache.toPartialImpl_apply] using hp
      · simpa [h.2] using hc
    · -- The search went on, so the collision is in the replay of the rest.
      exact ih _ parent w hw

/-- The second-preimage search against the oracle has the birthday bound at its full budget.

The bound includes recomputing honest ancestors, rather than treating them as fixed targets.

The path and leaves are fixed before the oracle is sampled.

A path chosen after seeing oracle answers needs the bound for covered events.
-/
theorem prEvent_findSecondPreimage_queryNode_le [SampleableType R] [DecidableEq R]
    (leaves : Nat → R) (t : List R) (p : Position) (b : R) :
    Pr{let z ← (simulateQ (NodeInput R →ₒ R).randomOracle
      (findSecondPreimage queryNode (fun j => pure (leaves j)) p b t)).run ∅}[z.1.isSome] ≤
        (secondPreimageQueries p.level t.length : ℝ≥0∞) ^ 2 / (2 * Nat.card R) := by
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    (prEvent_collision_le_total _ (findSecondPreimage_queryBound leaves t p b))
  intro z hz hs
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  have hp := QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching
    uniformSampleImpl (findSecondPreimage queryNode (fun j => pure (leaves j)) p b t) hz
  rw [hw] at hp
  exact collision_of_partial_findSecondPreimage z.2 leaves t p b w hp

/-- There are `2^256` digests of 32 bytes.

So `N = 2^256` in the bounds above, for a 32-byte hash such as SHA-256. -/
theorem card_bytes32 : Nat.card (Vector UInt8 32) = 2 ^ 256 := by
  -- A 32-byte vector is a function from 32 positions to 256 byte values.
  rw [Nat.card_congr (arrayVectorEquivFin UInt8 32), Nat.card_fun,
    Nat.card_eq_fintype_card (α := UInt8), ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
  simp

end EthLib.Cryptography.Merkle.RandomOracle
