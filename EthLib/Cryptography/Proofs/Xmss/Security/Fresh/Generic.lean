module

public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.SimSemantics.StateT.UntilBad
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RunLog
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshKeys
public import VCVio.OracleComp.QueryTracking.RandomOracle.ExpectedPotential
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.RandomOracle.AcceptedScan.CyclicMass
public import VCVio.OracleComp.QueryTracking.CountingOracle.AdaptiveMoment
public import VCVio.OracleComp.SimSemantics.StateT.Compensated
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Fresh leanXMSS proof: the generic statements

The generic statements V1 to V5 and a weighted query cap.

V1 and the first form of V2 are stated against this proof's handlers.

The others hold for arbitrary oracle specifications:

* V2: guesses made before the first read of a lazy table cost their share of the range;
* V3: Wald's identities for Bernoulli trials, without a cap on the trials;
* V4: retry loops and scans along an orbit, over `OracleComp.AcceptedScan.scanWithAnswer`;
* V5: per-key query bounds and fresh key queries, over `OracleComp.FreshKeyQueries`;
* the weighted cap: a cost that grows by a fixed weight per counted query.

Run logs are VCVio's `OracleComp.runLog` and `OracleComp.evalWithAnswerFn_eq_of_forall_mem_runLog`.

L6a and L7 need no generic statement.

L6a is the run invariant `ProvInv` (`Fresh/Classify.lean`).

L7 proves its own descents along a chain walk and a Merkle climb (`Fresh/Layers.lean`).
-/

@[expose] public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace XmssSecurity.Fresh

/-- The expectation of a nonnegative observation of a probabilistic computation. -/
noncomputable def expect {α : Type} (mx : ProbComp α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z, Pr{let u ← mx}[u = z] * f z

/-! ## V1: a lazy table read by a stateful handler -/

section V1

variable {D I : Type} [DecidableEq D] [Finite D] {R : D → Type}
  [∀ d, SampleableType (R d)] [SampleableType ((d : D) → R d)]
  {spec : OracleSpec I} {σ α β : Type} [MeasurableSpace β]

/-- The handler of a stateful game with every table query answered from the fixed table `g`. -/
noncomputable def atTable (impl : QueryImpl spec (StateT σ (OracleComp (unifSpec + ofFn R))))
    (g : (d : D) → R d) : QueryImpl spec (StateT σ ProbComp) :=
  (unifFwdAnswerImpl (QueryImpl.ofFn g)).mapStateTBase impl

/-- V1: the lazy table of a stateful game and its final observation is one uniform table. -/
theorem lazyTable_run_eq_average
    (impl : QueryImpl spec (StateT σ (OracleComp (unifSpec + ofFn R))))
    (post : α × σ → OracleComp (unifSpec + ofFn R) β)
    (oa : OracleComp spec α) (s : σ) :
    𝒟[(simulateQ (ofFn R).romImpl ((simulateQ impl oa).run s >>= post)).run' ∅] =
    𝒟[$ᵗ ((d : D) → R d) >>= fun g =>
      (simulateQ (atTable impl g) oa).run s >>= fun x =>
        simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g)) (post x)] := by
  rw [evalDist_simulateQ_romImpl_run'_eq_completeTable]
  simp only [completeTable_empty, simulateQ_bind, atTable, QueryImpl.simulateQ_mapStateTBase_run]

end V1

/-! ## V2: guesses before the first read, as a state flag -/

section V2

variable {D : Type} [DecidableEq D] (R : D → Type)

/-- Queries annotated with a finite set of guesses: domain `(d, Y)`, answer in `R d`. -/
abbrev AnnSpec : OracleSpec ((d : D) × Finset (R d)) :=
  OracleSpec.ofFn fun y => R y.1

/-- Forget the annotation: a query `(d, Y)` is the plain query `d`. -/
def forget : QueryImpl (AnnSpec R) (OracleComp (ofFn R)) where
  toFun y := liftM ((ofFn R).query y.1)

variable [∀ d, SampleableType (R d)] [∀ d, Fintype (R d)] [∀ d, DecidableEq (R d)]

/-- The lazy oracle on `ofFn R`, reached through annotated queries: its cache is keyed by `d`. -/
noncomputable def annotatedBase :
    QueryImpl (unifSpec + AnnSpec R) (StateT (ofFn R).QueryCache ProbComp) :=
  unifFwdImpl (ofFn R) +
    (⟨fun y => (ofFn R).randomOracle y.1⟩ :
      QueryImpl (AnnSpec R) (StateT (ofFn R).QueryCache ProbComp))

/-- The flag and the charge of an annotated query.

A cold read sets the flag if its answer is in its annotation, and pays `|Y| / |R d|`. -/
noncomputable def annotatedUpdate :
    (t : (unifSpec + AnnSpec R).Domain) → (ofFn R).QueryCache →
      (unifSpec + AnnSpec R).Range t → (ofFn R).QueryCache → Bool × ℝ≥0∞ → Bool × ℝ≥0∞
  | .inl _, _, _, _, q => q
  | .inr ⟨d, Y⟩, c, u, _, (flag, paid) =>
      let cold := (c d).isNone
      (flag || (cold && decide ((u : R d) ∈ Y)),
        paid + if cold then (Y.card : ℝ≥0∞) / (Fintype.card (R d) : ℝ≥0∞) else 0)

/-- V2's handler: the lazy oracle on `ofFn R` with the flag and the charge in its state. -/
noncomputable def annotated :
    QueryImpl (unifSpec + AnnSpec R) (StateT ((ofFn R).QueryCache × (Bool × ℝ≥0∞)) ProbComp) :=
  (annotatedBase R).extendState (annotatedUpdate R)

/-- V2 (a): forgetting the flag and the charge gives the lazy run of the forgetful program. -/
theorem annotated_run_proj {α : Type} (oa : OracleComp (unifSpec + AnnSpec R) α)
    (c₀ : (ofFn R).QueryCache) (q : Bool × ℝ≥0∞) :
    Prod.map id Prod.fst <$> (simulateQ (annotated R) oa).run (c₀, q) =
      (simulateQ (annotatedBase R) oa).run c₀ :=
  extendState_run_proj_eq _ _ oa c₀ q

end V2

/-! ## V2: guesses before the first read, for any other oracle

Annotated reads of a lazy table beside an arbitrary other oracle.
-/

namespace AnnotatedRead

variable {D τ α : Type} (R : D → Type) (other : OracleSpec τ)

/-- Annotated reads of `ofFn R`: a query `⟨d, Y⟩` reads `d`.

It carries a finite set `Y` of guesses at the answer, which has type `R d`. -/
abbrev annSpec : OracleSpec ((d : D) × Finset (R d)) := fun x => R x.1

/-- Drop the annotations: forward each query to `other` unchanged.

Each annotated read `⟨d, Y⟩` becomes the plain read `d` of `ofFn R`. -/
def forget : QueryImpl (other + annSpec R) (OracleComp (other + ofFn R)) where
  toFun
    | .inl t => liftM ((other + ofFn R).query (.inl t))
    | .inr x => liftM ((other + ofFn R).query (.inr x.1))

/-- The handler `side` for `other` beside the lazy random oracle of `ofFn R`.

The handler `side` leaves the cache alone. -/
noncomputable def lazyImpl [DecidableEq D] [∀ d, SampleableType (R d)]
    (side : QueryImpl other ProbComp) :
    QueryImpl (other + ofFn R) (StateT (ofFn R).QueryCache ProbComp) :=
  side.liftTarget (StateT (ofFn R).QueryCache ProbComp) + (ofFn R).randomOracle

/-- With uniform sampling as the other oracle, `lazyImpl` is the random oracle model handler. -/
theorem lazyImpl_ofLift_unifSpec [DecidableEq D] [∀ d, SampleableType (R d)] :
    lazyImpl R unifSpec (QueryImpl.ofLift unifSpec ProbComp) = (ofFn R).romImpl :=
  rfl

/-- The update of the flag and the payment after one step from the cache `cache`.

A cold read `⟨d, Y⟩`, one with `cache d = none`, sets the flag if its answer `u` lies in `Y`.

It also pays `|Y| / |R d|`.

Every other step leaves both unchanged. -/
noncomputable def charge [∀ d, Fintype (R d)] [∀ d, DecidableEq (R d)] :
    (t : (other + annSpec R).Domain) → (ofFn R).QueryCache → (other + annSpec R).Range t →
      (ofFn R).QueryCache → Bool × ℝ≥0∞ → Bool × ℝ≥0∞
  | .inl _, _, _, _, q => q
  | .inr x, cache, u, _, q =>
    if (cache x.1).isNone then
      (q.1 || decide ((u : R x.1) ∈ x.2), q.2 + (x.2.card : ℝ≥0∞) / Fintype.card (R x.1))
    else q

/-- Run annotated reads against the lazy random oracle of `ofFn R`, keyed by `d` alone.

The flag and the payment of `charge` are kept beside the cache. -/
noncomputable def annImpl [DecidableEq D] [∀ d, SampleableType (R d)]
    [∀ d, Fintype (R d)] [∀ d, DecidableEq (R d)] (side : QueryImpl other ProbComp) :
    QueryImpl (other + annSpec R) (StateT ((ofFn R).QueryCache × Bool × ℝ≥0∞) ProbComp) :=
  (lazyImpl R other side ∘ₛ forget R other).extendState (charge R other)

variable {R other} [∀ d, Fintype (R d)] [∀ d, DecidableEq (R d)]

/-- The payment never decreases. -/
theorem le_charge_snd (t : (other + annSpec R).Domain) (cache : (ofFn R).QueryCache)
    (u : (other + annSpec R).Range t) (cache' : (ofFn R).QueryCache) (q : Bool × ℝ≥0∞) :
    q.2 ≤ (charge R other t cache u cache' q).2 := by
  rcases t with t | x
  · exact le_rfl
  · simp only [charge]
    split_ifs
    · exact le_self_add
    · exact le_rfl

variable [DecidableEq D] [∀ d, SampleableType (R d)]

/-- A query to the other oracles is answered by `side`.

It changes neither the cache, nor the flag, nor the payment. -/
theorem annImpl_inl_run (side : QueryImpl other ProbComp) (t : τ) (cache : (ofFn R).QueryCache)
    (q : Bool × ℝ≥0∞) :
    (annImpl R other side (.inl t)).run (cache, q) = (fun u => (u, cache, q)) <$> side t := by
  simp [annImpl, lazyImpl, forget, charge]

/-- A cold read `⟨d, Y⟩` samples a fresh answer `u` and caches it at `d`.

It sets the flag if `u ∈ Y` and pays `|Y| / |R d|`. -/
theorem annImpl_inr_run_of_cold (side : QueryImpl other ProbComp) (x : (d : D) × Finset (R d))
    {cache : (ofFn R).QueryCache} (cold : cache x.1 = none) (q : Bool × ℝ≥0∞) :
    (annImpl R other side (.inr x)).run (cache, q) =
      (fun u : R x.1 => (u, cache.cacheQuery x.1 u,
        (q.1 || decide (u ∈ x.2), q.2 + (x.2.card : ℝ≥0∞) / Fintype.card (R x.1)))) <$>
        ($ᵗ R x.1) := by
  simp [annImpl, lazyImpl, forget, charge, cold]

/-- A warm read `⟨d, Y⟩` returns the cached answer.

It changes neither the cache, nor the flag, nor the payment. -/
theorem annImpl_inr_run_of_warm (side : QueryImpl other ProbComp) (x : (d : D) × Finset (R d))
    {cache : (ofFn R).QueryCache} {v : R x.1} (warm : cache x.1 = some v) (q : Bool × ℝ≥0∞) :
    (annImpl R other side (.inr x)).run (cache, q) = pure (v, cache, q) := by
  simp [annImpl, lazyImpl, forget, charge, warm]

/-- A run of `annImpl R other side` without its flag and its payment is a lazy run.

It is the run of `lazyImpl R other side` on the program with its annotations dropped. -/
theorem map_run_simulateQ_annImpl (side : QueryImpl other ProbComp)
    (oa : OracleComp (other + annSpec R) α) (cache : (ofFn R).QueryCache) (q : Bool × ℝ≥0∞) :
    Prod.map id Prod.fst <$> (simulateQ (annImpl R other side) oa).run (cache, q) =
      (simulateQ (lazyImpl R other side) (simulateQ (forget R other) oa)).run cache := by
  rw [annImpl, extendState_run_proj_eq, QueryImpl.simulateQ_compose]

/-- **Guesses before the first read.**

Run `oa` with `annImpl R other side` from any cache, with the flag clear and nothing paid.

The probability that the flag is set at the end is at most the expected final payment.

That payment is the sum of `|Y| / |R d|` over the cold reads `⟨d, Y⟩`. -/
theorem prEvent_flag_le_expected_paid (side : QueryImpl other ProbComp)
    (oa : OracleComp (other + annSpec R) α) (cache : (ofFn R).QueryCache) :
    let run := (simulateQ (annImpl R other side) oa).run (cache, false, 0)
    Pr{let z ← run}[z.2.2.1 = true] ≤ ∑' z, Pr{let u ← run}[u = z] * z.2.2.2 := by
  classical
  intro run
  have after (t : (other + annSpec R).Domain) (s : (ofFn R).QueryCache × Bool × ℝ≥0∞) (z)
      (hz : z ∈ support ((annImpl R other side t).run s)) :
      z.2.2 = charge R other t s.1 z.1 z.2.1 s.2 :=
    ((QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hz).2
  apply prEvent_le_expected_of_credit run (fun z => z.2.2.1 = true) (fun z => z.2.2.2)
  refine le_trans (by simp) (expected_credit_of_increments (annImpl R other side)
    (fun s => s.2.1 = true) (fun s => s.2.2) (fun t s z hz => ?_) (fun t s clean => ?_) oa
    (cache, false, 0))
  · rw [after t s z hz]
    exact le_charge_snd t s.1 z.1 z.2.1 s.2
  have idle (h : ∀ z ∈ support ((annImpl R other side t).run s), z.2.2 = s.2) : ∃ w,
      Pr{let z ← (annImpl R other side t).run s}[z.2.2.1 = true] ≤ w ∧
        ∀ z ∈ support ((annImpl R other side t).run s), w + s.2.2 ≤ z.2.2.2 :=
    ⟨0, (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by rw [h z hz]; exact clean).le,
      fun z hz => by rw [h z hz, zero_add]⟩
  rcases t with t | x
  · exact idle fun z hz => after _ s z hz
  by_cases cold : (s.1 x.1).isNone
  swap
  · exact idle fun z hz => by rw [after _ s z hz, charge, ite_eq_right cold]
  refine ⟨(x.2.card : ℝ≥0∞) / Fintype.card (R x.1), ?_, fun z hz => ?_⟩
  · obtain ⟨cache, flag, paid⟩ := s
    obtain rfl : flag = false := Bool.eq_false_iff.mpr clean
    rw [annImpl_inr_run_of_cold side x (Option.isNone_iff_eq_none.mp cold)]
    simp [prEvent_norm]
  · rw [after _ s z hz, charge, ite_eq_left cold, add_comm]

end AnnotatedRead

section V2

variable {D : Type} [DecidableEq D] (R : D → Type)
  [∀ d, SampleableType (R d)] [∀ d, Fintype (R d)] [∀ d, DecidableEq (R d)]

/-- V2's handler is `AnnotatedRead.annImpl`, with uniform sampling as the other oracle. -/
theorem annotated_eq_annImpl :
    annotated R = AnnotatedRead.annImpl R unifSpec (QueryImpl.ofLift unifSpec ProbComp) := by
  ext1 t
  refine StateT.ext fun ⟨c, q⟩ => ?_
  rcases t with n | x
  · rw [AnnotatedRead.annImpl_inl_run]
    simp [annotated, annotatedBase, annotatedUpdate, unifFwdImpl]
  · cases hc : c x.1 with
    | none =>
      rw [AnnotatedRead.annImpl_inr_run_of_cold _ x hc]
      simp [annotated, annotatedBase, annotatedUpdate, hc]
    | some v =>
      rw [AnnotatedRead.annImpl_inr_run_of_warm _ x hc]
      simp [annotated, annotatedBase, annotatedUpdate, hc]

/-- V2: the flag is set with probability at most the expected final charge. -/
theorem prEvent_annotated_flag_le {α : Type} (oa : OracleComp (unifSpec + AnnSpec R) α)
    (c₀ : (ofFn R).QueryCache) :
    Pr{let z ← (simulateQ (annotated R) oa).run (c₀, (false, 0))}[z.2.2.1 = true] ≤
      expect ((simulateQ (annotated R) oa).run (c₀, (false, 0))) fun z => z.2.2.2 := by
  rw [annotated_eq_annImpl]
  exact AnnotatedRead.prEvent_flag_le_expected_paid _ oa c₀

end V2

/-! ## V3: Wald identities without a trial cap

The moments of a count of Bernoulli trials and of their successes, for any number of trials. -/

namespace BernoulliMoment

open OracleComp.BernoulliMoment

variable {ι σ γ : Type} {spec : OracleSpec ι}

/-- Let `f` be `yes` on the outcomes of `m` that satisfy `hit`, and `no` on the others.

Then its expectation under `m` is `Pr[hit] * yes + Pr[¬ hit] * no`. -/
theorem tsum_prEvent_mul_eq_of_ite {γ : Type} (m : ProbComp γ) (f : γ → ℝ≥0∞) (hit : γ → Prop)
    [DecidablePred hit] (yes no : ℝ≥0∞)
    (two : ∀ z ∈ support m, f z = if hit z then yes else no) :
    (∑' z, Pr{let u ← m}[u = z] * f z) =
      Pr{let u ← m}[hit u] * yes + Pr{let u ← m}[¬hit u] * no := by
  rw [prEvent_eq_tsum_ite m hit, prEvent_eq_tsum_ite m (fun u => ¬hit u),
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← tsum_add]
  refine tsum_congr fun z => ?_
  by_cases ok : z ∈ support m
  · rw [two z ok]
    by_cases h : hit z <;> simp [h]
  · rw [prEvent_eq_zero_of_not_mem_support m ok]
    simp

/-- Each query of `so`, from each state, is a nontrial or a trial.

A nontrial leaves both counts unchanged on every supported outcome.

A trial adds one to `trials`, and zero or one to `successes`.

The probability that it adds one to `successes` is `ENNReal.ofReal p`. -/
def CountsTrialsUncapped (so : QueryImpl spec (StateT σ ProbComp))
    (trials successes : σ → ℕ) (p : ℝ) : Prop :=
  ∀ t s,
    (∀ z ∈ support ((so t).run s), trials z.2 = trials s ∧ successes z.2 = successes s) ∨
    (Pr{let z ← (so t).run s}[successes z.2 = successes s + 1] = ENNReal.ofReal p ∧
      ∀ z ∈ support ((so t).run s), trials z.2 = trials s + 1 ∧
        (successes z.2 = successes s + 1 ∨ successes z.2 = successes s))

/-- **One step.**

Let `value` be a function of the success and trial counts.

Suppose one trial raises its expected value by `cost`, from any counts, whenever `p` is at most 1.

Then one query of `so` raises the expected `value` exactly as much as the expected `cost * trials`.
-/
theorem CountsTrialsUncapped.mean_step {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} {p : ℝ} (law : CountsTrialsUncapped so trials successes p)
    (value : ℕ → ℕ → ℝ≥0∞) (cost : ℝ≥0∞)
    (trial : ENNReal.ofReal p ≤ 1 → ∀ v n, ENNReal.ofReal p * value (v + 1) (n + 1) +
      (1 - ENNReal.ofReal p) * value v (n + 1) = value v n + cost)
    (t : spec.Domain) (s : σ) :
    let m := (so t).run s
    (∑' z, Pr{let u ← m}[u = z] * value (successes z.2) (trials z.2)) + cost * trials s =
      value (successes s) (trials s) + ∑' z, Pr{let u ← m}[u = z] * (cost * trials z.2) := by
  classical
  intro m
  rcases law t s with idle | ⟨rate, counts⟩
  · rw [tsum_prEvent_mul_of_const_on_support m fun z hz => by rw [(idle z hz).1, (idle z hz).2],
      tsum_prEvent_mul_of_const_on_support m fun z hz => by rw [(idle z hz).1]]
  let hit (z : spec.Range t × σ) := successes z.2 = successes s + 1
  have rate : Pr{let z ← m}[hit z] = ENNReal.ofReal p := rate
  rw [tsum_prEvent_mul_eq_of_ite m _ hit (value (successes s + 1) (trials s + 1))
      (value (successes s) (trials s + 1)) (fun z hz => by
        obtain ⟨n, cases⟩ := counts z hz
        by_cases h : hit z
        · rw [ite_eq_left h, n, show successes z.2 = successes s + 1 from h]
        · rw [ite_eq_right h, n, cases.resolve_left h]),
    tsum_prEvent_mul_of_const_on_support m fun z hz => by rw [(counts z hz).1],
    prEvent_not_eq_one_sub, rate, trial (by rw [← rate]; exact prEvent_le_one ..)]
  push_cast
  ring

/-- **One step of the first moment.**

One query raises the expected successes exactly as much as `p` times the expected trials. -/
theorem CountsTrialsUncapped.mean_step_successes {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} {p : ℝ} (law : CountsTrialsUncapped so trials successes p)
    (t : spec.Domain) (s : σ) :
    let m := (so t).run s
    (∑' z, Pr{let u ← m}[u = z] * (successes z.2 : ℝ≥0∞)) + ENNReal.ofReal p * trials s =
      successes s + ∑' z, Pr{let u ← m}[u = z] * (ENNReal.ofReal p * trials z.2) := by
  refine law.mean_step (fun v _ => v) _ (fun le v _ => ?_) t s
  push_cast
  calc ENNReal.ofReal p * (v + 1) + (1 - ENNReal.ofReal p) * v
      = (ENNReal.ofReal p + (1 - ENNReal.ofReal p)) * v + ENNReal.ofReal p := by ring
    _ = v + ENNReal.ofReal p := by rw [add_tsub_cancel_of_le le, one_mul]

/-- Suppose each query raises the expected `value` exactly as much as the expected `cost * trials`.

Then a run raises the expected `value` by at most `cost` times its expected number of trials. -/
private theorem run_value_le {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} (value : ℕ → ℕ → ℝ≥0∞) {cost : ℝ≥0∞} (finite : cost ≠ ⊤)
    (step : ∀ t s,
      (∑' z, Pr{let u ← (so t).run s}[u = z] * value (successes z.2) (trials z.2)) +
        cost * trials s =
      value (successes s) (trials s) +
        ∑' z, Pr{let u ← (so t).run s}[u = z] * (cost * trials z.2))
    (oa : OracleComp spec γ) (s : σ) :
    let m := (simulateQ so oa).run s
    (∑' z, Pr{let u ← m}[u = z] * value (successes z.2) (trials z.2)) + cost * trials s ≤
      value (successes s) (trials s) + cost * ∑' z, Pr{let u ← m}[u = z] * (trials z.2 : ℝ≥0∞) := by
  intro m
  have run := QueryImpl.run_compensated so (fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun b => value (successes b) (trials b)) (fun b => cost * trials b)
    (fun _ _ => ENNReal.mul_ne_top finite (ENNReal.natCast_ne_top _))
    (fun t b _ => (step t b).le) oa s trivial
  convert run using 2
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun z => mul_left_comm _ _ _

/-- **First Wald identity.**

Let `so` count trials with success probability `p`, and run `oa` from any state `s`.

The expected final success count, plus `p` times the initial trial count, is bounded.

The bound is the initial success count plus `p` times the expected final trial count. -/
theorem CountsTrialsUncapped.run_successes_le {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} {p : ℝ} (law : CountsTrialsUncapped so trials successes p)
    (oa : OracleComp spec γ) (s : σ) :
    let m := (simulateQ so oa).run s
    (∑' z, Pr{let u ← m}[u = z] * (successes z.2 : ℝ≥0∞)) + ENNReal.ofReal p * trials s ≤
      successes s + ENNReal.ofReal p * ∑' z, Pr{let u ← m}[u = z] * (trials z.2 : ℝ≥0∞) :=
  run_value_le (fun v _ => v) ENNReal.ofReal_ne_top law.mean_step_successes oa s

/-- **Second Wald identity.**

Let `so` count trials with success probability `p > 0`, and run `oa` from any state `s`.

Take the squared centered count `(v / p - n) ^ 2` of the run.

Its expected final value, plus `(1 - p) / p` times the initial trial count, is bounded.

The bound is its initial value plus `(1 - p) / p` times the expected final trial count. -/
theorem CountsTrialsUncapped.run_centered_sq_le {so : QueryImpl spec (StateT σ ProbComp)}
    {trials successes : σ → ℕ} {p : ℝ} (hp : 0 < p)
    (law : CountsTrialsUncapped so trials successes p) (oa : OracleComp spec γ) (s : σ) :
    let m := (simulateQ so oa).run s
    (∑' z, Pr{let u ← m}[u = z] *
        ENNReal.ofReal (((successes z.2 : ℝ) / p - trials z.2) ^ 2)) +
      ENNReal.ofReal ((1 - p) / p) * trials s ≤
      ENNReal.ofReal (((successes s : ℝ) / p - trials s) ^ 2) +
        ENNReal.ofReal ((1 - p) / p) * ∑' z, Pr{let u ← m}[u = z] * (trials z.2 : ℝ≥0∞) := by
  let value (v n : ℕ) := ENNReal.ofReal (((v : ℝ) / p - n) ^ 2)
  refine run_value_le value ENNReal.ofReal_ne_top
    (law.mean_step value (ENNReal.ofReal ((1 - p) / p)) fun le v n => ?_) oa s
  have q := sub_nonneg.mpr (ENNReal.ofReal_le_one.mp le)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp.le, ← ENNReal.ofReal_mul hp.le,
    ← ENNReal.ofReal_mul q, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (div_nonneg q hp.le)]
  congr 1
  push_cast
  field_simp
  ring

end BernoulliMoment

/-! ## V4: retry loops and orbit scans

The selection weights of the first-accepted scans along the orbits of a permutation. -/

namespace AcceptedScan

open OracleComp.AcceptedScan

variable {A X Y : Type} [DecidableEq Y]

/-- Query the encoding of `x`, for at most `n` queries.

Return `x` and the answer if the answer is accepted, and otherwise retry at `step x`. -/
def retryLoop (accepted : Finset Y) (encode : X → A) (step : Equiv.Perm X) :
    ℕ → X → OracleComp (A →ₒ Y) (Option (X × Y))
  | 0, _ => pure none
  | n + 1, x => do
    let y ← liftM ((A →ₒ Y).query (encode x))
    if y ∈ accepted then pure (some (x, y)) else retryLoop accepted encode step n (step x)

/-- A retry loop of at most `n` queries from `x` is the first-accepted scan of the orbit of `x`. -/
theorem retryLoop_eq_scanWithAnswer (accepted : Finset Y) (encode : X → A) (step : Equiv.Perm X)
    (n : ℕ) (x : X) :
    retryLoop accepted encode step n x = scanWithAnswer accepted encode (orbit step n x) := by
  induction n generalizing x with
  | zero => simp [retryLoop, orbit, scanWithAnswer]
  | succ n ih => simp only [retryLoop, orbit_succ, scanWithAnswer, ih]

variable [SampleableType Y]

/-- The probability that a scan against the lazy random oracle from `cache` passes the position `x`.

It is one if the cached answer is rejected, and zero if it is accepted.

It is the rejection rate if `x` is not cached. -/
noncomputable def passFactor (accepted : Finset Y) (encode : X → A)
    (cache : (A →ₒ Y).QueryCache) (x : X) : ℝ≥0∞ :=
  match cache (encode x) with
  | some w => if w ∈ accepted then 0 else 1
  | none => Pr{let y ← $ᵗ Y}[y ∉ accepted]

/-- Sum the products of the pass factors for the `d` positions before `x`, over all `d < n`.

Suppose `x` has a cached accepted answer, and each scanned orbit has distinct encodings.

Then this weight is the sum over all starts of the probability of selecting `x`. -/
noncomputable def selectionWeight (accepted : Finset Y) (encode : X → A)
    (step : Equiv.Perm X) (n : ℕ) (cache : (A →ₒ Y).QueryCache) (x : X) : ℝ≥0∞ :=
  ∑ d ∈ Finset.range n, ∏ k ∈ Finset.Icc 1 d, passFactor accepted encode cache ((⇑step.symm)^[k] x)

section Weight

variable [DecidableEq A]

/-- One step of the scan selects the cached accepted `x` at the first position.

Otherwise it passes the first position and selects `x` later. -/
private theorem prEvent_scan_succ [DecidableEq X] (accepted : Finset Y) (encode : X → A)
    (step : Equiv.Perm X)
    (n : ℕ) (cache : (A →ₒ Y).QueryCache) {x : X} {w : Y} (cached : cache (encode x) = some w)
    (ok : w ∈ accepted) (r : X) (distinct : ((orbit step (n + 1) r).map encode).Nodup) :
    Pr{let z ← (simulateQ randomOracle (scan accepted encode (orbit step (n + 1) r))).run cache}[
        z.1 = some x] =
      (if r = x then 1 else 0) + passFactor accepted encode cache r *
        Pr{let z ← (simulateQ randomOracle
          (scan accepted encode (orbit step n (step r)))).run cache}[z.1 = some x] := by
  have tail := (List.nodup_cons.mp (by simpa only [orbit_succ, List.map_cons] using distinct)).2
  rw [probability_eq_fold accepted encode _ distinct, orbit_succ, List.foldr_cons,
    ← probability_eq_fold accepted encode _ tail]
  unfold passFactor
  cases hr : cache (encode r) with
  | some y =>
    by_cases yes : y ∈ accepted
    · simp [yes]
    · have : r ≠ x := by
        intro h; subst h; rw [hr, Option.some_inj] at cached; exact yes (cached ▸ ok)
      simp [yes, this]
  | none =>
    have : r ≠ x := by rintro rfl; simp [hr] at cached
    simp [this, prEvent_not_eq_one_sub]

/-- For one start `r`, the probability of selecting `x` is a sum of weights.

It sums the weights of the steps `d` at which the orbit of `r` reaches `x`. -/
private theorem prEvent_scan_eq_sum [DecidableEq X] (accepted : Finset Y) (encode : X → A)
    (step : Equiv.Perm X)
    (cache : (A →ₒ Y).QueryCache) {x : X} {w : Y} (cached : cache (encode x) = some w)
    (ok : w ∈ accepted) (n : ℕ) (r : X) (distinct : ((orbit step n r).map encode).Nodup) :
    Pr{let z ← (simulateQ randomOracle (scan accepted encode (orbit step n r))).run cache}[
        z.1 = some x] =
      ∑ d ∈ Finset.range n, if (⇑step)^[d] r = x then
        ∏ k ∈ Finset.Icc 1 d, passFactor accepted encode cache ((⇑step.symm)^[k] x) else 0 := by
  induction n generalizing r with
  | zero => simp [orbit]
  | succ n ih =>
    have tail := (List.nodup_cons.mp (by simpa only [orbit_succ, List.map_cons] using distinct)).2
    rw [prEvent_scan_succ accepted encode step n cache cached ok r distinct, ih (step r) tail,
      Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Function.iterate_succ_apply]
      split_ifs with h
      · rw [Finset.prod_Icc_succ_top (by omega), mul_comm]
        congr
        rw [← h, ← Function.iterate_succ_apply]
        exact (step.left_inv.iterate (d + 1) r).symm
      · rw [mul_zero]

/-- **Selection weight.**

Let the orbit of every start have distinct encodings, and let `x` have a cached accepted answer.

Sum over all starts `r` the probability that the scan of the orbit of `r` selects `x`.

The scans run against the lazy random oracle from `cache`, and the sum is the weight of `x`. -/
theorem sum_prEvent_scan_eq_selectionWeight [Fintype X] (accepted : Finset Y) (encode : X → A)
    (step : Equiv.Perm X) (n : ℕ) (distinct : ∀ r, ((orbit step n r).map encode).Nodup)
    (cache : (A →ₒ Y).QueryCache) {x : X} {w : Y} (cached : cache (encode x) = some w)
    (ok : w ∈ accepted) :
    ∑ r, Pr{let z ← (simulateQ randomOracle (scan accepted encode (orbit step n r))).run cache}[
        z.1 = some x] =
      selectionWeight accepted encode step n cache x := by
  classical
  simp_rw [prEvent_scan_eq_sum accepted encode step cache cached ok n _ (distinct _)]
  rw [Finset.sum_comm, selectionWeight]
  refine Finset.sum_congr rfl fun d _ => ?_
  have reach (r : X) : (⇑step)^[d] r = x ↔ r = (⇑step.symm)^[d] x :=
    ⟨fun h => h ▸ (step.left_inv.iterate d r).symm, fun h => h ▸ step.right_inv.iterate d x⟩
  simp only [reach, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The selection weight, for the scan that also returns the answer.

Summed over all starts, the scan selects the cached accepted `x` with its selection weight. -/
theorem sum_prEvent_scanWithAnswer_eq_selectionWeight [Fintype X] (accepted : Finset Y)
    (encode : X → A) (step : Equiv.Perm X) (n : ℕ)
    (distinct : ∀ r, ((orbit step n r).map encode).Nodup) (cache : (A →ₒ Y).QueryCache) {x : X}
    {w : Y} (cached : cache (encode x) = some w) (ok : w ∈ accepted) :
    ∑ r, Pr{let z ← (simulateQ randomOracle
        (scanWithAnswer accepted encode (orbit step n r))).run cache}[
        z.1.map Prod.fst = some x] =
      selectionWeight accepted encode step n cache x := by
  rw [← sum_prEvent_scan_eq_selectionWeight accepted encode step n distinct cache cached ok]
  simp [scan, simulateQ_map, StateT.run_map, prEvent_norm]

end Weight

/-- **Weights of one line.**

Let `s` be a set of positions whose cached answers are accepted.

Let the orbit of every start have distinct encodings, and let `p` be the acceptance rate.

Then `p` times the summed selection weights of `s` is bounded.

The bound is `p` times the number of occupied positions plus `1 - p` times the size of `s`. -/
theorem mul_sum_selectionWeight_le [Fintype X] (accepted : Finset Y) (encode : X → A)
    (cache : (A →ₒ Y).QueryCache) (s : Finset X)
    (good : ∀ x ∈ s, ∃ w, cache (encode x) = some w ∧ w ∈ accepted)
    (step : Equiv.Perm X) (n : ℕ) (distinct : ∀ r, ((orbit step n r).map encode).Nodup) :
    let p := Pr{let y ← $ᵗ Y}[y ∈ accepted]
    p * ∑ x ∈ s, selectionWeight accepted encode step n cache x ≤
      p * (occupied encode cache).card + (1 - p) * s.card := by
  classical
  have warm : s ⊆ occupied encode cache := fun x hx => by
    obtain ⟨w, hw, _⟩ := good x hx
    simp [occupied, hw]
  have mass := cyclic_selection_mass_le accepted encode cache s warm step n distinct
  simp only at mass ⊢
  refine le_of_eq_of_le ?_ mass
  congr 1
  simp_rw [prEvent_exists_finset_eq_sum s _
    (fun (x : X) (z : Option X × (A →ₒ Y).QueryCache) => z.1 = some x)
    (fun z i _ j _ hi hj => Option.some_injective _ (hi.symm.trans hj))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨w, cached, ok⟩ := good x hx
  exact (sum_prEvent_scan_eq_selectionWeight accepted encode step n distinct cache cached ok).symm

/-- **Weights of a family of lines.**

The bound for one line, summed over a finite family of lines.

Each line has its own encoding and its own set of cached accepted positions. -/
theorem mul_sum_sum_selectionWeight_le [Fintype X] {L : Type} (lines : Finset L)
    (accepted : Finset Y) (encode : L → X → A) (cache : (A →ₒ Y).QueryCache) (s : L → Finset X)
    (good : ∀ l ∈ lines, ∀ x ∈ s l, ∃ w, cache (encode l x) = some w ∧ w ∈ accepted)
    (step : Equiv.Perm X) (n : ℕ)
    (distinct : ∀ l ∈ lines, ∀ r, ((orbit step n r).map (encode l)).Nodup) :
    let p := Pr{let y ← $ᵗ Y}[y ∈ accepted]
    p * ∑ l ∈ lines, ∑ x ∈ s l, selectionWeight accepted (encode l) step n cache x ≤
      ∑ l ∈ lines, (p * (occupied (encode l) cache).card + (1 - p) * (s l).card) := by
  classical
  intro p
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l hl =>
    mul_sum_selectionWeight_le accepted (encode l) cache (s l) (good l hl) step n (distinct l hl)

end AcceptedScan

/-! ## V5: per-key bounds and fresh key queries

Fresh key queries in terms of per-key query bounds. -/

section V5

universe u w

variable {ι : Type u} {κ : Type w} {spec : OracleSpec.{u, u} ι} {α : Type u}

/-- A program makes fresh key queries exactly when two things hold on every path.

It queries each available key at most once, and it queries no key outside `available`. -/
theorem freshKeyQueries_iff_isQueryBoundP [DecidableEq κ] (key : ι → Option κ) (available : Set κ)
    (program : OracleComp spec α) :
    FreshKeyQueries key available program ↔
      (∀ c ∈ available, IsQueryBoundP program (fun q => key q = some c) 1) ∧
        AllQueriesSatisfy program (fun q => ∀ c, key q = some c → c ∈ available) := by
  induction program using OracleComp.inductionOn generalizing available with
  | pure x => simp [FreshKeyQueries.pure]
  | query_bind q next ih =>
    have fresh : FreshKeyQueries key available (liftM (spec.query q) >>= next) ↔
        (∀ c ∈ key q, c ∈ available) ∧ ∀ x, FreshKeyQueries key
          (match key q with | some c => available \ {c} | none => available) (next x) := Iff.rfl
    rw [fresh, allQueriesSatisfy_query_bind_iff]
    simp only [isQueryBoundP_query_bind_iff, ih]
    cases hq : key q with
    | none =>
      simp only [Option.mem_def, reduceCtorEq, IsEmpty.forall_iff, implies_true,
        true_and, not_false_eq_true, true_or, ite_false, forall_and]
      exact and_congr_left fun _ => ⟨fun h c hc u => h u c hc, fun h u c hc => h c hc u⟩
    | some c₀ =>
      simp only [Option.mem_def, Option.some.injEq, forall_eq', zero_lt_one, or_true, true_and]
      have zero (x) : IsQueryBoundP (next x) (fun q => key q = some c₀) 0 ↔
          AllQueriesSatisfy (next x) (fun q => ¬ key q = some c₀) := by
        rw [← isQueryBoundP_zero_iff]
        simp only [not_not]
      constructor
      · rintro ⟨hc₀, hk⟩
        refine ⟨fun c hc x => ?_, hc₀, fun x => (hk x).2.mono fun q h c hq => (h c hq).1⟩
        by_cases e : c₀ = c
        · subst e
          simp only [↓reduceIte, Nat.sub_self, zero]
          exact (hk x).2.mono fun q h hq => (h c₀ hq).2 rfl
        · simpa [e] using (hk x).1 c ⟨hc, Ne.symm e⟩
      · rintro ⟨hk, hc₀, hall⟩
        refine ⟨hc₀, fun x => ⟨fun c hc => ?_, ?_⟩⟩
        · simpa [Ne.symm hc.2] using hk c hc.1 x
        · have h0 := (zero x).1 (by simpa using hk c₀ hc₀ x)
          exact ((hall x).and h0).mono fun q h c hq =>
            ⟨h.1 c hq, fun e => h.2 (e ▸ hq)⟩

/-- Let each query be its own key.

A program then makes fresh key queries exactly when it makes each available query at most once.

It must also make no query outside `available`. -/
theorem freshKeyQueries_some_iff [DecidableEq ι] (available : Set ι)
    (program : OracleComp spec α) :
    FreshKeyQueries some available program ↔
      (∀ c ∈ available, IsQueryBoundP program (· = c) 1) ∧
        AllQueriesSatisfy program (· ∈ available) := by
  rw [freshKeyQueries_iff_isQueryBoundP]
  refine and_congr (forall₂_congr fun c _ => isQueryBoundP_congr_pred fun q => Option.some_inj) ?_
  simp only [Option.some_inj, forall_eq']

end V5

/-! ## A cost that grows by a fixed weight per counted query

L16's pathwise bound uses the form with an invariant and weight 2.

Its step bounds hold only from reveal-monotone states. -/

section StepWeight

universe u

variable {ι : Type u} {spec : OracleSpec.{u, u} ι} {α : Type u}

/-- A cost `f` that grows by at most `w` per query satisfying `p`, under an invariant `I`.

Let every outcome `(_, s')` of `(impl t).run s`, for every query `t` and state `s` with `I s`, have:

* `I s'`;
* `f s' ≤ f s + w` if `p t`;
* `f s' ≤ f s` if `¬ p t`.

Let `oa` make at most `n` queries satisfying `p`, and let `I s` hold.

Then `f s' ≤ f s + w * n` for every outcome `(_, s')` of `(simulateQ impl oa).run s`. -/
theorem IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ_of_inv
    {ι' : Type u} {spec' : OracleSpec ι'} {σ : Type u}
    {p : ι → Prop} [DecidablePred p]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} (I : σ → Prop) (f : σ → ℕ) (w : ℕ)
    (preserves : ∀ t s, I s → ∀ z ∈ support ((impl t).run s), I z.2)
    (hstep_p : ∀ t, p t → ∀ s, I s → ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s + w)
    (hstep_np : ∀ t, ¬ p t → ∀ s, I s → ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s)
    {oa : OracleComp spec α} {n : ℕ} (h : IsQueryBoundP oa p n) (s : σ) (hs : I s) :
    ∀ z ∈ support ((simulateQ impl oa).run s), f z.2 ≤ f s + w * n := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure x =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    intro z hz
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have tail := ih y.1 (h.2 y.1) y.2 (preserves t s hs y hy) z hz
    by_cases hpt : p t
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (h.1.resolve_left (not_not_intro hpt)).ne'
      have first := hstep_p t hpt s hs y hy
      simp only [hpt, ↓reduceIte, Nat.add_sub_cancel] at tail
      rw [Nat.mul_succ]
      omega
    · have first := hstep_np t hpt s hs y hy
      simp only [hpt, ↓reduceIte] at tail
      omega

/-- A cost `f` that grows by at most `w` per query satisfying `p`.

Let every outcome `(_, s')` of `(impl t).run s`, for every query `t` and state `s`, have:

* `f s' ≤ f s + w` if `p t`;
* `f s' ≤ f s` if `¬ p t`.

Let `oa` make at most `n` queries satisfying `p`.

Then `f s' ≤ f s + w * n` for every outcome `(_, s')` of `(simulateQ impl oa).run s`. -/
theorem IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ
    {ι' : Type u} {spec' : OracleSpec ι'} {σ : Type u}
    {p : ι → Prop} [DecidablePred p]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} (f : σ → ℕ) (w : ℕ)
    (hstep_p : ∀ t, p t → ∀ s, ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s + w)
    (hstep_np : ∀ t, ¬ p t → ∀ s, ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s)
    {oa : OracleComp spec α} {n : ℕ} (h : IsQueryBoundP oa p n) (s : σ) :
    ∀ z ∈ support ((simulateQ impl oa).run s), f z.2 ≤ f s + w * n :=
  IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ_of_inv (fun _ => True) f w
    (fun _ _ _ _ _ => trivial) (fun t ht s _ => hstep_p t ht s)
    (fun t ht s _ => hstep_np t ht s) h s trivial

end StepWeight

end XmssSecurity.Fresh
