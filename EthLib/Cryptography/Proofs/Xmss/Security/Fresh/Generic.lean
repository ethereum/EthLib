module

public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
public import VCVio.OracleComp.SimSemantics.StateT.Basic
public import VCVio.OracleComp.SimSemantics.StateT.UntilBad
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.CachingOracle

/-!
# Fresh leanXMSS proof, slice 0: the generic statements

The statements V1 to V7 of the blueprint, for arbitrary oracle specifications.

Placeholders stand in for VCVio declarations that the pin `de1c84d6a` lacks or has not built.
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

/-- V1: the lazy table of a stateful game and its final observation is one uniform table.

The proof is the collaborating session's `statefulTable`. -/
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
def forget : QueryImpl (AnnSpec R) (OracleComp (ofFn R)) :=
  fun y => liftM ((ofFn R).query y.1)

variable [∀ d, SampleableType (R d)] [∀ d, Fintype (R d)] [∀ d, DecidableEq (R d)]

/-- The lazy oracle on `ofFn R`, reached through annotated queries: its cache is keyed by `d`. -/
noncomputable def annotatedBase :
    QueryImpl (unifSpec + AnnSpec R) (StateT (ofFn R).QueryCache ProbComp) :=
  unifFwdImpl (ofFn R) + fun (y : (d : D) × Finset (R d)) => (ofFn R).randomOracle y.1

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

/-- V2: the flag is set with probability at most the expected final charge. -/
theorem prEvent_annotated_flag_le {α : Type} (oa : OracleComp (unifSpec + AnnSpec R) α)
    (c₀ : (ofFn R).QueryCache) :
    Pr{let z ← (simulateQ (annotated R) oa).run (c₀, (false, 0))}[z.2.2.1 = true] ≤
      expect ((simulateQ (annotated R) oa).run (c₀, (false, 0))) fun z => z.2.2.2 := by
  sorry

/-- V2 (a): forgetting the flag and the charge gives the lazy run of the forgetful program. -/
theorem annotated_run_proj {α : Type} (oa : OracleComp (unifSpec + AnnSpec R) α)
    (c₀ : (ofFn R).QueryCache) (q : Bool × ℝ≥0∞) :
    Prod.map id Prod.fst <$> (simulateQ (annotated R) oa).run (c₀, q) =
      (simulateQ (annotatedBase R) oa).run c₀ :=
  extendState_run_proj_eq _ _ oa c₀ q

end V2

/-! ## V3: Wald identities without a trial cap -/

/-- V3: a counter `n` and a success count `v` that a step advances by a `p`-coin, or not at all.

Then `v` is `p` times `n` in expectation, with the matching second moment. -/
theorem wald_of_steps {ι σ α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (n v : σ → ℕ) (p : ℝ≥0∞)
    (hp0 : p ≠ 0) (hp1 : p ≤ 1)
    (step : ∀ t s,
      (∀ z ∈ support ((impl t).run s), n z.2 = n s ∧ v z.2 = v s) ∨
      ((∀ z ∈ support ((impl t).run s), n z.2 = n s + 1 ∧ (v z.2 = v s ∨ v z.2 = v s + 1)) ∧
        Pr{let z ← (impl t).run s}[v z.2 = v s + 1] = p))
    (oa : OracleComp spec α) (s : σ) :
    let run := (simulateQ impl oa).run s
    expect run (fun z => v z.2) + p * n s ≤ v s + p * expect run (fun z => n z.2) ∧
    expect run (fun z => ENNReal.ofReal (((v z.2 : ℝ) / p.toReal - n z.2) ^ 2)) +
        ((1 - p) / p) * n s ≤
      ENNReal.ofReal (((v s : ℝ) / p.toReal - n s) ^ 2) +
        ((1 - p) / p) * expect run (fun z => n z.2) := by
  sorry

/-! ## V4: retry loops and orbit scans

`scanWithAnswer` and `orbit` copy VCVio's `AcceptedScan` definitions.

The pin has that module, but its build products are stale, so this slice does not import it. -/

section V4

variable {A X Y : Type} [DecidableEq Y]

/-- Placeholder for `OracleComp.AcceptedScan.scanWithAnswer`: the first accepted position. -/
def scanWithAnswer (accepted : Finset Y) (encode : X → A) :
    List X → OracleComp (A →ₒ Y) (Option (X × Y))
  | [] => pure none
  | x :: xs => do
    let y ← liftM ((A →ₒ Y).query (encode x))
    if y ∈ accepted then pure (some (x, y)) else scanWithAnswer accepted encode xs

/-- Placeholder for `OracleComp.AcceptedScan.orbit`: a start and its successive images. -/
def orbit (step : Equiv.Perm X) (n : Nat) (x : X) : List X :=
  List.ofFn fun i : Fin n => step^[i.val] x

/-- A retry loop: query `encode x`, stop at an accepted answer, else retry at `step x`. -/
def retryLoop (accepted : Finset Y) (encode : X → A) (step : Equiv.Perm X) :
    Nat → X → OracleComp (A →ₒ Y) (Option (X × Y))
  | 0, _ => pure none
  | n + 1, x => do
    let y ← liftM ((A →ₒ Y).query (encode x))
    if y ∈ accepted then pure (some (x, y)) else retryLoop accepted encode step n (step x)

/-- V4 (a): a retry loop is the scan of the orbit of its start. -/
theorem retryLoop_eq_scan (accepted : Finset Y) (encode : X → A) (step : Equiv.Perm X)
    (n : Nat) (x : X) :
    retryLoop accepted encode step n x = scanWithAnswer accepted encode (orbit step n x) := by
  sorry

variable [DecidableEq A] [Fintype X] [SampleableType Y]

/-- The factor of a position in the selection weight: 1, 0, or the rejection rate. -/
noncomputable def passFactor (accepted : Finset Y) (encode : X → A)
    (c : (A →ₒ Y).QueryCache) (x : X) : ℝ≥0∞ :=
  match c (encode x) with
  | some w => if w ∈ accepted then 0 else 1
  | none => Pr{let y ← $ᵗ Y}[y ∉ accepted]

/-- `W_c(x)`: the summed chance over starts that a scan of `n` steps passes to `x`. -/
noncomputable def selectionWeight (accepted : Finset Y) (encode : X → A) (step : Equiv.Perm X)
    (n : Nat) (c : (A →ₒ Y).QueryCache) (x : X) : ℝ≥0∞ :=
  ∑ d ∈ Finset.range n, ∏ k ∈ Finset.Icc 1 d, passFactor accepted encode c ((⇑step.symm)^[k] x)

/-- V4 (b): summed over all starts, a cached accepted position is selected with its weight. -/
theorem sum_prEvent_scan_select_eq (accepted : Finset Y) (encode : X → A) (step : Equiv.Perm X)
    (n : Nat) (distinct : ∀ r, ((orbit step n r).map encode).Nodup)
    (c : (A →ₒ Y).QueryCache) (x : X) (w : Y) (cached : c (encode x) = some w)
    (ok : w ∈ accepted) :
    ∑ r, Pr{let z ← (simulateQ randomOracle (scanWithAnswer accepted encode (orbit step n r))).run c}[
        z.1.map Prod.fst = some x] =
      selectionWeight accepted encode step n c x := by
  sorry

/-- Placeholder for `cyclic_selection_mass_le`, summed over a family of lines (V4 (c)).

Each line has its own encoding, and the weights of its cached accepted positions are summed. -/
theorem sum_cyclic_selection_mass_le {L : Type} (lines : Finset L) (accepted : Finset Y)
    (encode : L → X → A) (step : Equiv.Perm X) (n : Nat)
    (distinct : ∀ l r, ((orbit step n r).map (encode l)).Nodup) (c : (A →ₒ Y).QueryCache) :
    let p := Pr{let y ← $ᵗ Y}[y ∈ accepted]
    let occupied := fun l => Finset.univ.filter fun x : X => (c (encode l x)).isSome
    let good := fun l => Finset.univ.filter fun x : X =>
      ∃ w, c (encode l x) = some w ∧ w ∈ accepted
    p * ∑ l ∈ lines, ∑ x ∈ good l, selectionWeight accepted (encode l) step n c x ≤
      ∑ l ∈ lines, (p * (occupied l).card + (1 - p) * (good l).card) := by
  sorry

end V4

/-! ## V5: per-key bounds and fresh key queries

`FreshKeyQueries` copies VCVio `e67ca152d`, `RandomOracle/FreshKeys.lean:47`.

The pin lacks that module. -/

section V5

variable {ι κ : Type} {spec : OracleSpec ι} {α : Type}

/-- Placeholder for `OracleComp.FreshKeyQueries`: every path queries each key at most once. -/
def FreshKeyQueries (key : ι → Option κ) (available : Set κ) (program : OracleComp spec α) :
    Prop :=
  program.IsQueryBound available
    (fun q keys => ∀ c ∈ key q, c ∈ keys)
    (fun q keys => match key q with
      | some c => keys \ {c}
      | none => keys)

/-- V5: fresh key queries are per-key bounds of one, on available keys only. -/
theorem freshKeyQueries_iff (key : ι → Option κ) (available : Set κ)
    (program : OracleComp spec α) :
    FreshKeyQueries key available program ↔
      (∀ c ∈ available, ∀ _ : DecidablePred (fun t => key t = some c),
        IsQueryBoundP program (fun t => key t = some c) 1) ∧
      AllQueriesSatisfy program (fun t => ∀ c, key t = some c → c ∈ available) := by
  sorry

end V5

/-! ## Run logs

`runLog` and its agreement lemma copy VCVio `e67ca152d`, `QueryTracking/RunLog.lean:63,156`. -/

section RunLog

variable {ι : Type} {spec : OracleSpec ι} {α : Type}

/-- Placeholder for `OracleComp.runLog`: the queries of a run with fixed answers, with answers. -/
def runLog (ans : QueryImpl spec Id) (oa : OracleComp spec α) : QueryLog spec :=
  ((simulateQ (QueryImpl.withLogging ans) oa).run).2

/-- Placeholder for `evalWithAnswerFn_eq_of_forall_mem_runLog`. -/
theorem evalWithAnswerFn_eq_of_forall_mem_runLog {ans ans' : QueryImpl spec Id}
    {oa : OracleComp spec α} (h : ∀ e ∈ runLog ans oa, ans e.1 = ans' e.1) :
    evalWithAnswerFn ans oa = evalWithAnswerFn ans' oa := by
  sorry

end RunLog

/-! ## Agreement of sums of handlers

Copies VCVio `e67ca152d`, `StateT/UntilBad.lean:414`. -/

/-- Placeholder for `QueryImpl.agreeUntilBad_add_iff`. -/
theorem agreeUntilBad_add_iff {σ ιA ιB : Type} {specA : OracleSpec ιA} {specB : OracleSpec ιB}
    (implA₁ implA₂ : QueryImpl specA (StateT σ ProbComp))
    (implB₁ implB₂ : QueryImpl specB (StateT σ ProbComp)) (bad : σ → Prop) :
    QueryImpl.AgreeUntilBad (implA₁ + implB₁) (implA₂ + implB₂) bad ↔
      QueryImpl.AgreeUntilBad implA₁ implA₂ bad ∧ QueryImpl.AgreeUntilBad implB₁ implB₂ bad := by
  sorry

/-! ## V6: cache provenance under a stateful handler

Copies the statements of `QueryTracking/CacheProvenance.lean` in the VCVio worktree
`xmss-fresh-vlemmas` (commit `2509bb3a2`), not at the pin.

Targets are read from the state, so a signing step may set them during the run. -/

namespace CacheProvenance

variable {ι κ σ : Type} {spec : OracleSpec ι} {C : OracleSpec κ}

/-- A log entry: the key, the value written, and whether the key had a target when written. -/
abbrev Entry (C : OracleSpec κ) := (k : κ) × (C.Range k × Bool)

/-- Whether the target `P`, if there is one, holds of `v`. -/
def hit {k : κ} : Option (C.Range k → Bool) → C.Range k → Bool
  | some P, v => P v
  | none, _ => false

/-- Placeholder for `OracleComp.CacheProvenance.WritesOnce`: every step writes at most the one
fresh entry `written` names, and keeps every target that is set. -/
structure WritesOnce [DecidableEq κ] (so : QueryImpl spec (StateT σ ProbComp))
    (cache : σ → C.QueryCache)
    (tgt : σ → (k : κ) → Option (C.Range k → Bool))
    (written : (t : ι) → σ → spec.Range t → σ → Option ((k : κ) × C.Range k)) : Prop where
  cache_eq_of_none : ∀ t s z, z ∈ support ((so t).run s) → written t s z.1 z.2 = none →
    cache z.2 = cache s
  cache_eq_of_some : ∀ t s z, z ∈ support ((so t).run s) → ∀ k v,
    written t s z.1 z.2 = some ⟨k, v⟩ → cache s k = none ∧ cache z.2 = (cache s).cacheQuery k v
  frozen : ∀ t s z, z ∈ support ((so t).run s) → ∀ k P, tgt s k = some P → tgt z.2 k = some P

/-- Placeholder for `OracleComp.CacheProvenance.update`: log each write with its pre-step tag. -/
def update (tgt : σ → (k : κ) → Option (C.Range k → Bool))
    (written : (t : ι) → σ → spec.Range t → σ → Option ((k : κ) × C.Range k))
    (t : ι) (s : σ) (u : spec.Range t) (s' : σ) (q : List (Entry C) × Bool) :
    List (Entry C) × Bool :=
  match written t s u s' with
  | none => q
  | some ⟨k, v⟩ => (q.1 ++ [⟨k, (v, (tgt s k).isSome)⟩], q.2 || hit (tgt s k) v)

/-- Placeholder for `OracleComp.CacheProvenance.Provenance`. -/
structure Provenance [DecidableEq κ] (cache : σ → C.QueryCache)
    (tgt : σ → (k : κ) → Option (C.Range k → Bool)) (c₀ : C.QueryCache)
    (st : σ × List (Entry C) × Bool) : Prop where
  cache_eq_some_iff : ∀ k v, cache st.1 k = some v ↔
    c₀ k = some v ∨ ∃ b, (⟨k, (v, b)⟩ : Entry C) ∈ st.2.1
  nodup : (st.2.1.map Sigma.fst).Nodup
  fresh : ∀ e ∈ st.2.1, c₀ e.1 = none
  tagged : ∀ e ∈ st.2.1, e.2.2 = true → (tgt st.1 e.1).isSome
  flagged : ∀ e ∈ st.2.1, e.2.2 = true → ∀ P, tgt st.1 e.1 = some P → P e.2.1 = true →
    st.2.2 = true

variable [DecidableEq κ] {so : QueryImpl spec (StateT σ ProbComp)} {cache : σ → C.QueryCache}
  {tgt : σ → (k : κ) → Option (C.Range k → Bool)}
  {written : (t : ι) → σ → spec.Range t → σ → Option ((k : κ) × C.Range k)}

/-- V6, placeholder for `OracleComp.CacheProvenance.provenance_of_mem_support`. -/
theorem provenance_of_mem_support {α : Type} (law : WritesOnce so cache tgt written)
    (oa : OracleComp spec α) (s₀ : σ) :
    ∀ z ∈ support ((simulateQ (so.extendState (update tgt written)) oa).run (s₀, [], false)),
      Provenance cache tgt (cache s₀) z.2 := by
  sorry

/-- Placeholder for `OracleComp.CacheProvenance.writesOnce_withCaching`. -/
theorem writesOnce_withCaching [DecidableEq ι] (so : QueryImpl spec ProbComp)
    (tgt : spec.QueryCache → (t : ι) → Option (spec.Range t → Bool))
    (frozen : ∀ c t u k P, c t = none → tgt c k = some P → tgt (c.cacheQuery t u) k = some P) :
    WritesOnce so.withCaching id tgt
      (fun t c u _ => if (c t).isNone then some ⟨t, u⟩ else none) := by
  sorry

end CacheProvenance

/-! ## A cost that grows by a fixed weight per counted query

Copies `QueryBound/StepWeight.lean` in the VCVio worktree `xmss-fresh-vlemmas` (commit
`e3d37337f`), not at the pin. L16's pathwise bound uses it with weight 2. -/

/-- Placeholder for `OracleComp.IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ`. -/
theorem IsQueryBoundP.cost_le_mul_of_mem_support_run_simulateQ
    {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {σ α : Type}
    {p : ι → Prop} [DecidablePred p]
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} (f : σ → ℕ) (w : ℕ)
    (hstep_p : ∀ t, p t → ∀ s, ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s + w)
    (hstep_np : ∀ t, ¬ p t → ∀ s, ∀ z ∈ support ((impl t).run s), f z.2 ≤ f s)
    {oa : OracleComp spec α} {n : ℕ} (h : IsQueryBoundP oa p n) (s : σ) :
    ∀ z ∈ support ((simulateQ impl oa).run s), f z.2 ≤ f s + w * n := by
  sorry

/-! ## V7: descent along a path of slots -/

/-- V7: on a path whose every honest parent pins its child, a final match forces honesty or `Flag`.

`Prov` says that a cached input in a slot that matches the slot's target is honest, or `Flag`. -/
theorem descent {I K Y V : Type} (c : (I →ₒ Y).QueryCache) (slot : I → Option K)
    (honest : K → I) (target : K → V) (out : Y → V) (Flag : Prop)
    (prov : ∀ x k u, c x = some u → slot x = some k → out u = target k → x = honest k ∨ Flag)
    (path : List (I × K))
    (inDom : ∀ p ∈ path, (c p.1).isSome ∧ slot p.1 = some p.2)
    (edge : ∀ j (hj : j + 1 < path.length), path[j + 1].1 = honest path[j + 1].2 →
      ∀ u, c path[j].1 = some u → out u = target path[j].2)
    (last : ∀ p ∈ path.getLast?, ∀ u, c p.1 = some u → out u = target p.2) :
    Flag ∨ ∀ p ∈ path, p.1 = honest p.2 := by
  sorry

end XmssSecurity.Fresh
