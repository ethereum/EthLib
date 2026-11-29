module

public import EthLib.Cryptography.Proofs.HashSig.CachedReads
public import EthLib.Cryptography.Proofs.Sphincs.Security.SphincsSecurity.LazyRun.Presample

/-!
# Honest reads in the lazy comparison

A potential pays for each query out of its budget, but an honest read is free.

So an honest read must be harmless.

A raw input is harmless when it is unparsed, and either in the initial cache or untargeted.

From a prepared state it keeps the invariant at the same probe count, and the weight in the mean.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open OracleSpec.QueryCache (CachedAnswer)

namespace SphincsSecurity.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R] {H : Type} [HonestReads H D]
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-! ### Harmless raw inputs -/

/-- A raw input that an honest read may stand for: unparsed, and prepared or untargeted.

An unparsed input guesses no row.

A prepared input is answered from the cache, with the state unchanged.

A fresh answer at an untargeted input creates no debt. -/
def HonestGood (bytes : D) : Prop :=
  model.parse bytes = none ∧ (initial bytes ≠ none ∨ tg.kind bytes = .none)

/-- The answers that a run from a prepared state gives.

An honest read of a prepared input gets its cached answer, and every other query gets any answer. -/
def PreparedAnswer : (input : (SourceCostSpec D R ι H).Domain) →
    Set ((SourceCostSpec D R ι H).Range input)
  | .inr (.inr honest) => CachedAnswer initial (HonestReads.toInput honest)
  | .inl _ => Set.univ
  | .inr (.inl _) => Set.univ

/-- If the query is an honest read, its raw input is harmless. -/
def HonestQueryGood (input : (SourceCostSpec D R ι H).Domain) : Prop :=
  ∀ honest, input = .inr (.inr honest) → HonestGood tg initial model (HonestReads.toInput honest)

/-- Every honest read that a run from a prepared state reaches stands for a harmless raw input.

Such a run gives the cached answer to an honest read of a prepared input.

A state is prepared when it extends the initial cache. -/
def HonestOkFrom {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) : Prop :=
  allPathsSatisfy (HonestQueryGood tg initial model) (fun _ => True) (PreparedAnswer initial)
    computation

omit [Params] [Fintype ι] [SampleableType R] in
theorem honestOkFrom_pure {α : Type} (value : α) :
    HonestOkFrom tg initial model (pure value : OracleComp (SourceCostSpec D R ι H) α) := by
  simp [HonestOkFrom]

omit [Params] [Fintype ι] [SampleableType R] in
theorem honestOkFrom_query_bind {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α) :
    HonestOkFrom tg initial model (liftM ((SourceCostSpec D R ι H).query input) >>= next) ↔
      HonestQueryGood tg initial model input ∧
        ∀ value ∈ PreparedAnswer initial input, HonestOkFrom tg initial model (next value) :=
  allPathsSatisfy_query_bind input next

omit [Params] [Fintype ι] [SampleableType R] in
theorem HonestOkFrom.bind {α β : Type} {first : OracleComp (SourceCostSpec D R ι H) α}
    {next : α → OracleComp (SourceCostSpec D R ι H) β}
    (hfirst : HonestOkFrom tg initial model first)
    (hnext : ∀ value, HonestOkFrom tg initial model (next value)) :
    HonestOkFrom tg initial model (first >>= next) :=
  allPathsSatisfy_bind _ _ hfirst hnext

omit [Params] [Fintype ι] [SampleableType R] in
theorem honestOkFrom_sequenceFin {α : Type} {n : ℕ}
    (computation : Fin n → OracleComp (SourceCostSpec D R ι H) α)
    (h : ∀ i, HonestOkFrom tg initial model (computation i)) :
    HonestOkFrom tg initial model (EthLib.Cryptography.HashSig.sequenceFin computation) :=
  EthLib.Cryptography.HashSig.allPathsSatisfy_sequenceFin _ _ computation h

omit [Params] [Fintype ι] [SampleableType R] [HonestReads H D] in
/-- Computations run from the last index down, stopping at a failure, reach what each reaches. -/
theorem _root_.SphincsSecurity.Concrete.allPathsSatisfy_sequenceDep {τ : Type}
    {spec : OracleSpec τ} (queryPred : τ → Prop) (possible : (input : τ) → Set (spec.Range input)) :
    ∀ {n : ℕ} {α : Fin n → Type} (computation : (i : Fin n) → OracleComp spec (Option (α i))),
      (∀ i, allPathsSatisfy queryPred (fun _ => True) possible (computation i)) →
        allPathsSatisfy queryPred (fun _ => True) possible (Concrete.sequenceDep computation)
  | 0, _, _, _ => by simp [Concrete.sequenceDep]
  | n + 1, α, computation, h => by
      rw [Concrete.sequenceDep]
      refine allPathsSatisfy_bind _ _ (h (Fin.last n)) fun last => ?_
      cases last with
      | none => simp
      | some last =>
          refine allPathsSatisfy_bind _ _ (Concrete.allPathsSatisfy_sequenceDep queryPred possible
            (α := fun i => α i.castSucc) (fun i => computation i.castSucc)
            fun i => h i.castSucc) fun init => ?_
          cases init <;> simp

omit [Params] [Fintype ι] [SampleableType R] in
theorem honestOkFrom_sequenceDep {n : ℕ} {α : Fin n → Type}
    (computation : (i : Fin n) → OracleComp (SourceCostSpec D R ι H) (Option (α i)))
    (h : ∀ i, HonestOkFrom tg initial model (computation i)) :
    HonestOkFrom tg initial model (Concrete.sequenceDep computation) :=
  Concrete.allPathsSatisfy_sequenceDep _ _ computation h

omit [Params] [Fintype ι] [SampleableType R] in
/-- A computation that makes no honest read reads honestly. -/
theorem honestOkFrom_of_allQueriesSatisfy {α : Type}
    {computation : OracleComp (SourceCostSpec D R ι H) α}
    (h : computation.AllQueriesSatisfy fun input => ∀ honest, input ≠ .inr (.inr honest)) :
    HonestOkFrom tg initial model computation :=
  allPathsSatisfy_of_allQueriesSatisfy _ _
    (h.mono fun _ hinput honest heq => absurd heq (hinput honest))

omit [Params] [Fintype ι] [SampleableType R] in
theorem honestOkFrom_reveal (coordinate : ι) :
    HonestOkFrom tg initial model (reveal (H := H) (D := D) (R := R) coordinate) := by
  refine honestOkFrom_of_allQueriesSatisfy tg initial model ?_
  rw [reveal, allQueriesSatisfy_query_iff]
  exact fun _ h => by cases h

omit [Params] [Fintype ι] [SampleableType R] in
/-- An honest read of a harmless raw input, then continuations that read honestly, reads honestly.

Only the continuations at the answers that a prepared state allows are constrained. -/
theorem honestOkFrom_honestRead_bind {α : Type} (honest : H)
    (next : R → OracleComp (SourceCostSpec D R ι H) α)
    (hgood : HonestGood tg initial model (HonestReads.toInput honest))
    (hnext : ∀ value ∈ CachedAnswer initial (HonestReads.toInput honest),
      HonestOkFrom tg initial model (next value)) :
    HonestOkFrom tg initial model (honestRead (D := D) (R := R) (ι := ι) honest >>= next) :=
  (honestOkFrom_query_bind tg initial model (.inr (.inr honest)) next).2
    ⟨fun honest' h => by cases h; exact hgood, hnext⟩

/-! ### A harmless honest read keeps the invariant and the weight -/

omit [Params] [Fintype ι] in
/-- A harmless honest read is the outside read of its raw input. -/
theorem costStep_honest_good (honest : H) (state : DebtState D R ι)
    (hgood : HonestGood tg initial model (HonestReads.toInput honest)) :
    costStep model (.inr (.inr honest)) state =
      readOutside (HonestReads.toInput honest) state := by
  rw [costStep_honest, costStep_inl]
  exact lazyStep_unparsed model _ state hgood.1

omit [Params] [Fintype ι] in
/-- A prepared raw input is answered from the cache, with the state unchanged. -/
theorem readOutside_prepared (bytes : D) (state : DebtState D R ι)
    (hprepared : Prepared initial state) (hi : initial bytes ≠ none) :
    ∃ output, readOutside bytes state = pure (output, state) := by
  obtain ⟨output, hout⟩ := Option.ne_none_iff_exists'.mp hi
  exact ⟨output, readOutside_cached bytes state output (hprepared bytes output hout)⟩

omit [Params] in
/-- A harmless honest read keeps the invariant at the same probe count. -/
theorem inv_honest (honest : H) (state : DebtState D R ι) (probes : ℕ)
    (hinv : Inv tg initial state probes)
    (hgood : HonestGood tg initial model (HonestReads.toInput honest))
    (result : R × DebtState D R ι)
    (hresult : result ∈ support (costStep model (.inr (.inr honest)) state)) :
    Inv tg initial result.2 probes := by
  rw [costStep_honest_good tg initial model honest state hgood] at hresult
  rcases hgood.2 with hi | hk
  · obtain ⟨output, hout⟩ := readOutside_prepared initial _ state hinv.prepared hi
    rw [hout, mem_support_pure_iff] at hresult
    rw [hresult]
    exact hinv
  · exact inv_readOutside_none tg initial _ state probes hinv hk result hresult

omit [Params] in
/-- A harmless honest read keeps the weight in the mean. -/
theorem meanWeight_honest (honest : H) (state : DebtState D R ι)
    (hprepared : Prepared initial state)
    (hgood : HonestGood tg initial model (HonestReads.toInput honest)) :
    meanWeight tg initial (costStep model (.inr (.inr honest)) state) =
      weight tg initial state := by
  rw [costStep_honest_good tg initial model honest state hgood]
  rcases hgood.2 with hi | hk
  · obtain ⟨output, hout⟩ := readOutside_prepared initial _ state hprepared hi
    rw [meanWeight, hout, OracleComp.tsum_prEvent_pure_mul]
  · exact meanWeight_readOutside_none tg initial _ state hk hprepared

omit [Params] [Fintype ι] in
/-- The honest case of a potential's induction.

From a prepared state, an honest read that the run reaches is harmless.

Every result of its step leaves a continuation that again reads honestly. -/
theorem honestOkFrom_step {α : Type} (honest : H)
    (next : R → OracleComp (SourceCostSpec D R ι H) α) (state : DebtState D R ι)
    (hprepared : Prepared initial state)
    (h : HonestOkFrom tg initial model
      (liftM ((SourceCostSpec D R ι H).query (.inr (.inr honest))) >>= next)) :
    HonestGood tg initial model (HonestReads.toInput honest) ∧
      ∀ result ∈ support (costStep model (.inr (.inr honest)) state),
        HonestOkFrom tg initial model (next result.1) := by
  obtain ⟨hin, hrest⟩ := (honestOkFrom_query_bind tg initial model (.inr (.inr honest)) next).1 h
  have hgood := hin honest rfl
  refine ⟨hgood, fun result hresult => hrest result.1 ?_⟩
  rw [costStep_honest_good tg initial model honest state hgood] at hresult
  intro output hout
  rw [readOutside_cached _ state output (hprepared _ output hout), mem_support_pure_iff] at hresult
  rw [hresult]

end SphincsSecurity.Security.HiddenDebt
