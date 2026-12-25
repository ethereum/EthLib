module

public import EthLib.Cryptography.Proofs.ChargeBound
public import EthLib.Cryptography.Proofs.LazyPermutation
public import EthLib.Cryptography.Proofs.RandomOracleRelabel
import PolyFun.PFunctor.Free.Cost.Loops

/-!
# Proofs: indifferentiability from a random oracle

A hash `H` built on a permutation `π` is compared with a random oracle.

This is Definition 1 of [Bertoni, Daemen, Peeters, Van Assche, Eurocrypt 2008][sponge], §2.

Their §2 quotes it from their reference [7].

A game here is a functionality-respecting single-stage game.

Such games are those of [Ristenpart, Shacham, Shrimpton][rss], §3.

For such a game, the composition below is their Theorem 3.1.

[sponge]: https://keccak.team/files/SpongeIndifferentiability.pdf
[rss]: https://hovav.net/ucsd/dist/revindiff.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Indifferentiability

open OracleComp OracleSpec ENNReal LazyPermutation

variable {A Msg Dg σ : Type}

/-! ## The two worlds

A game asks two oracles, the hash and the permutation in both directions, and returns a bit.
-/

/-- The oracles of the ideal world: coins and the random oracle of messages. -/
abbrev RomSpec (Msg Dg : Type) := unifSpec + (Msg →ₒ Dg)

/-- The oracles of a game on the primitive `P`: coins, the primitive, and the hash. -/
abbrev PrimGameSpec {κ : Type} (P : OracleSpec κ) (Msg Dg : Type) := (unifSpec + P) + (Msg →ₒ Dg)

/-- The oracles of a game: coins, the permutation in both directions, and the hash. -/
abbrev GameSpec (A Msg Dg : Type) := PrimGameSpec (PermSpec A) Msg Dg

/-- The real world: the permutation `π` in both directions, and the hash `H` built on `π`. -/
def realImpl (H : (A → A) → Msg → Dg) (π : Equiv.Perm A) :
    QueryImpl (GameSpec A Msg Dg) ProbComp :=
  permImpl π + (⟨fun m => pure (H π m)⟩ : QueryImpl (Msg →ₒ Dg) ProbComp)

/-- The ideal world: coins and hash calls go to the random oracle.

The simulator answers the primitive. -/
def idealImpl {κ : Type} {P : OracleSpec κ}
    (S : QueryImpl P (StateT σ (OracleComp (RomSpec Msg Dg)))) :
    QueryImpl (PrimGameSpec P Msg Dg) (StateT σ (OracleComp (RomSpec Msg Dg))) where
  toFun
    | .inl (.inl n) =>
      (liftM ((RomSpec Msg Dg).query (.inl n)) : OracleComp (RomSpec Msg Dg) (Fin (n + 1)))
    -- The simulator keeps a state, flips coins and asks the random oracle, but sees no hash call.
    | .inl (.inr q) => S q
    | .inr m => (liftM ((RomSpec Msg Dg).query (.inr m)) : OracleComp (RomSpec Msg Dg) Dg)

/-- The game in the random-oracle model whose primitive calls the simulator answers.

The simulator starts in the state `s₀`. -/
def romGame {κ : Type} {P : OracleSpec κ}
    (S : QueryImpl P (StateT σ (OracleComp (RomSpec Msg Dg)))) (s₀ : σ)
    (game : OracleComp (PrimGameSpec P Msg Dg) Bool) : OracleComp (RomSpec Msg Dg) Bool :=
  (simulateQ (idealImpl S) game).run' s₀

/-- The chance that a game returns `true` in the real world. -/
noncomputable def realProb [FinEnum A] (H : (A → A) → Msg → Dg)
    (game : OracleComp (GameSpec A Msg Dg) Bool) : ℝ≥0∞ :=
  -- In the real world the permutation is uniform.
  Pr{let π ← $ᵗ (Equiv.Perm A); let b ← simulateQ (realImpl H π) game}[b = true]

/-- The chance that a game in the random-oracle model returns `true`.

The random oracle starts with no answer. -/
noncomputable def romProb [DecidableEq Msg] [SampleableType Dg]
    (game : OracleComp (RomSpec Msg Dg) Bool) : ℝ≥0∞ :=
  Pr{let b ← (simulateQ (Msg →ₒ Dg).romImpl game).run' ∅}[b = true]

/-! ## The cost of a game

The cost of Bertoni et al., §3.5, replaces the query count.
-/

/-- The cost of a call: nothing for coins, 1 for the permutation, and `hashCost m` for a hash. -/
def queryCost (hashCost : Msg → ℕ) : (ℕ ⊕ (A ⊕ A)) ⊕ Msg → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr m => hashCost m

/-- A game whose calls cost at most `N` in total, on every run. -/
def WithinCost (hashCost : Msg → ℕ) {α : Type} (game : OracleComp (GameSpec A Msg Dg) α)
    (N : ℕ) : Prop :=
  IsQueryBound game N (fun t n => queryCost hashCost t ≤ n) fun t n => n - queryCost hashCost t

/-- A game within a cost stays within it when no hash costs more. -/
theorem WithinCost.mono {hashCost hashCost' : Msg → ℕ} (hle : ∀ m, hashCost' m ≤ hashCost m)
    {α : Type} {game : OracleComp (GameSpec A Msg Dg) α} {N : ℕ} (h : WithinCost hashCost game N) :
    WithinCost hashCost' game N := by
  unfold WithinCost at h ⊢
  rw [IsQueryBound, ← PFunctor.FreeM.isChargeBound_iff_isRollBound_nat] at h ⊢
  -- A coin and a permutation query cost the same, and a hash costs no more.
  exact h.mono_charge fun t => by rcases t with (_ | _) | _ <;> simp [queryCost, hle]

/-! ## Indifferentiability -/

/-- A simulator that asks its random oracles at most once in all for each call, from every state.

Its coins are free.

Beside the coins, its random oracles can be any oracle specification.

The simulator of Bertoni et al., §4.3, Algorithm 3, asks its oracle at most once per call.

Their oracle returns outputs of any length; here each query has a fixed output type.

A version of their simulator that draws the other output bits itself is such a simulator. -/
def AsksOnce {κ : Type} {P : OracleSpec κ} {ι : Type} {ro : OracleSpec ι}
    (S : QueryImpl P (StateT σ (OracleComp (unifSpec + ro)))) : Prop :=
  ∀ t s, IsQueryBoundP ((S t).run s) (·.isRight = true) 1

/-- **Indifferentiability from a random oracle on the primitive `P`, with bound `ε`.**

One simulator, with one start state, asks the random oracle at most once per call.

Against it, a game within `N` by `Within` wins within `ε N` of its real chance `real`. -/
def IndifferentiableOn {κ : Type} (P : OracleSpec κ) [DecidableEq Msg] [SampleableType Dg]
    (real : OracleComp (PrimGameSpec P Msg Dg) Bool → ℝ≥0∞)
    (Within : OracleComp (PrimGameSpec P Msg Dg) Bool → ℕ → Prop) (ε : ℕ → ℝ≥0∞) : Prop :=
  ∃ (σ : Type) (s₀ : σ) (S : QueryImpl P (StateT σ (OracleComp (RomSpec Msg Dg)))),
    AsksOnce S ∧
    ∀ (game : OracleComp (PrimGameSpec P Msg Dg) Bool) (N : ℕ), Within game N →
      real game ≤ romProb (romGame S s₀ game) + ε N ∧
        romProb (romGame S s₀ game) ≤ real game + ε N

/-- A larger bound keeps indifferentiability. -/
theorem IndifferentiableOn.mono {κ : Type} {P : OracleSpec κ} [DecidableEq Msg]
    [SampleableType Dg] {real : OracleComp (PrimGameSpec P Msg Dg) Bool → ℝ≥0∞}
    {Within : OracleComp (PrimGameSpec P Msg Dg) Bool → ℕ → Prop} {ε ε' : ℕ → ℝ≥0∞}
    (h : IndifferentiableOn P real Within ε) (hε : ∀ N, ε N ≤ ε' N) :
    IndifferentiableOn P real Within ε' := by
  obtain ⟨σ, s₀, S, hS, hgame⟩ := h
  exact ⟨σ, s₀, S, hS, fun game N hN => ⟨(hgame game N hN).1.trans (add_le_add le_rfl (hε N)),
    (hgame game N hN).2.trans (add_le_add le_rfl (hε N))⟩⟩

/-- **A random-oracle bound carries over to the real world**, with the bound `ε N` added. -/
theorem IndifferentiableOn.le_add_of_romProb_le
    -- The primitive `P` has its queries indexed by `κ`.
    {κ : Type} {P : OracleSpec κ} [DecidableEq Msg] [SampleableType Dg]
    -- The value `real` gives the chance that a game wins in the real world.
    {real : OracleComp (PrimGameSpec P Msg Dg) Bool → ℝ≥0∞}
    -- The relation `Within` says which games are within which cost.
    {Within : OracleComp (PrimGameSpec P Msg Dg) Bool → ℕ → Prop}
    -- The bound `ε` is a function of the cost.
    {ε : ℕ → ℝ≥0∞}
    -- The real world is indifferentiable from a random oracle with bound `ε`.
    (h : IndifferentiableOn P real Within ε)
    -- The game `game` may ask the coins, the primitive and the hash.
    {game : OracleComp (PrimGameSpec P Msg Dg) Bool}
    -- The game is within the cost `N`.
    {N : ℕ} (hN : Within game N)
    -- The value `δ` is a bound on a chance.
    {δ : ℝ≥0∞}
    -- Against every simulator that asks the random oracle at most once a call, it wins at most `δ`.
    (hδ : ∀ (σ : Type) (s₀ : σ) (S : QueryImpl P (StateT σ (OracleComp (RomSpec Msg Dg)))),
      AsksOnce S → romProb (romGame S s₀ game) ≤ δ) :
    -- In the real world the game wins at most `δ + ε N`.
    real game ≤ δ + ε N := by
  obtain ⟨σ, s₀, S, hS, hgame⟩ := h
  exact (hgame game N hN).1.trans (add_le_add (hδ σ s₀ S hS) le_rfl)

/-- **Indifferentiability from a random oracle, with bound `ε` on the cost.**

One simulator, with one start state, serves every game.

It asks the random oracle at most once per call.

A game that costs at most `N` returns `true` with chances in the two worlds at most `ε N` apart.

The definition is Definition 1 of Bertoni et al., §2, without the bounds on running times.

Definition 1 also bounds the running times of the game and the simulator. -/
def Indifferentiable [FinEnum A] [DecidableEq Msg] [SampleableType Dg]
    (H : (A → A) → Msg → Dg) (hashCost : Msg → ℕ) (ε : ℕ → ℝ≥0∞) : Prop :=
  IndifferentiableOn (PermSpec A) (realProb H) (WithinCost hashCost) ε

/-- A larger bound keeps indifferentiability. -/
theorem Indifferentiable.mono [FinEnum A] [DecidableEq Msg] [SampleableType Dg]
    {H : (A → A) → Msg → Dg} {hashCost : Msg → ℕ} {ε ε' : ℕ → ℝ≥0∞}
    (h : Indifferentiable H hashCost ε) (hε : ∀ N, ε N ≤ ε' N) :
    Indifferentiable H hashCost ε' :=
  IndifferentiableOn.mono h hε

/-- The exact term of Bertoni et al., §4.3, Lemma 5, for rate `r`, capacity `c` and a cost `N`.

It is `1 - prod_{i < N} (1 - (i + 1) / 2^c) / (1 - i / (2^r 2^c))`, computed in the reals.

Their Lemma 5 bounds the advantage by this term for `N` below `2^c`.

Their Theorem 2 rests on that lemma.

From `N = 2^c` on, a factor of the product is zero, so the term is 1. -/
noncomputable def spongeExact (r c N : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - ∏ i ∈ Finset.range N,
    (1 - ((i : ℝ) + 1) / 2 ^ c) / (1 - (i : ℝ) / (2 ^ r * 2 ^ c)))

/-- The closed form of Bertoni et al., §4.3, equation (6), for rate `r` and capacity `c`.

It is `x = ((1 - 2^-r) N^2 + (1 + 2^-r) N) / 2^(c + 1)`, for a cost `N`.

For `N` well below `2^c`, equation (6) approximates the exact term by `1 - e^-x`.

Equation (6) then notes that `1 - e^-x` is below `x`.

EthLib proves that `x` bounds the exact term, for every `N`.

For `N` at least `2^c` the closed form is at least 1, so their condition `N < 2^c` costs nothing. -/
noncomputable def spongeBound (r c N : ℕ) : ℝ≥0∞ :=
  ((1 - 2⁻¹ ^ r) * (N : ℝ≥0∞) ^ 2 + (1 + 2⁻¹ ^ r) * N) / 2 ^ (c + 1)

/-! ## The closed form and the exact term -/

/-- One factor of the exact term, in the reals.

It needs `a` positive, `b` at least 1, `n` nonnegative and `n + 1` at most `a`.

It needs the product `P` before the factor nonnegative and at most `1 - n / a`.

Then the product with the factor is nonnegative and at most `1 - (n + 1) / a`.

One minus the product grows by at most `(n + 1) / a - n / (b a)`. -/
private theorem spongeFactor_bounds {a b n P S : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hn : 0 ≤ n)
    (hna : n + 1 ≤ a) (h0 : 0 ≤ P) (h1 : P ≤ 1 - n / a) (h2 : 1 - P ≤ S) :
    0 ≤ P * ((1 - (n + 1) / a) / (1 - n / (b * a))) ∧
      P * ((1 - (n + 1) / a) / (1 - n / (b * a))) ≤ 1 - (n + 1) / a ∧
      1 - P * ((1 - (n + 1) / a) / (1 - n / (b * a))) ≤ S + ((n + 1) / a - n / (b * a)) := by
  have hba : n / (b * a) ≤ n / a :=
    div_le_div_of_nonneg_left hn ha (le_mul_of_one_le_left ha.le hb)
  have hna' : n / a < 1 := (div_lt_one ha).2 (by linarith)
  have hd : 0 < 1 - n / (b * a) := by linarith
  have hnum : 0 ≤ 1 - (n + 1) / a := sub_nonneg.2 ((div_le_one ha).2 hna)
  have hgap : 0 ≤ (n + 1) / a - n / (b * a) := by
    have : n / a ≤ (n + 1) / a := div_le_div_of_nonneg_right (by linarith) ha.le
    linarith
  have hPd : P ≤ 1 - n / (b * a) := h1.trans (by linarith)
  have hy : 0 ≤ (1 - (n + 1) / a) / (1 - n / (b * a)) := div_nonneg hnum hd.le
  have hdy : (1 - n / (b * a)) * ((1 - (n + 1) / a) / (1 - n / (b * a))) = 1 - (n + 1) / a :=
    mul_div_cancel₀ _ hd.ne'
  have hle : P * ((1 - (n + 1) / a) / (1 - n / (b * a))) ≤ 1 - (n + 1) / a :=
    (mul_le_mul_of_nonneg_right hPd hy).trans hdy.le
  refine ⟨mul_nonneg h0 hy, hle, ?_⟩
  have hstep : P * (1 - (1 - (n + 1) / a) / (1 - n / (b * a))) ≤ (n + 1) / a - n / (b * a) := by
    have hy1 : 1 - (1 - (n + 1) / a) / (1 - n / (b * a))
        = ((n + 1) / a - n / (b * a)) / (1 - n / (b * a)) := by
      rw [one_sub_div hd.ne']
      congr 1
      ring
    rw [hy1]
    calc P * (((n + 1) / a - n / (b * a)) / (1 - n / (b * a)))
        ≤ (1 - n / (b * a)) * (((n + 1) / a - n / (b * a)) / (1 - n / (b * a))) :=
          mul_le_mul_of_nonneg_right hPd (div_nonneg hgap hd.le)
      _ = (n + 1) / a - n / (b * a) := mul_div_cancel₀ _ hd.ne'
  nlinarith

/-- The closed form in the reals grows by `(N + 1) / 2^c - N / (2^r 2^c)` from `N` to `N + 1`. -/
private theorem closedForm_succ (r c N : ℕ) :
    ((1 - 2⁻¹ ^ r) * ((N + 1 : ℕ) : ℝ) ^ 2 + (1 + 2⁻¹ ^ r) * ((N + 1 : ℕ) : ℝ)) / 2 ^ (c + 1)
      = ((1 - 2⁻¹ ^ r) * (N : ℝ) ^ 2 + (1 + 2⁻¹ ^ r) * N) / 2 ^ (c + 1)
        + (((N : ℝ) + 1) / 2 ^ c - N / (2 ^ r * 2 ^ c)) := by
  rw [inv_pow]
  push_cast
  field_simp
  ring

/-- The product of the exact term in the reals, up to a cost `N` of at most `2^c`.

It is nonnegative and at most `1 - N / 2^c`, and one minus it is at most the closed form. -/
private theorem spongeProduct_bounds (r c : ℕ) {N : ℕ} (hN : N ≤ 2 ^ c) :
    0 ≤ ∏ i ∈ Finset.range N, (1 - ((i : ℝ) + 1) / 2 ^ c) / (1 - (i : ℝ) / (2 ^ r * 2 ^ c)) ∧
      ∏ i ∈ Finset.range N, (1 - ((i : ℝ) + 1) / 2 ^ c) / (1 - (i : ℝ) / (2 ^ r * 2 ^ c))
        ≤ 1 - (N : ℝ) / 2 ^ c ∧
      1 - ∏ i ∈ Finset.range N, (1 - ((i : ℝ) + 1) / 2 ^ c) / (1 - (i : ℝ) / (2 ^ r * 2 ^ c))
        ≤ ((1 - 2⁻¹ ^ r) * (N : ℝ) ^ 2 + (1 + 2⁻¹ ^ r) * N) / 2 ^ (c + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih (by omega)
    have hna : (n : ℝ) + 1 ≤ 2 ^ c := by exact_mod_cast hN
    have hb : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    obtain ⟨k0, k1, k2⟩ := spongeFactor_bounds (by positivity) hb (Nat.cast_nonneg n) hna h0 h1 h2
    rw [Finset.prod_range_succ, closedForm_succ]
    push_cast
    exact ⟨k0, k1, k2⟩

/-- The closed form in the extended reals is the one in the reals. -/
theorem spongeBound_eq_ofReal (r c N : ℕ) :
    spongeBound r c N
      = ENNReal.ofReal (((1 - 2⁻¹ ^ r) * (N : ℝ) ^ 2 + (1 + 2⁻¹ ^ r) * N) / 2 ^ (c + 1)) := by
  have hq : (0 : ℝ) ≤ 2⁻¹ ^ r := by positivity
  have hq1 : (0 : ℝ) ≤ 1 - 2⁻¹ ^ r := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_mul hq1, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sub _ hq, ENNReal.ofReal_add zero_le_one hq]
  simp [spongeBound, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos, inv_pow, ENNReal.inv_pow]

/-- **The closed form of equation (6) bounds the exact term of Lemma 5.**

This holds for every rate, capacity and cost.

From `N = 2^c` on, the exact term is 1 and the closed form is at least 1. -/
theorem spongeExact_le_spongeBound (r c N : ℕ) : spongeExact r c N ≤ spongeBound r c N := by
  rw [spongeExact, spongeBound_eq_ofReal]
  rcases le_or_gt N (2 ^ c) with hN | hN
  · exact ENNReal.ofReal_le_ofReal (spongeProduct_bounds r c hN).2.2
  · obtain ⟨h0, h1, h2⟩ := spongeProduct_bounds r c (le_refl (2 ^ c))
    have hzero : ∏ i ∈ Finset.range (2 ^ c),
        (1 - ((i : ℝ) + 1) / 2 ^ c) / (1 - (i : ℝ) / (2 ^ r * 2 ^ c)) = 0 := by
      refine le_antisymm (h1.trans ?_) h0
      push_cast
      rw [div_self (by positivity), sub_self]
    rw [← Finset.prod_range_mul_prod_Ico _ hN.le, hzero, zero_mul, sub_zero]
    rw [hzero, sub_zero] at h2
    refine ENNReal.ofReal_le_ofReal (h2.trans ?_)
    have hc : ((2 ^ c : ℕ) : ℝ) ≤ N := by exact_mod_cast hN.le
    have hq1 : (0 : ℝ) ≤ 1 - 2⁻¹ ^ r := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
    gcongr

/-- Indifferentiability with the exact term gives indifferentiability with the closed form. -/
theorem indifferentiable_spongeBound [FinEnum A] [DecidableEq Msg] [SampleableType Dg]
    {H : (A → A) → Msg → Dg} {hashCost : Msg → ℕ} {r c : ℕ}
    (h : Indifferentiable H hashCost (spongeExact r c)) :
    Indifferentiable H hashCost (spongeBound r c) :=
  h.mono (spongeExact_le_spongeBound r c)

/-! ## The calls of the image -/

/-- A lifted call keeps the bound on the random-oracle calls of the computation. -/
private theorem isQueryBoundP_liftM_run {α : Type} (oa : OracleComp (RomSpec Msg Dg) α) (s : σ)
    {n : ℕ} (h : IsQueryBoundP oa (·.isRight = true) n) :
    IsQueryBoundP ((liftM oa : StateT σ (OracleComp (RomSpec Msg Dg)) α).run s)
      (·.isRight = true) n := by
  rw [OracleComp.liftM_run_StateT]
  have := isQueryBoundP_bind (m := 0) (ob := fun a => (pure (a, s) : OracleComp _ _)) h
    fun _ _ => isQueryBoundP_pure _ _ _
  rwa [Nat.add_zero] at this

/-- The image of a game that costs at most `N` asks the random oracle at most `N` times.

Each hash call costs at least 1, and the simulator asks at most once per permutation call. -/
theorem isQueryBoundP_romGame_run {S : QueryImpl (PermSpec A)
    (StateT σ (OracleComp (RomSpec Msg Dg)))} (hS : AsksOnce S) {hashCost : Msg → ℕ}
    (hcost : ∀ m, 1 ≤ hashCost m) {α : Type} {game : OracleComp (GameSpec A Msg Dg) α} {N : ℕ}
    (hN : WithinCost hashCost game N) (s : σ) :
    IsQueryBoundP ((simulateQ (idealImpl S) game).run s) (·.isRight = true) N := by
  refine OracleComp.isQueryBoundP_run_simulateQ_of_cost_step _ (fun t s => ?_) hN s
  -- A coin asks nothing, a permutation call at most once, and a hash once at cost at least 1.
  rcases t with (n | q) | m
  · exact isQueryBoundP_liftM_run _ s ((isQueryBoundP_query_iff _ _ _).2 (by simp))
  · exact hS q s
  · exact isQueryBoundP_liftM_run _ s ((isQueryBoundP_query_iff _ _ _).2 fun _ => hcost m)

/-- The image of a game that costs at most `N` asks the random oracle at most `N` times. -/
theorem isQueryBoundP_romGame {S : QueryImpl (PermSpec A)
    (StateT σ (OracleComp (RomSpec Msg Dg)))} (hS : AsksOnce S) {hashCost : Msg → ℕ}
    (hcost : ∀ m, 1 ≤ hashCost m) (s₀ : σ) {game : OracleComp (GameSpec A Msg Dg) Bool} {N : ℕ}
    (hN : WithinCost hashCost game N) :
    IsQueryBoundP (romGame S s₀ game) (·.isRight = true) N := by
  rw [romGame, StateT.run'_eq, map_eq_bind_pure_comp]
  have := isQueryBoundP_bind (m := 0) (ob := pure ∘ fun x => x.1)
    (isQueryBoundP_romGame_run hS hcost hN s₀) fun _ _ => isQueryBoundP_pure _ _ _
  rwa [Nat.add_zero] at this

/-! ## Composition for single-stage games

A game here is one computation, so all its parts share their state.

Ristenpart et al., §4, show that composition fails for games with stages that share no state.
-/

-- The other part of Theorem 3.1, the bound on the calls of the image, is the theorem above.
/-- **Composition for single-stage games**, the advantage part of Ristenpart et al., Theorem 3.1. -/
theorem realProb_le_romProb_add
    [FinEnum A] [DecidableEq Msg] [SampleableType Dg]
    -- A hash `H` on a permutation, the cost of each message, and a bound `ε`.
    {H : (A → A) → Msg → Dg} {hashCost : Msg → ℕ} {ε : ℕ → ℝ≥0∞}
    -- The hash `H` is indifferentiable from a random oracle with bound `ε`.
    (h : Indifferentiable H hashCost ε) :
    -- One simulator, with one start state, turns every game into one in the random-oracle model.
    ∃ (σ : Type) (s₀ : σ) (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (RomSpec Msg Dg)))),
      -- It asks the random oracle at most once per call.
      AsksOnce S ∧
      -- A game costs at most `N`; its adversary calls the permutation, its procedures the hash.
      ∀ (game : OracleComp (GameSpec A Msg Dg) Bool) (N : ℕ), WithinCost hashCost game N →
        -- It wins at most `ε N` more often than its image, which runs `S` for the permutation.
        realProb H game ≤ romProb (romGame S s₀ game) + ε N := by
  obtain ⟨σ, s₀, S, hS, hgame⟩ := h
  exact ⟨σ, s₀, S, hS, fun game N hN => (hgame game N hN).1⟩

/-- **A random-oracle bound carries over to the real world**, with the bound `ε N` added. -/
theorem realProb_le_of_romProb_le
    [FinEnum A] [DecidableEq Msg] [SampleableType Dg]
    -- A hash `H` on a permutation, the cost of each message, and a bound `ε`.
    {H : (A → A) → Msg → Dg} {hashCost : Msg → ℕ} {ε : ℕ → ℝ≥0∞}
    -- The hash `H` is indifferentiable from a random oracle with bound `ε`.
    (h : Indifferentiable H hashCost ε)
    -- The game `game` may ask the coins, the permutation and the hash, and `N` is a cost.
    {game : OracleComp (GameSpec A Msg Dg) Bool} {N : ℕ}
    -- The game costs at most `N`.
    (hN : WithinCost hashCost game N)
    -- The value `δ` is a bound on a chance.
    {δ : ℝ≥0∞}
    -- Against every simulator that asks the random oracle at most once a call, it wins at most `δ`.
    (hδ : ∀ (σ : Type) (s₀ : σ)
      (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (RomSpec Msg Dg)))),
      AsksOnce S → romProb (romGame S s₀ game) ≤ δ) :
    -- In the real world the game wins at most `δ + ε N`.
    realProb H game ≤ δ + ε N :=
  IndifferentiableOn.le_add_of_romProb_le h hN hδ

/-! ## Computations of the hash alone

Such a computation is a game whose image never asks the simulator.
-/

/-- Computations on the members of a list, each within its own bound, cost the sum of the bounds. -/
theorem isQueryBound_listMapM {hashCost : Msg → ℕ} {α β : Type} (l : List α)
    (f : α → OracleComp (Msg →ₒ Dg) β) (bound : α → ℕ)
    (each : ∀ a ∈ l, IsQueryBound (f a) (bound a) (fun m n => hashCost m ≤ n)
      fun m n => n - hashCost m) :
    IsQueryBound (l.mapM f) (l.map bound).sum (fun m n => hashCost m ≤ n)
      fun m n => n - hashCost m := by
  rw [isQueryBound_iff_isRollBound, ← PFunctor.FreeM.isChargeBound_iff_isRollBound_nat]
  exact PFunctor.FreeM.isChargeBound_mapM fun a ha =>
    (PFunctor.FreeM.isChargeBound_iff_isRollBound_nat _ _ _).2
      ((isQueryBound_iff_isRollBound _ _ _ _).1 (each a ha))

/-- A computation of the hash alone, as a game, costs what the computation costs. -/
private theorem withinCost_liftComp {hashCost : Msg → ℕ} {α : Type}
    {oa : OracleComp (Msg →ₒ Dg) α} {N : ℕ}
    (hN : IsQueryBound oa N (fun m n => hashCost m ≤ n) fun m n => n - hashCost m) :
    WithinCost hashCost (liftComp oa (GameSpec A Msg Dg)) N := by
  rw [WithinCost, liftComp_add_right_eq_mapLens]
  exact IsQueryBound.mapLens _ hN

/-- The image of a computation of the hash alone is that computation, asking the random oracle. -/
private theorem romGame_liftComp
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (RomSpec Msg Dg)))) (s₀ : σ)
    (oa : OracleComp (Msg →ₒ Dg) Bool) :
    romGame S s₀ (liftComp oa (GameSpec A Msg Dg)) = liftComp oa (RomSpec Msg Dg) := by
  rw [romGame, QueryImpl.simulateQ_liftComp_right_eq_of_apply (idealImpl S)
    ((QueryImpl.ofLift (Msg →ₒ Dg) (OracleComp (RomSpec Msg Dg))).liftTarget _) fun _ => rfl,
    simulateQ_liftTarget]
  -- The lifted computation leaves the state of the simulator as it was.
  simp only [StateT.run'_eq, OracleComp.liftM_run_StateT, map_bind, map_pure, bind_pure]
  rfl

/-- **Indifferentiability for a computation of the hash alone.** -/
theorem Indifferentiable.prEvent_le_add
    [FinEnum A] [DecidableEq Msg] [SampleableType Dg]
    -- A hash `H` on a permutation, the cost of each message, and a bound `ε`.
    {H : (A → A) → Msg → Dg} {hashCost : Msg → ℕ} {ε : ℕ → ℝ≥0∞}
    -- The hash `H` is indifferentiable with bound `ε`.
    (h : Indifferentiable H hashCost ε)
    -- The computation `oa` asks the hash alone, and `N` is a cost.
    {α : Type} {oa : OracleComp (Msg →ₒ Dg) α} {N : ℕ}
    -- The computation costs at most `N`.
    (hN : IsQueryBound oa N (fun m n => hashCost m ≤ n) fun m n => n - hashCost m)
    -- An event on its output.
    (p : α → Prop) :
    -- With `H` on a uniform permutation, the event is at most `ε N` above its random-oracle chance.
    Pr{let π ← $ᵗ (Equiv.Perm A)
       let a ← simulateQ (⟨fun m => pure (H π m)⟩ : QueryImpl (Msg →ₒ Dg) ProbComp) oa}[p a] ≤
        Pr{let a ← (simulateQ (Msg →ₒ Dg).randomOracle oa).run' ∅}[p a] + ε N ∧
      -- With a random oracle from an empty cache, it is at most `ε N` above its chance with `H`.
      Pr{let a ← (simulateQ (Msg →ₒ Dg).randomOracle oa).run' ∅}[p a] ≤
        Pr{let π ← $ᵗ (Equiv.Perm A)
           let a ← simulateQ (⟨fun m => pure (H π m)⟩ : QueryImpl (Msg →ₒ Dg) ProbComp) oa}[p a] +
          ε N := by
  classical
  obtain ⟨σ, s₀, S, -, hgame⟩ := h
  -- The game runs the computation, then returns whether the event holds.
  obtain ⟨hle, hge⟩ := hgame (liftComp ((fun a => decide (p a)) <$> oa) (GameSpec A Msg Dg)) N
    (withinCost_liftComp ((isQueryBound_map_iff _ _ _ _ _).2 hN))
  -- Over a fixed permutation, each hash call of the game returns its value under `H`.
  have hrun : ∀ π : Equiv.Perm A,
      simulateQ (realImpl H π) (liftComp ((fun a => decide (p a)) <$> oa) (GameSpec A Msg Dg)) =
        (fun a => decide (p a)) <$>
          simulateQ (⟨fun m => pure (H π m)⟩ : QueryImpl (Msg →ₒ Dg) ProbComp) oa := fun π => by
    rw [QueryImpl.simulateQ_liftComp_right_eq_of_apply (realImpl H π) ⟨fun m => pure (H π m)⟩
      fun _ => rfl, simulateQ_map]
  simp only [realProb, hrun, romGame_liftComp, romProb, OracleSpec.romImpl,
    QueryImpl.simulateQ_add_liftComp_right, simulateQ_map, StateT.run'_eq, StateT.run_map,
    Functor.map_map, decide_eq_true_eq] at hle hge ⊢
  exact ⟨hle, hge⟩

/-! ## Relabelling the states, the digests and the messages

Indifferentiability does not depend on the names of the states, the digests or the messages.

A bijection of states maps a uniform permutation to a uniform permutation.

A bijection of digests maps a random oracle to a random oracle.

A bijection of messages maps a random oracle to a random oracle, and keeps the cost of each call.
-/

section Relabel

variable {A' Msg' Dg' : Type}

/-- A transport of a game that keeps the cost of each call keeps the cost of the game. -/
private theorem withinCost_mapLens {hashCost : Msg → ℕ} {hashCost' : Msg' → ℕ}
    (l : PFunctor.Lens (GameSpec A' Msg' Dg').toPFunctor (GameSpec A Msg Dg).toPFunctor)
    (hl : ∀ t, queryCost hashCost (l.toFunA t) = queryCost hashCost' t)
    {α : Type} {game : OracleComp (GameSpec A' Msg' Dg') α} {N : ℕ}
    (hN : WithinCost hashCost' game N) : WithinCost hashCost (game.mapLens l) N :=
  isQueryBound_mapLens_of_cost l hl hN

/-- The calls of a game over `A'` and `Dg'`, asked over `A` and `Dg` through the bijections. -/
def gameRelabelLens (e : A ≃ A') (g : Dg ≃ Dg') :
    PFunctor.Lens (GameSpec A' Msg Dg').toPFunctor (GameSpec A Msg Dg).toPFunctor where
  toFunA
    | .inl (.inl n) => .inl (.inl n)
    | .inl (.inr (.inl x)) => .inl (.inr (.inl (e.symm x)))
    | .inl (.inr (.inr y)) => .inl (.inr (.inr (e.symm y)))
    | .inr m => .inr m
  toFunB
    | .inl (.inl _) => id
    | .inl (.inr (.inl _)) => e
    | .inl (.inr (.inr _)) => e
    | .inr _ => g

/-- Relabelling the states and digests of a game keeps its bound on hash queries. -/
theorem isQueryBoundP_mapLens_gameRelabelLens_isRight (e : A ≃ A') (g : Dg ≃ Dg') {γ : Type}
    {oa : OracleComp (GameSpec A' Msg Dg') γ} {n : ℕ} (h : IsQueryBoundP oa (·.isRight = true) n) :
    IsQueryBoundP (oa.mapLens (gameRelabelLens e g)) (·.isRight = true) n :=
  IsQueryBoundP.mapLens _ (by
    convert h using 2 with t
    rcases t with (k | x | y) | m <;> rfl)

/-- An adversary of the coins and the permutation, as a game, asks no hash. -/
theorem isQueryBoundP_mapLens_inl_isRight {γ : Type} (oa : OracleComp (unifSpec + PermSpec A) γ) :
    IsQueryBoundP (oa.mapLens (PFunctor.Lens.inl (Q := (Msg →ₒ Dg).toPFunctor)) :
      OracleComp (GameSpec A Msg Dg) γ) (·.isRight = true) 0 :=
  IsQueryBoundP.mapLens _ (by
    convert isQueryBoundP_false oa 0 using 2 with t
    rcases t with n | x <;> simp [PFunctor.Lens.inl])

/-- A simulator over the states `A`, run over the states `A'` through the bijection `e`. -/
private def stateSim {M : Type → Type} [Functor M] (e : A ≃ A') (S : QueryImpl (PermSpec A) M) :
    QueryImpl (PermSpec A') M where
  toFun
    | .inl x => e <$> S (.inl (e.symm x))
    | .inr y => e <$> S (.inr (e.symm y))

/-- The relabelled simulator asks the random oracle at most once per call. -/
private theorem asksOnce_stateSim {σ : Type} (e : A ≃ A')
    {S : QueryImpl (PermSpec A) (StateT σ (OracleComp (RomSpec Msg Dg)))} (hS : AsksOnce S) :
    AsksOnce (stateSim e S) := by
  rintro (x | y) s
  · simpa [stateSim, StateT.run_map] using hS (.inl (e.symm x)) s
  · simpa [stateSim, StateT.run_map] using hS (.inr (e.symm y)) s

/-- The relabelled simulator on the game is the simulator on the relabelled game. -/
private theorem romGame_stateSim {σ : Type} (e : A ≃ A')
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (RomSpec Msg Dg)))) (s₀ : σ)
    (game : OracleComp (GameSpec A' Msg Dg) Bool) :
    romGame (stateSim e S) s₀ game =
      romGame S s₀ (game.mapLens (gameRelabelLens e (Equiv.refl _))) := by
  rw [romGame, romGame, OracleComp.simulateQ_mapLens]
  congr 2
  refine QueryImpl.ext fun t => ?_
  rcases t with ((n | x | y) | m) <;> simp [gameRelabelLens, idealImpl, stateSim]

/-- The real world of the relabelled hash is the real world of the relabelled game. -/
private theorem realProb_gameRelabelLens [FinEnum A] [FinEnum A'] (e : A ≃ A')
    (H : (A → A) → Msg → Dg) (game : OracleComp (GameSpec A' Msg Dg) Bool) :
    realProb (fun π msg => H (fun a => e.symm (π (e a))) msg) game =
      realProb H (game.mapLens (gameRelabelLens e (Equiv.refl _))) := by
  have hrun : ∀ π : Equiv.Perm A,
      simulateQ (realImpl (fun π msg => H (fun a => e.symm (π (e a))) msg) (e.permCongr π)) game =
        simulateQ (realImpl H π) (game.mapLens (gameRelabelLens e (Equiv.refl _))) := by
    intro π
    have hH : (fun a => e.symm (e.permCongr π (e a))) = π := by
      funext a
      simp [Equiv.permCongr_apply]
    rw [OracleComp.simulateQ_mapLens]
    congr 1
    refine QueryImpl.ext fun t => ?_
    rcases t with ((n | x | y) | m)
    · exact (id_map _).symm
    · change (pure _ : ProbComp A') = e <$> (pure _ : ProbComp A)
      rw [map_pure]
      rfl
    · change (pure _ : ProbComp A') = e <$> (pure _ : ProbComp A)
      rw [map_pure]
      rfl
    · change (pure (H (fun a => e.symm (e.permCongr π (e a))) m) : ProbComp Dg) =
        id <$> pure (H π m)
      rw [id_map, hH]
  unfold realProb
  have h := (uniformPerm_permCongr_bind_evalDistEq e fun π => (fun b => b = true) <$>
    simulateQ (realImpl (fun π msg => H (fun a => e.symm (π (e a))) msg) π) game).prEvent_eq id
  simp only [id_map, hrun] at h
  exact h.symm

/-- The calls of a game over `Msg'` and `Dg'`, asked over `Msg` and `Dg` through the bijections. -/
private def oracleLens (e : Msg' ≃ Msg) (g : Dg ≃ Dg') :
    PFunctor.Lens (GameSpec A Msg' Dg').toPFunctor (GameSpec A Msg Dg).toPFunctor where
  toFunA
    | .inl t => .inl t
    | .inr m => .inr (e m)
  toFunB
    | .inl _ => id
    | .inr _ => g

/-- The calls to the random oracle over `Msg` and `Dg`, asked over `Msg'` and `Dg'`. -/
private def romLens (e : Msg' ≃ Msg) (g : Dg ≃ Dg') :
    PFunctor.Lens (RomSpec Msg Dg).toPFunctor (RomSpec Msg' Dg').toPFunctor :=
  relabelLens (hs := Msg →ₒ Dg) (hs' := Msg' →ₒ Dg') e.symm fun _ => g.symm

/-- The relabelled simulator asks the random oracle at most once per call. -/
private theorem asksOnce_romLens {σ : Type} (e : Msg' ≃ Msg) (g : Dg ≃ Dg')
    {S : QueryImpl (PermSpec A) (StateT σ (OracleComp (RomSpec Msg Dg)))} (hS : AsksOnce S) :
    AsksOnce (((QueryImpl.id' _).comapLens (romLens e g)).mapStateTBase S) := by
  intro t s
  change IsQueryBoundP (simulateQ _ ((S t).run s)) _ 1
  rw [← mapLens_eq_simulateQ]
  have hp : (fun u => ((romLens e g).toFunA u).isRight = true) = fun u => u.isRight = true := by
    funext u
    rcases u with n | m <;> rfl
  exact IsQueryBoundP.mapLens _ (by simp only [hp]; exact hS t s)

/-- The relabelled simulator on the game is the transported image of the relabelled game. -/
private theorem romGame_romLens {σ : Type} (e : Msg' ≃ Msg) (g : Dg ≃ Dg')
    (S : QueryImpl (PermSpec A) (StateT σ (OracleComp (RomSpec Msg Dg)))) (s₀ : σ)
    (game : OracleComp (GameSpec A Msg' Dg') Bool) :
    romGame (((QueryImpl.id' _).comapLens (romLens e g)).mapStateTBase S) s₀ game =
      (romGame S s₀ (game.mapLens (oracleLens e g))).mapLens (romLens e g) := by
  rw [romGame, romGame, StateT.run'_eq, StateT.run'_eq, mapLens_map, mapLens_eq_simulateQ,
    QueryImpl.simulateQ_mapStateTBase_run, OracleComp.simulateQ_mapLens]
  congr 3
  refine QueryImpl.ext fun t => ?_
  rcases t with ((n | q) | m) <;> apply StateT.ext <;> intro s
  · simp [oracleLens, idealImpl, romLens, relabelLens, QueryImpl.mapStateTBase]
  · simp [oracleLens, idealImpl, QueryImpl.mapStateTBase]
  · simp [oracleLens, idealImpl, romLens, relabelLens, QueryImpl.mapStateTBase]
    rw [e.symm_apply_apply]

/-- The real world of the relabelled hash is the real world of the relabelled game. -/
private theorem realProb_oracleLens [FinEnum A] (e : Msg' ≃ Msg) (g : Dg ≃ Dg')
    (H : (A → A) → Msg → Dg) (game : OracleComp (GameSpec A Msg' Dg') Bool) :
    realProb (fun π m => g (H π (e m))) game = realProb H (game.mapLens (oracleLens e g)) := by
  have hrun : ∀ π : Equiv.Perm A, simulateQ (realImpl (fun π m => g (H π (e m))) π) game =
      simulateQ (realImpl H π) (game.mapLens (oracleLens e g)) := by
    intro π
    rw [OracleComp.simulateQ_mapLens]
    congr 1
    refine QueryImpl.ext fun t => ?_
    rcases t with t | m
    · exact (id_map _).symm
    · change (pure (g (H π (e m))) : ProbComp Dg') = g <$> pure (H π (e m))
      rw [map_pure]
  unfold realProb
  simp only [hrun]

/-- A random oracle read through bijections of messages and digests is a random oracle. -/
private theorem romProb_mapLens_romLens [DecidableEq Msg] [DecidableEq Msg'] [SampleableType Dg]
    [SampleableType Dg'] (e : Msg' ≃ Msg) (g : Dg ≃ Dg') (oa : OracleComp (RomSpec Msg Dg) Bool) :
    romProb (oa.mapLens (romLens e g)) = romProb oa :=
  (romImpl_mapLens_relabel_evalDistEq e.symm e.symm.injective _ oa).prEvent_eq _

/-- **Relabelling the messages and the digests keeps indifferentiability**, with the same bound.

The relabelled hash reads each message through `e`, and costs what its image costs.

It applies `g` to every output. -/
theorem Indifferentiable.relabel [FinEnum A] [DecidableEq Msg] [DecidableEq Msg']
    [SampleableType Dg] [SampleableType Dg'] {H : (A → A) → Msg → Dg} {hashCost : Msg → ℕ}
    {ε : ℕ → ℝ≥0∞} (h : Indifferentiable H hashCost ε) (e : Msg' ≃ Msg) (g : Dg ≃ Dg') :
    Indifferentiable (fun π m => g (H π (e m))) (fun m => hashCost (e m)) ε := by
  obtain ⟨σ, s₀, S, hS, hgame⟩ := h
  refine ⟨σ, s₀, ((QueryImpl.id' _).comapLens (romLens e g)).mapStateTBase S,
    asksOnce_romLens e g hS, fun game N hN => ?_⟩
  rw [realProb_oracleLens, romGame_romLens, romProb_mapLens_romLens]
  exact hgame _ N (withinCost_mapLens _ (fun t => by rcases t with ((n | x) | m) <;> rfl) hN)

/-- **Relabelling the states keeps indifferentiability**, with the same bound and costs.

The relabelled hash reads `π` through the bijection `e` of states. -/
theorem Indifferentiable.relabel_state [FinEnum A] [FinEnum A'] [DecidableEq Msg]
    [SampleableType Dg] {H : (A → A) → Msg → Dg} {hashCost : Msg → ℕ} {ε : ℕ → ℝ≥0∞}
    (h : Indifferentiable H hashCost ε) (e : A ≃ A') :
    Indifferentiable (fun π msg => H (fun a => e.symm (π (e a))) msg) hashCost ε := by
  obtain ⟨σ, s₀, S, hS, hgame⟩ := h
  refine ⟨σ, s₀, stateSim e S, asksOnce_stateSim e hS, fun game N hN => ?_⟩
  rw [realProb_gameRelabelLens, romGame_stateSim]
  refine hgame _ N (withinCost_mapLens _ (fun t => ?_) hN)
  rcases t with ((n | x | y) | m) <;> rfl

/-- **Relabelling the digests keeps indifferentiability**, with the same bound and costs.

The relabelled hash applies the bijection `g` of digests to every output. -/
theorem Indifferentiable.relabel_digest [FinEnum A] [DecidableEq Msg] [SampleableType Dg]
    [SampleableType Dg'] {H : (A → A) → Msg → Dg} {hashCost : Msg → ℕ} {ε : ℕ → ℝ≥0∞}
    (h : Indifferentiable H hashCost ε) (g : Dg ≃ Dg') :
    Indifferentiable (fun π msg => g (H π msg)) hashCost ε :=
  h.relabel (Equiv.refl Msg) g

/-- **Relabelling the messages keeps indifferentiability**, with the same bound.

The relabelled hash reads each message through the bijection `e`, and costs what its image costs. -/
theorem Indifferentiable.relabel_message [FinEnum A] [DecidableEq Msg] [DecidableEq Msg']
    [SampleableType Dg] {H : (A → A) → Msg → Dg} {hashCost : Msg → ℕ} {ε : ℕ → ℝ≥0∞}
    (h : Indifferentiable H hashCost ε) (e : Msg' ≃ Msg) :
    Indifferentiable (fun π m => H π (e m)) (fun m => hashCost (e m)) ε :=
  h.relabel e (Equiv.refl Dg)

end Relabel

/-! ## A random oracle as the primitive

A hash onto `R` can be built as `F (h m)`, from a random oracle `h` onto `S`.

The game then asks `h` as its primitive.

This is the setting of [Brier et al., CRYPTO 2010][bcimrt], §2.2, Definition 2.

[bcimrt]: https://eprint.iacr.org/2009/340
-/

section RandomOracle

variable {S R : Type}

/-- The oracles of a game: coins, a random oracle onto `S`, and the hash onto `R`. -/
abbrev RoGameSpec (Msg S R : Type) := PrimGameSpec (Msg →ₒ S) Msg R

/-- A call to the primitive or to the hash: every call but a coin. -/
def isOracleCall {κ : Type} : (ℕ ⊕ κ) ⊕ Msg → Bool
  | .inl (.inl _) => false
  | _ => true

/-- The real world: the random oracle `h` onto `S`, and the hash `F (h m)`. -/
def realImplRo (F : S → R) : QueryImpl (RoGameSpec Msg S R) (OracleComp (RomSpec Msg S)) where
  toFun
    | .inl (.inl n) =>
      (liftM ((RomSpec Msg S).query (.inl n)) : OracleComp (RomSpec Msg S) (Fin (n + 1)))
    | .inl (.inr m) => (liftM ((RomSpec Msg S).query (.inr m)) : OracleComp (RomSpec Msg S) S)
    -- The hash asks the same random oracle, so it agrees with the primitive on every message.
    | .inr m => F <$> (liftM ((RomSpec Msg S).query (.inr m)) : OracleComp (RomSpec Msg S) S)

/-- The chance that a game returns `true` in the real world.

The random oracle onto `S` starts with no answer. -/
noncomputable def realProbRo [DecidableEq Msg] [SampleableType S] (F : S → R)
    (game : OracleComp (RoGameSpec Msg S R) Bool) : ℝ≥0∞ :=
  romProb (simulateQ (realImplRo F) game)

/-- **Indifferentiability of `F (h m)` from a random oracle onto `R`, with bound `ε q`.**

A game with at most `q` calls to the random oracle and the hash is within `q`.

Running times are not modelled: the simulator is bounded only in its calls to the random oracle. -/
def IndifferentiableRo (Msg : Type) [DecidableEq Msg] [SampleableType S] [SampleableType R]
    (F : S → R) (ε : ℕ → ℝ≥0∞) : Prop :=
  IndifferentiableOn (Msg →ₒ S) (realProbRo F)
    (fun game q => IsQueryBoundP game (isOracleCall · = true) q) ε

end RandomOracle

end EthLib.Cryptography.Indifferentiability
