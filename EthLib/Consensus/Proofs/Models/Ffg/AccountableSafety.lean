module

public import EthLib.Consensus.Proofs.Models.Ffg.Model

/-!
# Casper FFG: accountable safety

Two conflicting finalized checkpoints make validators slashable.

When each checkpoint has its own validator set, the slashable stake is bounded below.

Accountable safety holds for `k`-finalization with every `k ≥ 1`.

It holds for supermajority links and for slack links.

With slack links, each stake bound also loses twice the slack of two links.

The main result is Theorem 8.3 of Gasper §8.6, [arXiv 2003.03052v3][gasper].

[gasper]: https://arxiv.org/abs/2003.03052v3
-/

@[expose] public section

namespace EthLib.Consensus.Models.Ffg

variable {ν β : Type*} [Preorder β] {V U : Checkpoint β → Finset ν} {w : ν → ℕ} {genesis : β}
  {votes : Set (Vote ν β)} {link : Checkpoint β → Checkpoint β → Prop}

/-- Two links that break a slashing condition.

Gasper Lemma 8.2 finds such links when two finalized checkpoints conflict. -/
def SlashableLinksBy (link : Checkpoint β → Checkpoint β → Prop) (genesis : β) (lo hi : ℕ) :
    Prop :=
  -- Their target epochs lie from `lo` to `hi`.
  ∃ s₁ t₁ s₂ t₂ : Checkpoint β, lo ≤ t₁.epoch ∧ t₁.epoch ≤ hi ∧ lo ≤ t₂.epoch ∧ t₂.epoch ≤ hi ∧
    -- Each link starts from a justified checkpoint, so its target is justified too.
    JustifiedBy link genesis s₁ ∧ JustifiedBy link genesis s₂ ∧ link s₁ t₁ ∧ link s₂ t₂ ∧
    -- For each validator, its votes for the two links make a double vote or a surround vote.
    --
    -- So each validator that votes for both links is slashable.
    ∀ v : ν, DoubleVote { validator := v, source := s₁, target := t₁ }
        { validator := v, source := s₂, target := t₂ } ∨ SurroundVote
        { validator := v
          source := s₁
          target := t₁ } { validator := v, source := s₂, target := t₂ }

omit [Preorder β] in
theorem SlashableLinksBy.mono {lo hi lo' hi' : ℕ}
    (h : SlashableLinksBy (ν := ν) link genesis lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    SlashableLinksBy (ν := ν) link genesis lo' hi' := by
  obtain ⟨s₁, t₁, s₂, t₂, h₁, h₁', h₂, h₂', h⟩ := h
  exact ⟨s₁, t₁, s₂, t₂, hlo.trans h₁, h₁'.trans hhi, hlo.trans h₂, h₂'.trans hhi, h⟩

omit [Preorder β] in
/-- Double votes: two different links have one target epoch.

Both start from justified checkpoints. -/
theorem slashableLinksBy_of_double {s₁ t₁ s₂ t₂ : Checkpoint β}
    (hs₁ : JustifiedBy link genesis s₁) (hs₂ : JustifiedBy link genesis s₂)
    (h₁ : link s₁ t₁) (h₂ : link s₂ t₂) (hne : s₁ ≠ s₂ ∨ t₁ ≠ t₂) (he : t₁.epoch = t₂.epoch) :
    SlashableLinksBy (ν := ν) link genesis t₁.epoch t₁.epoch :=
  ⟨s₁, t₁, s₂, t₂, le_rfl, le_rfl, he.le, he.ge, hs₁, hs₂, h₁, h₂, fun _ =>
    .inl ⟨fun h => by cases h; simp at hne, he⟩⟩

omit [Preorder β] in
/-- Surround votes: one link surrounds another in epochs.

Both start from justified checkpoints, and the second source comes before its target. -/
theorem slashableLinksBy_of_surround {s₁ t₁ s₂ t₂ : Checkpoint β}
    (hs₁ : JustifiedBy link genesis s₁) (hs₂ : JustifiedBy link genesis s₂)
    (h₁ : link s₁ t₁) (h₂ : link s₂ t₂) (hs : s₁.epoch < s₂.epoch)
    (hst : s₂.epoch < t₂.epoch) (ht : t₂.epoch < t₁.epoch) :
    SlashableLinksBy (ν := ν) link genesis t₂.epoch t₁.epoch :=
  ⟨s₁, t₁, s₂, t₂, ht.le, le_rfl, le_rfl, ht.le, hs₁, hs₂, h₁, h₂, fun _ => .inr ⟨hs, hst, ht⟩⟩

omit [Preorder β] in
/-- Gasper Lemma 4.11: two justified checkpoints of one epoch are equal.

Otherwise two links with that target epoch break a slashing condition.

Each link must raise the epoch. -/
theorem JustifiedBy.eq_or_slashableLinksBy
    (raises : ∀ {s t}, link s t → s.epoch < t.epoch) {c₁ c₂ : Checkpoint β}
    (h₁ : JustifiedBy link genesis c₁) (h₂ : JustifiedBy link genesis c₂)
    (he : c₁.epoch = c₂.epoch) :
    c₁ = c₂ ∨ SlashableLinksBy (ν := ν) link genesis c₁.epoch c₁.epoch := by
  cases h₁ with
  | root =>
    cases h₂ with
    | root => exact .inl rfl
    | link _ hl => exact absurd he (by have := raises hl; dsimp at this ⊢; omega)
  | link hs₁ hl₁ =>
    cases h₂ with
    | root => exact absurd he (by have := raises hl₁; dsimp at this ⊢; omega)
    | link hs₂ hl₂ =>
      by_cases hc : c₁ = c₂
      · exact .inl hc
      · exact .inr (slashableLinksBy_of_double hs₁ hs₂ hl₁ hl₂ (.inr hc) he)

/-- A finalized checkpoint is justified. -/
theorem FinalizedBy.justifiedBy {c : Checkpoint β} (h : FinalizedBy link genesis c) :
    JustifiedBy link genesis c := by
  rcases h with rfl | ⟨k, hk, b, hb, -, hj, -⟩
  · exact .root
  · simpa [hb] using hj 0 hk

/-- If each block is in the chain of the next one, the first block is in the chain of each. -/
theorem le_of_chain {b : ℕ → β} {k : ℕ} (h : ∀ i < k, b i ≤ b (i + 1)) :
    ∀ i ≤ k, b 0 ≤ b i
  | 0, _ => le_rfl
  | i + 1, hi => (le_of_chain h i (by omega)).trans (h i (by omega))

/-- Gasper Lemma 5.1.

Take a finalized checkpoint, and a justified checkpoint with a later epoch.

Then the finalized block is in the chain of the justified block.

Otherwise two links break a slashing condition.

Their target epochs lie from the finalized epoch to the justified epoch.

Each link must raise the epoch, and its source block must be in the chain of its target block. -/
theorem FinalizedBy.le_or_slashableLinksBy
    (ordered : ∀ {s t}, link s t → s.epoch < t.epoch ∧ s.block ≤ t.block) {f j : Checkpoint β}
    (hf : FinalizedBy link genesis f) (hj : JustifiedBy link genesis j)
    (hlt : f.epoch < j.epoch) :
    f.block ≤ j.block ∨ SlashableLinksBy (ν := ν) link genesis f.epoch j.epoch := by
  induction hj with
  | root => exact absurd hlt (Nat.not_lt_zero _)
  | @link s t hs hl ih =>
    rcases lt_trichotomy s.epoch f.epoch with hsf | hsf | hsf
    · -- The link starts before `f`, so `f` is `k`-finalized with `k ≥ 1`.
      have hfj := hf.justifiedBy
      rcases hf with rfl | ⟨k, hk, b, hb, hchain, hjust, hlink⟩
      · exact absurd hsf (Nat.not_lt_zero _)
      rcases lt_trichotomy t.epoch (f.epoch + k) with htk | htk | htk
      · -- The target shares its epoch with a justified checkpoint of the finalization.
        have hi : t.epoch - f.epoch < k := by omega
        rcases (JustifiedBy.link hs hl).eq_or_slashableLinksBy (fun h => (ordered h).1) (hjust _ hi)
          (by dsimp; omega) with heq | h
        · rw [heq, ← hb]
          exact .inl (le_of_chain hchain _ hi.le)
        · exact .inr (h.mono hlt.le le_rfl)
      · -- The two links share a target epoch, and their sources differ in epoch.
        exact .inr ((slashableLinksBy_of_double hs hfj hl hlink
          (.inl fun h => by rw [h] at hsf; exact lt_irrefl _ hsf) htk).mono hlt.le le_rfl)
      · -- The link surrounds the link that finalizes `f`.
        exact .inr ((slashableLinksBy_of_surround hs hfj hl hlink hsf (ordered hlink).1
          htk).mono (by dsimp; omega) le_rfl)
    · -- The source shares its epoch with `f`, so it is `f` itself.
      rcases hs.eq_or_slashableLinksBy (fun h => (ordered h).1) hf.justifiedBy hsf with rfl | h
      · exact .inl (ordered hl).2
      · exact .inr (h.mono hsf.ge (ordered hl).1.le)
    · exact (ih hsf).imp (fun h => h.trans (ordered hl).2) fun h => h.mono le_rfl (ordered hl).1.le

/-- Gasper Lemma 8.2: two conflicting finalized checkpoints give two links.

For each validator, a vote for one link and a vote for the other break a slashing condition.

Their target epochs lie between the epochs of the two checkpoints.

Each link must raise the epoch, and its source block must be in the chain of its target block. -/
theorem FinalizedBy.slashableLinksBy
    (ordered : ∀ {s t}, link s t → s.epoch < t.epoch ∧ s.block ≤ t.block) {c₁ c₂ : Checkpoint β}
    (h₁ : FinalizedBy link genesis c₁) (h₂ : FinalizedBy link genesis c₂)
    (hc : Conflicting c₁.block c₂.block) :
    SlashableLinksBy (ν := ν) link genesis (min c₁.epoch c₂.epoch) (max c₁.epoch c₂.epoch) := by
  rcases lt_trichotomy c₁.epoch c₂.epoch with h | h | h
  · exact ((h₁.le_or_slashableLinksBy ordered h₂.justifiedBy h).resolve_left hc.1).mono
      (min_le_left _ _) (le_max_right _ _)
  · rcases h₁.justifiedBy.eq_or_slashableLinksBy (fun h => (ordered h).1) h₂.justifiedBy h with
        rfl | h
    · exact absurd le_rfl hc.1
    · exact h.mono (min_le_left _ _) (le_max_left _ _)
  · exact ((h₂.le_or_slashableLinksBy ordered h₁.justifiedBy h).resolve_left hc.2).mono
      (min_le_right _ _) (le_max_left _ _)

open scoped Classical in
omit [Preorder β] in
/-- The slashable stake of two links up to slack, as in the proof of Gasper Theorem 8.3. -/
theorem two_mul_stake_le_of_slashable {s₁ t₁ s₂ t₂ : Checkpoint β} {w₁ w₂ : ν → ℕ}
    -- Under `w₁`, twice the stake of the set `L` of `t₁` is at most the sum on the next line.
    (h₁ : 2 * stake w₁ (V t₁) ≤
      -- The sum is three times the stake of its voters plus twice its stake outside `U t₁`.
      3 * stake w₁ (signers (V t₁) votes s₁ t₁) + 2 * stake w₁ (V t₁ \ U t₁))
    -- The same holds for the set `R` of `t₂` under weights `w₂`.
    (h₂ : 2 * stake w₂ (V t₂) ≤
      3 * stake w₂ (signers (V t₂) votes s₂ t₂) + 2 * stake w₂ (V t₂ \ U t₂))
    -- Each validator that votes for both links is slashable.
    (h : ∀ v : ν, { validator := v, source := s₁, target := t₁ } ∈ votes →
        { validator := v, source := s₂, target := t₂ } ∈ votes → Slashable votes v)
    -- `V₀` is any reference set, and the stake of `L \ V₀` and `V₀ \ R` counts the change since it.
    (V₀ : Finset ν)
    -- Any reference weights `w₀` measure every stake of the bound but the change and slack terms.
    (w₀ : ν → ℕ) :
    -- Under `w₀`, twice the stake of `L` is at most the sum below.
    2 * stake w₀ (V t₁) ≤
      -- The sum has three times the stake of the slashable validators of both sets.
      3 * stake w₀ {v ∈ V t₁ ∩ V t₂ | Slashable votes v} +
      -- It adds the stake of `R`, and three times the stake of `L \ V₀` and of `V₀ \ R`.
      stake w₀ (V t₂) + 3 * (stake w₀ (V t₁ \ V₀) + stake w₀ (V₀ \ V t₂)) +
      -- It adds the change from `w₀` to `w₁` on `L`, plus twice the slack of `L` under `w₁`.
      ((weightChange w₀ w₁ (V t₁) + 2 * stake w₁ (V t₁ \ U t₁)) +
        -- It adds the same for `R` and `w₂`.
        (weightChange w₀ w₂ (V t₂) + 2 * stake w₂ (V t₂ \ U t₂))) := by
  classical
  refine (two_mul_stake_le_stake_inter_add_slack V₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
    ((two_mul_stake_le_add_weightChange (Finset.filter_subset _ _) h₁).trans_eq
      (Nat.add_assoc _ _ _))
    ((two_mul_stake_le_add_weightChange (Finset.filter_subset _ _) h₂).trans_eq
      (Nat.add_assoc _ _ _))).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left 3 (stake_mono ?_)) _) _) _)
  intro v hv
  simp only [Finset.mem_inter, Finset.mem_filter] at hv
  simp only [Finset.mem_filter, Finset.mem_inter]
  exact ⟨⟨hv.1.1, hv.2.1⟩, h v hv.1.2 hv.2.2⟩

open scoped Classical in
/-- Accountable safety with slack links, and a validator set and a set of weights per checkpoint. -/
theorem accountable_safety_dynamic_slack {W : Checkpoint β → Set (ν → ℕ)} {c₁ c₂ : Checkpoint β}
    -- The checkpoint `c₁` is slack-finalized.
    (h₁ : SlackFinalized V U W genesis votes c₁)
    -- The checkpoint `c₂` is slack-finalized.
    (h₂ : SlackFinalized V U W genesis votes c₂)
    -- The blocks of the two checkpoints conflict.
    (hc : Conflicting c₁.block c₂.block) :
    -- Checkpoints `l` and `r` exist, and the epoch of `l` lies between those of `c₁` and `c₂`.
    ∃ l r : Checkpoint β, min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The epoch of `r` lies between those of `c₁` and `c₂` too.
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- Both `l` and `r` are slack-justified, with validator sets `L` and `R`.
      SlackJustified V U W genesis votes l ∧ SlackJustified V U W genesis votes r ∧
      -- Weights `wl` lie in the set of weights of `l`.
      ∃ wl ∈ W l,
      -- Weights `wr` lie in the set of weights of `r`.
      ∃ wr ∈ W r,
      -- The checkpoints and their weights serve every reference set `V₀` and weights `w₀`.
      ∀ (V₀ : Finset ν) (w₀ : ν → ℕ),
        -- The first bound extends Gasper Theorem 8.3: twice `w₀(L)` is at most the sum below.
        2 * stake w₀ (V l) ≤
          -- The sum has three times the stake of the slashable validators of both sets.
          3 * stake w₀ {v ∈ V l ∩ V r | Slashable votes v} +
          -- It adds the stake of `R`.
          stake w₀ (V r) +
          -- It adds three times the stakes of `L \ V₀`, which joined, and of `V₀ \ R`, which left.
          3 * (stake w₀ (V l \ V₀) + stake w₀ (V₀ \ V r)) +
          -- The bound loses the change from `w₀` to `wl` on `L`; Gasper has one stake function.
          ((weightChange w₀ wl (V l) +
            -- It loses twice the slack of `l` under `wl`, the stake of `L` outside the second set.
            2 * stake wl (V l \ U l)) +
            -- It loses the change from `w₀` to `wr` on `R`, which is small only for `w₀` near `wr`.
            (weightChange w₀ wr (V r) +
              -- It loses twice the slack of `r` under `wr`; Gasper Theorem 8.3 has no slack.
              2 * stake wr (V r \ U r))) ∧
        -- The second bound is the first with the two sides swapped.
        2 * stake w₀ (V r) ≤ 3 * stake w₀ {v ∈ V l ∩ V r | Slashable votes v} +
          stake w₀ (V l) + 3 * (stake w₀ (V r \ V₀) + stake w₀ (V₀ \ V l)) +
          ((weightChange w₀ wr (V r) + 2 * stake wr (V r \ U r)) +
            (weightChange w₀ wl (V l) + 2 * stake wl (V l \ U l))) := by
  -- The proof follows Gasper Lemma 4.11, Lemma 5.1 and Lemma 8.2.
  --
  -- Those lemmas use only the order of each link.
  --
  -- So they hold for every kind of link that raises the epoch and follows the chain.
  obtain ⟨s₁, t₁, s₂, t₂, lo₁, hi₁, lo₂, hi₂, hs₁, hs₂, hl₁, hl₂, h⟩ :=
    h₁.slashableLinksBy (ν := ν) SlackLink.ordered h₂ hc
  -- A validator that votes for both links signs the two votes that break a condition.
  have hboth : ∀ v : ν, ⟨v, s₁, t₁⟩ ∈ votes → ⟨v, s₂, t₂⟩ ∈ votes → Slashable votes v :=
    fun v hv₁ hv₂ => ⟨_, hv₁, _, hv₂, rfl, rfl, h v⟩
  obtain ⟨-, -, w₁, hw₁, b₁⟩ := id hl₁
  obtain ⟨-, -, w₂, hw₂, b₂⟩ := id hl₂
  refine ⟨t₁, t₂, lo₁, hi₁, lo₂, hi₂, .link hs₁ hl₁, .link hs₂ hl₂, w₁, hw₁, w₂, hw₂,
    fun V₀ w₀ => ⟨two_mul_stake_le_of_slashable b₁ b₂ hboth V₀ w₀, ?_⟩⟩
  rw [Finset.inter_comm]
  exact two_mul_stake_le_of_slashable b₂ b₁ (fun v hv₂ hv₁ => hboth v hv₁ hv₂) V₀ w₀

open scoped Classical in
/-- Accountable safety with a validator set for each checkpoint: Gasper Theorem 8.3. -/
theorem accountable_safety_dynamic {c₁ c₂ : Checkpoint β}
    -- The checkpoint `c₁` is finalized.
    (h₁ : Finalized V w genesis votes c₁)
    -- The checkpoint `c₂` is finalized.
    (h₂ : Finalized V w genesis votes c₂)
    -- The blocks of the two checkpoints conflict.
    (hc : Conflicting c₁.block c₂.block) :
    -- Checkpoints `l` and `r` exist, and the epoch of `l` lies between those of `c₁` and `c₂`.
    ∃ l r : Checkpoint β, min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The epoch of `r` lies between those of `c₁` and `c₂` too.
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- Both `l` and `r` are justified, with validator sets `L` and `R`.
      Justified V w genesis votes l ∧ Justified V w genesis votes r ∧
      -- Every `V₀` works; if `L` or `R` has no stake, the bounds hold with no slashable validator.
      ∀ V₀ : Finset ν,
        -- In the first bound, twice the stake `w(L)` of `L` is at most the sum below.
        2 * stake w (V l) ≤
          -- The sum has three times the stake `x` of the slashable validators of both sets.
          3 * stake w {v ∈ V l ∩ V r | Slashable votes v} +
          -- It adds the stake `w(R)` of `R`.
          stake w (V r) +
          -- It adds three times the stake `aL` that joined, `L \ V₀`, and `eR` that left, `V₀ \ R`.
          3 * (stake w (V l \ V₀) + stake w (V₀ \ V r)) ∧
        -- The second bound swaps the sides, with the stakes `aR` of `R \ V₀` and `eL` of `V₀ \ L`.
        2 * stake w (V r) ≤
          -- It has `3 * x`; Gasper has `x ≥ max(w(L) - aL - eR, w(R) - aR - eL) - w(L)/3 - w(R)/3`.
          3 * stake w {v ∈ V l ∩ V r | Slashable votes v} +
          -- It adds `w(L)` and three times `aR + eL`, so it needs neither division nor subtraction.
          stake w (V l) + 3 * (stake w (V r \ V₀) + stake w (V₀ \ V l)) := by
  -- With no slack, a slack link is a supermajority link, which gives the bounds without slack.
  obtain ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, wl, hwl, wr, hwr, h⟩ :=
    accountable_safety_dynamic_slack (U := V) (h₁.slackFinalized V) (h₂.slackFinalized V) hc
  rw [Set.mem_singleton_iff] at hwl hwr
  subst wl wr
  rw [slackJustified_self] at hl hr
  -- With one stake function in each set and as reference weights, the weight change is zero.
  exact ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, fun V₀ => by simpa using h V₀ w⟩

open scoped Classical in
/-- Accountable safety with slack links against a reference set `V₀` and reference weights `w₀`. -/
theorem accountable_safety_reference_slack [DecidableEq ν] {W : Checkpoint β → Set (ν → ℕ)}
    {c₁ c₂ : Checkpoint β}
    -- The checkpoint `c₁` is slack-finalized.
    (h₁ : SlackFinalized V U W genesis votes c₁)
    -- The checkpoint `c₂` is slack-finalized.
    (h₂ : SlackFinalized V U W genesis votes c₂)
    -- The blocks of the two checkpoints conflict.
    (hc : Conflicting c₁.block c₂.block) :
    -- Checkpoints `l` and `r` exist, and the epoch of `l` lies between those of `c₁` and `c₂`.
    ∃ l r : Checkpoint β, min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The epoch of `r` lies between those of `c₁` and `c₂` too.
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- Both `l` and `r` are slack-justified, with validator sets `L` and `R`.
      SlackJustified V U W genesis votes l ∧ SlackJustified V U W genesis votes r ∧
      -- Weights `wl` lie in the set of `l`, and measure the change and slack terms of `L` below.
      ∃ wl ∈ W l,
      -- Weights `wr` lie in the set of `r`, and measure the change and slack terms of `R` below.
      ∃ wr ∈ W r,
      -- The checkpoints and their weights serve every reference set `V₀` and weights `w₀`.
      ∀ (V₀ : Finset ν) (w₀ : ν → ℕ),
      -- Under `w₀`, `V₀` weighs at most the sum below, useful only when `w₀` is near `wl` and `wr`.
      stake w₀ V₀ ≤
        -- The sum has three times the stake of the slashable validators of `L` and `R`.
        3 * stake w₀ {v ∈ V l ∩ V r | Slashable votes v} +
        -- It adds the change of `L` since `V₀` under `w₀`: what joined plus twice what left.
        (stake w₀ (V l \ V₀) + 2 * stake w₀ (V₀ \ V l) +
          -- It adds the change from `w₀` to `wl` on `L`, a gain once like a join, a loss twice.
          weightChange w₀ wl (V l) +
          -- It adds twice the slack of `l` under `wl`, weighed like what left, yet still slashable.
          2 * stake wl (V l \ U l)) +
        -- It adds the same terms for `R` and `wr`.
        (stake w₀ (V r \ V₀) + 2 * stake w₀ (V₀ \ V r) + weightChange w₀ wr (V r) +
          2 * stake wr (V r \ U r)) := by
  obtain ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, wl, hwl, wr, hwr, h⟩ :=
    accountable_safety_dynamic_slack h₁ h₂ hc
  refine ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, wl, hwl, wr, hwr, fun V₀ w₀ => ?_⟩
  -- The theorem above decides equality classically; this statement uses the given test.
  have hbound : 2 * stake w₀ (V l) ≤ 3 * stake w₀ {v ∈ V l ∩ V r | Slashable votes v} +
      stake w₀ (V r) + 3 * (stake w₀ (V l \ V₀) + stake w₀ (V₀ \ V r)) +
      ((weightChange w₀ wl (V l) + 2 * stake wl (V l \ U l)) +
        (weightChange w₀ wr (V r) + 2 * stake wr (V r \ U r))) := by
    convert (h V₀ w₀).1
  -- Each set and what left `V₀` weigh as much as `V₀` and what joined.
  have hL := stake_add_stake_sdiff (w := w₀) (V l) V₀
  have hR := stake_add_stake_sdiff (w := w₀) (V r) V₀
  omega

open scoped Classical in
/-- Accountable safety against a fixed reference set `V₀`, such as that of a trusted checkpoint. -/
theorem accountable_safety_reference [DecidableEq ν] {c₁ c₂ : Checkpoint β}
    -- The checkpoint `c₁` is finalized.
    (h₁ : Finalized V w genesis votes c₁)
    -- The checkpoint `c₂` is finalized.
    (h₂ : Finalized V w genesis votes c₂)
    -- The blocks of the two checkpoints conflict.
    (hc : Conflicting c₁.block c₂.block) :
    -- Checkpoints `l` and `r` exist, and the epoch of `l` lies between those of `c₁` and `c₂`.
    ∃ l r : Checkpoint β, min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The epoch of `r` lies between those of `c₁` and `c₂` too.
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- Both `l` and `r` are justified, with validator sets `L` and `R`.
      Justified V w genesis votes l ∧ Justified V w genesis votes r ∧
      -- The checkpoints serve every reference set `V₀`.
      ∀ V₀ : Finset ν,
      -- The stake of `V₀` is at most the sum below, from the first bound of Gasper Theorem 8.3.
      stake w V₀ ≤
        -- The sum has three times the stake of the slashable validators of `L` and `R`.
        3 * stake w {v ∈ V l ∩ V r | Slashable votes v} +
        -- It adds the change of `L` since `V₀`: the stake that joined plus twice what left.
        (stake w (V l \ V₀) + 2 * stake w (V₀ \ V l)) +
        -- It adds the same change of `R`: an exit lowers its set, which the bound counts twice.
        (stake w (V r \ V₀) + 2 * stake w (V₀ \ V r)) := by
  obtain ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, wl, hwl, wr, hwr, h⟩ :=
    accountable_safety_reference_slack (U := V) (h₁.slackFinalized V) (h₂.slackFinalized V) hc
  rw [Set.mem_singleton_iff] at hwl hwr
  subst wl wr
  rw [slackJustified_self] at hl hr
  exact ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, fun V₀ => by simpa using h V₀ w⟩

open scoped Classical in
/-- Accountable safety with slack links when sets and weights change little since a reference. -/
theorem accountable_safety_of_change_slack [DecidableEq ν] {W : Checkpoint β → Set (ν → ℕ)}
    {c₁ c₂ : Checkpoint β}
    -- The checkpoint `c₁` is slack-finalized.
    (h₁ : SlackFinalized V U W genesis votes c₁)
    -- The checkpoint `c₂` is slack-finalized.
    (h₂ : SlackFinalized V U W genesis votes c₂)
    -- The blocks of the two checkpoints conflict.
    (hc : Conflicting c₁.block c₂.block)
    -- The reference is a set `V₀`.
    (V₀ : Finset ν)
    -- Its weights are `w₀`; the bound has content only when they stay near the checkpoint weights.
    (w₀ : ν → ℕ)
    -- The bound `b` limits the change of each checkpoint below.
    (b : ℕ)
    -- Each checkpoint `c` with its epoch between those of `c₁` and `c₂` meets the condition below.
    (change : ∀ c : Checkpoint β, min c₁.epoch c₂.epoch ≤ c.epoch →
      c.epoch ≤ max c₁.epoch c₂.epoch →
      -- The checkpoint `c` is slack-justified.
      SlackJustified V U W genesis votes c →
      -- The condition holds for all weights `w` in the set of `c`.
      ∀ w ∈ W c,
      -- Under `w₀`, the sum counts what joined the set of `c` since `V₀`, plus twice what left.
      stake w₀ (V c \ V₀) + 2 * stake w₀ (V₀ \ V c) +
        -- It adds the change from `w₀` to `w` on that set, a gain counted once and a loss twice.
        weightChange w₀ w (V c) +
        -- It adds twice the slack of `c` under `w`, and the whole sum is assumed at most `b`.
        2 * stake w (V c \ U c) ≤ b) :
    -- Checkpoints `l` and `r` exist, and the epoch of `l` lies between those of `c₁` and `c₂`.
    ∃ l r : Checkpoint β, min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The epoch of `r` lies between those of `c₁` and `c₂` too.
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- Both `l` and `r` are slack-justified, with validator sets `L` and `R`.
      SlackJustified V U W genesis votes l ∧ SlackJustified V U W genesis votes r ∧
      -- Under `w₀`, the slashable validators of `L` and `R` hold `x` with `w₀(V₀) ≤ 3 * x + 2 * b`.
      stake w₀ V₀ ≤ 3 * stake w₀ {v ∈ V l ∩ V r | Slashable votes v} + 2 * b := by
  obtain ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, wl, hwl, wr, hwr, h⟩ :=
    accountable_safety_reference_slack h₁ h₂ hc
  have h := h V₀ w₀
  refine ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, ?_⟩
  have := change l lo₁ hi₁ hl wl hwl
  have := change r lo₂ hi₂ hr wr hwr
  omega

open scoped Classical in
/-- Accountable safety when the validator sets change little since a reference set `V₀`. -/
theorem accountable_safety_of_change [DecidableEq ν] {c₁ c₂ : Checkpoint β}
    -- The checkpoint `c₁` is finalized.
    (h₁ : Finalized V w genesis votes c₁)
    -- The checkpoint `c₂` is finalized.
    (h₂ : Finalized V w genesis votes c₂)
    -- The blocks of the two checkpoints conflict.
    (hc : Conflicting c₁.block c₂.block)
    -- The reference is a set `V₀`.
    (V₀ : Finset ν)
    -- The bound `b` limits the change of each checkpoint below.
    (b : ℕ)
    -- Each checkpoint `c` with its epoch between those of `c₁` and `c₂` meets the condition below.
    (change : ∀ c : Checkpoint β, min c₁.epoch c₂.epoch ≤ c.epoch →
      c.epoch ≤ max c₁.epoch c₂.epoch →
      -- The checkpoint `c` is justified.
      Justified V w genesis votes c →
      -- Assume the stake that joined its set since `V₀`, plus twice what left, is at most `b`.
      stake w (V c \ V₀) + 2 * stake w (V₀ \ V c) ≤ b) :
    -- Checkpoints `l` and `r` exist, and the epoch of `l` lies between those of `c₁` and `c₂`.
    ∃ l r : Checkpoint β, min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The epoch of `r` lies between those of `c₁` and `c₂` too.
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- Both `l` and `r` are justified, with validator sets `L` and `R`.
      Justified V w genesis votes l ∧ Justified V w genesis votes r ∧
      -- The slashable validators of `L` and `R` hold stake `x` with `w(V₀) ≤ 3 * x + 2 * b`.
      stake w V₀ ≤ 3 * stake w {v ∈ V l ∩ V r | Slashable votes v} + 2 * b := by
  obtain ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, h⟩ := accountable_safety_of_change_slack (U := V)
    (h₁.slackFinalized V) (h₂.slackFinalized V) hc V₀ w b
    fun c lo hi hj w' hw' => by
      rw [Set.mem_singleton_iff] at hw'
      subst w'
      rw [slackJustified_self] at hj
      simpa using change c lo hi hj
  rw [slackJustified_self] at hl hr
  exact ⟨l, r, lo₁, hi₁, lo₂, hi₂, hl, hr, h⟩

open scoped Classical in
/-- Accountable safety when the validator sets change slowly after a reference set `V₀`. -/
theorem accountable_safety_of_steps [DecidableEq ν] {c₁ c₂ : Checkpoint β}
    -- The checkpoint `c₁` is finalized.
    (h₁ : Finalized V w genesis votes c₁)
    -- The checkpoint `c₂` is finalized.
    (h₂ : Finalized V w genesis votes c₂)
    -- The blocks of the two checkpoints conflict.
    (hc : Conflicting c₁.block c₂.block)
    -- The reference is a set `V₀`.
    (V₀ : Finset ν)
    -- The count `n` bounds the steps, and `d` bounds the change of each step.
    (n d : ℕ)
    -- Each checkpoint `c` with its epoch between those of `c₁` and `c₂` meets the condition below.
    (steps : ∀ c : Checkpoint β, min c₁.epoch c₂.epoch ≤ c.epoch →
      c.epoch ≤ max c₁.epoch c₂.epoch →
      -- The checkpoint `c` is justified.
      Justified V w genesis votes c →
      -- Sets `S` lead from `V₀` to the set of `c` in at most `n` steps, and may depend on `c`.
      ∃ S : ℕ → Finset ν, ∃ m ≤ n, S 0 = V₀ ∧ S m = V c ∧
        -- Each step before `m` obeys the bound below; a step can stand for one epoch.
        ∀ i < m,
          -- The stake that joins plus twice the stake that leaves is at most `d`.
          stake w (S (i + 1) \ S i) + 2 * stake w (S i \ S (i + 1)) ≤ d) :
    -- Checkpoints `l` and `r` exist, and the epoch of `l` lies between those of `c₁` and `c₂`.
    ∃ l r : Checkpoint β, min c₁.epoch c₂.epoch ≤ l.epoch ∧ l.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- The epoch of `r` lies between those of `c₁` and `c₂` too.
      min c₁.epoch c₂.epoch ≤ r.epoch ∧ r.epoch ≤ max c₁.epoch c₂.epoch ∧
      -- Both `l` and `r` are justified, with validator sets `L` and `R`.
      Justified V w genesis votes l ∧ Justified V w genesis votes r ∧
      -- The slashable validators of `L` and `R` hold `x` with `w(V₀) ≤ 3 * x + 2 * n * d`.
      stake w V₀ ≤
        -- So `x` is at least a third of the stake of `V₀`, less two thirds of `n * d`.
        3 * stake w {v ∈ V l ∩ V r | Slashable votes v} + 2 * (n * d) := by
  -- The change of each set since `V₀` is at most the changes of its steps, so at most `n * d`.
  refine accountable_safety_of_change h₁ h₂ hc V₀ (n * d) fun c lo hi hj => ?_
  obtain ⟨S, m, hm, h0, hS, hstep⟩ := steps c lo hi hj
  rw [← h0, ← hS]
  exact (stake_sdiff_add_two_mul_le S hstep).trans (Nat.mul_le_mul_right d hm)

/-- Accountable safety with one validator set `V` for every vote.

It is Theorem 1 of Casper FFG §2.1 and Theorem 5.2 of Gasper.

With zero total stake the conclusion holds for every set of votes.

So the theorem has content only for positive stake. -/
theorem accountable_safety {V : Finset ν} {c₁ c₂ : Checkpoint β}
    -- Take two finalized checkpoints whose blocks conflict.
    (h₁ : Finalized (fun _ => V) w genesis votes c₁)
    (h₂ : Finalized (fun _ => V) w genesis votes c₂)
    (hc : Conflicting c₁.block c₂.block) :
    -- Then validators of `V` with at least one third of its stake are slashable.
    OneThirdSlashable V w votes := by
  classical
  obtain ⟨l, r, -, -, -, -, -, -, h⟩ := accountable_safety_dynamic h₁ h₂ hc
  have h := (h V).1
  simp only [Finset.inter_self, Finset.sdiff_self, stake, Finset.sum_empty] at h
  unfold OneThirdSlashable
  simp only [stake]
  omega

end EthLib.Consensus.Models.Ffg
