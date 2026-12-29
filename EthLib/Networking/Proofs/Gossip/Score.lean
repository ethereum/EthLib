module

public import EthLib.Networking.Gossip.Score
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Proofs: the score of a gossipsub peer

- `P₆` is zero exactly when the peers on the IP address of the peer are at most the threshold.
- `P₃` is positive exactly for a mesh peer past the activation, below the delivery threshold.
- A counter decays to zero in finitely many steps, for a factor below one and a positive threshold.
- The score moves with each counter by the sign of its weight, for nonnegative topic weights.
- With valid thresholds, a graylisted peer is below the publish, gossip and zero thresholds.
- The standing of a lower score raises every flag that a higher score raises.
-/

@[expose] public section

namespace EthLib.Networking.Proofs.Gossip.Score

open EthLib.Networking.Gossip

/-- `P₆` is zero exactly when the peers on the IP address are at most the threshold. -/
theorem p6_eq_zero_iff (params : ScoreParams) (pc : PeerCounters) :
    params.p6 pc = 0 ↔ pc.ipColocated ≤ params.ipColocationFactorThreshold := by
  unfold ScoreParams.p6
  split
  · rename_i h
    have hpos : (0 : Rat) <
        ((pc.ipColocated - params.ipColocationFactorThreshold : Nat) : Rat) := by
      exact_mod_cast Nat.sub_pos_of_lt h
    constructor
    · intro e
      exact absurd e (pow_ne_zero 2 hpos.ne')
    · intro h'
      omega
  · rename_i h
    exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- `P₆` is never negative. -/
theorem p6_nonneg (params : ScoreParams) (pc : PeerCounters) : 0 ≤ params.p6 pc := by
  unfold ScoreParams.p6
  split
  · exact sq_nonneg _
  · exact le_refl _

/-- `P₆` does not decrease as more peers share the IP address of the peer. -/
theorem p6_mono (params : ScoreParams) (pc : PeerCounters) {n : Nat} (h : pc.ipColocated ≤ n) :
    params.p6 pc ≤ params.p6 { pc with ipColocated := n } := by
  unfold ScoreParams.p6
  dsimp only
  split
  · rename_i ha
    simp only [show params.ipColocationFactorThreshold < n by omega, ↓reduceIte]
    have h1 : ((pc.ipColocated - params.ipColocationFactorThreshold : Nat) : Rat) ≤
        ((n - params.ipColocationFactorThreshold : Nat) : Rat) := by
      exact_mod_cast Nat.sub_le_sub_right h _
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  · split
    · exact sq_nonneg _
    · exact le_refl _

/-- The deficit of mesh deliveries is never negative. -/
theorem deficit_nonneg (tp : TopicScoreParams) (now : Nat) (tc : TopicCounters) :
    0 ≤ tp.deficit now tc := by
  unfold TopicScoreParams.deficit
  split
  · exact le_refl _
  · split
    · rename_i h
      exact sub_nonneg.2 h.2.le
    · exact le_refl _

/-- `P₃` is positive exactly for a mesh peer past the activation, below the delivery threshold.

A time in mesh equal to the activation does not count. -/
theorem p3_pos_iff (tp : TopicScoreParams) (now : Nat) (tc : TopicCounters) :
    0 < tp.p3 now tc ↔ ∃ t, tc.graftedAt = some t ∧
      tp.meshMessageDeliveriesActivation < now - t ∧
      tc.meshMessageDeliveries < tp.meshMessageDeliveriesThreshold := by
  unfold TopicScoreParams.p3 TopicScoreParams.deficit
  cases hg : tc.graftedAt with
  | none => simp
  | some t =>
    dsimp only
    split
    · rename_i h
      have hpos : 0 < tp.meshMessageDeliveriesThreshold - tc.meshMessageDeliveries :=
        sub_pos.2 h.2
      exact ⟨fun _ => ⟨t, rfl, h⟩, fun _ => mul_pos hpos hpos⟩
    · rename_i h
      simp only [mul_zero, lt_irrefl, false_iff, not_exists, not_and]
      intro t' e h1 h2
      cases e
      exact h ⟨h1, h2⟩

/-- `P₃` is never negative. -/
theorem p3_nonneg (tp : TopicScoreParams) (now : Nat) (tc : TopicCounters) : 0 ≤ tp.p3 now tc :=
  mul_self_nonneg _

/-- More mesh deliveries never raise `P₃`. -/
theorem p3_antitone (tp : TopicScoreParams) (now : Nat) (tc : TopicCounters) {x : Rat}
    (h : tc.meshMessageDeliveries ≤ x) :
    tp.p3 now { tc with meshMessageDeliveries := x } ≤ tp.p3 now tc := by
  have hd : tp.deficit now { tc with meshMessageDeliveries := x } ≤ tp.deficit now tc := by
    unfold TopicScoreParams.deficit
    dsimp only
    cases tc.graftedAt with
    | none => exact le_refl _
    | some t =>
      dsimp only
      split
      · rename_i hx
        simp only [show tp.meshMessageDeliveriesActivation < now - t ∧
          tc.meshMessageDeliveries < tp.meshMessageDeliveriesThreshold from
            ⟨hx.1, lt_of_le_of_lt h hx.2⟩, and_self, ↓reduceIte]
        linarith
      · split
        · rename_i hy
          exact sub_nonneg.2 hy.2.le
        · exact le_refl _
  exact mul_self_le_mul_self (deficit_nonneg _ _ _) hd

/-- `P₁` does not decrease with time. -/
theorem p1_mono (tp : TopicScoreParams) (tc : TopicCounters) {now now' : Nat}
    (h : now ≤ now') : tp.p1 now tc ≤ tp.p1 now' tc := by
  unfold TopicScoreParams.p1
  cases tc.graftedAt with
  | none => exact le_refl _
  | some t =>
    dsimp only
    refine min_le_min_right _ ?_
    exact_mod_cast Nat.div_le_div_right (Nat.sub_le_sub_right h t)

/-- One decay of a counter below the zero threshold gives zero. -/
theorem decayCounter_eq_zero {factor decayToZero value : Rat}
    (h : value * factor < decayToZero) : decayCounter factor decayToZero value = 0 := by
  simp [decayCounter, h]

/-- A decay keeps a counter between zero and its value, for a factor between zero and one. -/
theorem decayCounter_le {factor decayToZero value : Rat} (h0 : 0 ≤ factor) (h1 : factor ≤ 1)
    (hv : 0 ≤ value) :
    0 ≤ decayCounter factor decayToZero value ∧ decayCounter factor decayToZero value ≤ value := by
  unfold decayCounter
  dsimp only
  split
  · exact ⟨le_refl _, hv⟩
  · exact ⟨mul_nonneg hv h0, mul_le_of_le_one_right hv h1⟩

/-- Repeated decays equal the untruncated product while it stays at least the threshold. -/
theorem decayCounter_iterate_eq_mul {factor decayToZero value : Rat}
    -- The decay factor lies in `[0, 1]`.
    (h0 : 0 ≤ factor) (h1 : factor ≤ 1)
    -- The starting counter is nonnegative and the product stays at least the threshold.
    (hv : 0 ≤ value) {n : Nat} (hle : decayToZero ≤ value * factor ^ (n + 1)) :
    (decayCounter factor decayToZero)^[n + 1] value = value * factor ^ (n + 1) := by
  induction n with
  | zero =>
    rw [Function.iterate_one, pow_one]
    rw [pow_one] at hle
    unfold decayCounter
    dsimp only
    rw [ite_eq_right (not_lt_of_ge hle)]
  | succ n ih =>
    have hprev : decayToZero ≤ value * factor ^ (n + 1) := by
      refine le_trans hle ?_
      rw [pow_succ, ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hv (pow_nonneg h0 _)) h1
    rw [Function.iterate_succ_apply', ih hprev]
    unfold decayCounter
    dsimp only
    rw [mul_assoc, ← pow_succ, ite_eq_right (not_lt_of_ge hle)]

/-- Repeated decays reach zero exactly when the untruncated product falls below the threshold. -/
theorem decayCounter_iterate_eq_zero_iff {factor decayToZero value : Rat}
    -- The decay factor lies in `[0, 1]`.
    (h0 : 0 ≤ factor) (h1 : factor ≤ 1)
    -- The zero threshold is positive and the starting counter is nonnegative.
    (hz : 0 < decayToZero) (hv : 0 ≤ value) (n : Nat) :
    (decayCounter factor decayToZero)^[n + 1] value = 0 ↔
      value * factor ^ (n + 1) < decayToZero := by
  induction n with
  | zero =>
    rw [Function.iterate_one, pow_one]
    unfold decayCounter
    dsimp only
    split
    · rename_i hlt
      exact ⟨fun _ => hlt, fun _ => rfl⟩
    · rename_i hnot
      refine ⟨fun hzero => ?_, fun hlt => absurd hlt hnot⟩
      exact absurd (hzero ▸ hz) hnot
  | succ n ih =>
    have hstep : (decayCounter factor decayToZero)^[n + 2] value =
        decayCounter factor decayToZero ((decayCounter factor decayToZero)^[n + 1] value) :=
      Function.iterate_succ_apply' _ _ _
    constructor
    · intro hzero
      by_contra hnot
      have hzle : decayToZero ≤ value * factor ^ (n + 2) := not_lt.mp hnot
      rw [decayCounter_iterate_eq_mul h0 h1 hv hzle] at hzero
      exact not_lt_of_ge (hzero ▸ hzle) hz
    · intro hlt
      rw [hstep]
      by_cases hprev : value * factor ^ (n + 1) < decayToZero
      · rw [ih.mpr hprev]
        unfold decayCounter
        dsimp only
        rw [zero_mul, ite_eq_left hz]
      · rw [decayCounter_iterate_eq_mul h0 h1 hv (not_lt.mp hprev)]
        unfold decayCounter
        dsimp only
        rw [mul_assoc, ← pow_succ, ite_eq_left hlt]

/-- Iterating topic decay keeps the graft time and decays each counter independently. -/
theorem TopicScoreParams.decay_iterate_eq (tp : TopicScoreParams) (decayToZero : Rat)
    (tc : TopicCounters) (n : Nat) :
    -- After `n` steps, the graft time stays and each counter decays with its own factor.
    (tp.decay decayToZero)^[n] tc = {
      -- The graft time is unchanged.
      graftedAt := tc.graftedAt
      -- Each of the four topic counters decays with its own factor.
      firstMessageDeliveries :=
        (decayCounter tp.firstMessageDeliveriesDecay decayToZero)^[n] tc.firstMessageDeliveries
      meshMessageDeliveries :=
        (decayCounter tp.meshMessageDeliveriesDecay decayToZero)^[n] tc.meshMessageDeliveries
      meshFailurePenalty :=
        (decayCounter tp.meshFailurePenaltyDecay decayToZero)^[n] tc.meshFailurePenalty
      invalidMessageDeliveries :=
        (decayCounter tp.invalidMessageDeliveriesDecay decayToZero)^[n] tc.invalidMessageDeliveries
    } := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [TopicScoreParams.decay, Function.iterate_succ_apply']

/-- Repeated decays reach zero, for a factor below one and a positive zero threshold. -/
theorem decayCounter_iterate_eq_zero {factor decayToZero : Rat} (h0 : 0 ≤ factor)
    (h1 : factor < 1) (hz : 0 < decayToZero) (value : Rat) :
    ∃ n, (decayCounter factor decayToZero)^[n] value = 0 := by
  -- Each step gives zero, or the value times a power of the factor.
  have step : ∀ k, (decayCounter factor decayToZero)^[k] value = 0 ∨
      (decayCounter factor decayToZero)^[k] value = value * factor ^ k := by
    intro k
    induction k with
    | zero => exact Or.inr (by simp)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e | e <;> rw [e] <;> unfold decayCounter <;> dsimp only
      · left
        simp [zero_mul, hz]
      · split
        · exact Or.inl rfl
        · right
          rw [pow_succ, mul_assoc]
  -- Some power of the factor brings the value under the threshold.
  obtain ⟨m, hm⟩ : ∃ m, value * factor ^ (m + 1) < decayToZero := by
    rcases le_or_gt value 0 with hv | hv
    · refine ⟨0, lt_of_le_of_lt ?_ hz⟩
      exact mul_nonpos_of_nonpos_of_nonneg hv (pow_nonneg h0 _)
    · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hz hv) h1
      refine ⟨m, ?_⟩
      have hle : factor ^ (m + 1) ≤ factor ^ m := pow_le_pow_of_le_one h0 h1.le (Nat.le_succ m)
      calc value * factor ^ (m + 1) ≤ value * factor ^ m := mul_le_mul_of_nonneg_left hle hv.le
        _ < value * (decayToZero / value) := mul_lt_mul_of_pos_left hm hv
        _ = decayToZero := by field_simp
  refine ⟨m + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  rcases step m with e | e <;> rw [e] <;> apply decayCounter_eq_zero
  · simpa using hz
  · rw [mul_assoc, ← pow_succ]
    exact hm

/-- The score is at most another when every configured topic weighs at most as much there.

The other counters of the two peers are the same. -/
theorem score_le_of_topics (params : ScoreParams) (now : Nat) (a b : PeerCounters)
    (h : ∀ e ∈ params.topics, e.2.topicWeight * e.2.scoreBeforeTopicWeight now (a.topics e.1) ≤
      e.2.topicWeight * e.2.scoreBeforeTopicWeight now (b.topics e.1))
    (h5 : a.appSpecific = b.appSpecific) (h6 : a.ipColocated = b.ipColocated)
    (h7 : a.behaviourPenalty = b.behaviourPenalty) :
    params.score now a ≤ params.score now b := by
  have hsum := List.sum_le_sum (l := params.topics)
    (f := fun e => e.2.topicWeight * e.2.scoreBeforeTopicWeight now (a.topics e.1))
    (g := fun e => e.2.topicWeight * e.2.scoreBeforeTopicWeight now (b.topics e.1)) h
  have hcap : params.topicScore now a ≤ params.topicScore now b := by
    unfold ScoreParams.topicScore
    cases params.topicScoreCap with
    | none => exact hsum
    | some cap => exact min_le_min_right cap hsum
  unfold ScoreParams.score ScoreParams.p6 ScoreParams.p7
  rw [h5, h6, h7]
  linarith

/-- The score does not increase when the weighted value of one topic does not.

The weighted value does not increase in each configuration of the topic. -/
theorem score_le_update (params : ScoreParams) (now : Nat) (pc : PeerCounters) (t : String)
    (x y : TopicCounters)
    (h : ∀ tp, (t, tp) ∈ params.topics →
      tp.topicWeight * tp.scoreBeforeTopicWeight now x ≤
        tp.topicWeight * tp.scoreBeforeTopicWeight now y) :
    params.score now (pc.setTopic t x) ≤ params.score now (pc.setTopic t y) := by
  refine score_le_of_topics params now _ _ (fun e he => ?_) rfl rfl rfl
  by_cases ht : e.1 = t
  · simp only [PeerCounters.setTopic, ht, ↓reduceIte]
    exact h e.2 (ht ▸ he)
  · simp only [PeerCounters.setTopic, ht, ↓reduceIte, le_refl]

/-- More first deliveries in a topic never lower the score.

Each configuration of the topic has a nonnegative topic weight and weight of `P₂`. -/
theorem score_mono_firstMessageDeliveries (params : ScoreParams) (now : Nat) (pc : PeerCounters)
    (t : String) {x y : Rat} (hxy : x ≤ y)
    (hw : ∀ tp, (t, tp) ∈ params.topics →
      0 ≤ tp.topicWeight ∧ 0 ≤ tp.firstMessageDeliveriesWeight) :
    params.score now (pc.setTopic t { pc.topics t with firstMessageDeliveries := x }) ≤
      params.score now (pc.setTopic t { pc.topics t with firstMessageDeliveries := y }) := by
  refine score_le_update params now pc t _ _ fun tp htp => ?_
  obtain ⟨h1, h2⟩ := hw tp htp
  refine mul_le_mul_of_nonneg_left ?_ h1
  simp only [TopicScoreParams.scoreBeforeTopicWeight, TopicScoreParams.p1, TopicScoreParams.p2,
    TopicScoreParams.p3, TopicScoreParams.deficit, TopicScoreParams.p3b, TopicScoreParams.p4]
  have := mul_le_mul_of_nonneg_left hxy h2
  linarith

/-- More mesh deliveries in a topic never lower the score.

Each configuration of the topic has a nonnegative topic weight and a nonpositive weight of `P₃`. -/
theorem score_mono_meshMessageDeliveries (params : ScoreParams) (now : Nat) (pc : PeerCounters)
    (t : String) {x y : Rat} (hxy : x ≤ y)
    (hw : ∀ tp, (t, tp) ∈ params.topics →
      0 ≤ tp.topicWeight ∧ tp.meshMessageDeliveriesWeight ≤ 0) :
    params.score now (pc.setTopic t { pc.topics t with meshMessageDeliveries := x }) ≤
      params.score now (pc.setTopic t { pc.topics t with meshMessageDeliveries := y }) := by
  refine score_le_update params now pc t _ _ fun tp htp => ?_
  obtain ⟨h1, h3⟩ := hw tp htp
  refine mul_le_mul_of_nonneg_left ?_ h1
  have hp := p3_antitone tp now { pc.topics t with meshMessageDeliveries := x } (x := y) hxy
  have := mul_le_mul_of_nonpos_left hp h3
  simp only [TopicScoreParams.scoreBeforeTopicWeight, TopicScoreParams.p1, TopicScoreParams.p2,
    TopicScoreParams.p3b, TopicScoreParams.p4] at this ⊢
  linarith

/-- A larger mesh failure penalty in a topic never raises the score.

Each configuration of the topic has a nonnegative topic weight and a nonpositive weight of `P₃b`. -/
theorem score_antitone_meshFailurePenalty (params : ScoreParams) (now : Nat) (pc : PeerCounters)
    (t : String) {x y : Rat} (hxy : x ≤ y)
    (hw : ∀ tp, (t, tp) ∈ params.topics →
      0 ≤ tp.topicWeight ∧ tp.meshFailurePenaltyWeight ≤ 0) :
    params.score now (pc.setTopic t { pc.topics t with meshFailurePenalty := y }) ≤
      params.score now (pc.setTopic t { pc.topics t with meshFailurePenalty := x }) := by
  refine score_le_update params now pc t _ _ fun tp htp => ?_
  obtain ⟨h1, h2⟩ := hw tp htp
  refine mul_le_mul_of_nonneg_left ?_ h1
  simp only [TopicScoreParams.scoreBeforeTopicWeight, TopicScoreParams.p1, TopicScoreParams.p2,
    TopicScoreParams.p3, TopicScoreParams.deficit, TopicScoreParams.p3b, TopicScoreParams.p4]
  have := mul_le_mul_of_nonpos_left hxy h2
  linarith

/-- More invalid messages in a topic never raise the score.

Each configuration of the topic has a nonnegative topic weight and a nonpositive weight of `P₄`.

The counters are not negative, as the increments and decays keep them. -/
theorem score_antitone_invalidMessageDeliveries (params : ScoreParams) (now : Nat)
    (pc : PeerCounters) (t : String) {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hw : ∀ tp, (t, tp) ∈ params.topics →
      0 ≤ tp.topicWeight ∧ tp.invalidMessageDeliveriesWeight ≤ 0) :
    params.score now (pc.setTopic t { pc.topics t with invalidMessageDeliveries := y }) ≤
      params.score now (pc.setTopic t { pc.topics t with invalidMessageDeliveries := x }) := by
  refine score_le_update params now pc t _ _ fun tp htp => ?_
  obtain ⟨h1, h4⟩ := hw tp htp
  refine mul_le_mul_of_nonneg_left ?_ h1
  simp only [TopicScoreParams.scoreBeforeTopicWeight, TopicScoreParams.p1, TopicScoreParams.p2,
    TopicScoreParams.p3, TopicScoreParams.deficit, TopicScoreParams.p3b, TopicScoreParams.p4]
  have := mul_le_mul_of_nonpos_left (mul_self_le_mul_self hx hxy) h4
  linarith

/-- A larger application-specific score never lowers the score, with a nonnegative weight. -/
theorem score_mono_appSpecific (params : ScoreParams) (now : Nat) (pc : PeerCounters) {x : Rat}
    (h : pc.appSpecific ≤ x) (hw : 0 ≤ params.appSpecificWeight) :
    params.score now pc ≤ params.score now { pc with appSpecific := x } := by
  simp only [ScoreParams.score, ScoreParams.topicScore, ScoreParams.p6, ScoreParams.p7]
  have := mul_le_mul_of_nonneg_left h hw
  linarith

/-- More peers on the IP address of the peer never raise the score, with a nonpositive weight. -/
theorem score_antitone_ipColocated (params : ScoreParams) (now : Nat) (pc : PeerCounters) {n : Nat}
    (h : pc.ipColocated ≤ n) (hw : params.ipColocationFactorWeight ≤ 0) :
    params.score now { pc with ipColocated := n } ≤ params.score now pc := by
  have := mul_le_mul_of_nonpos_left (p6_mono params pc h) hw
  simp only [ScoreParams.score, ScoreParams.topicScore, ScoreParams.p7] at this ⊢
  linarith

/-- A larger counter of the behaviour penalty never lowers `P₇`. -/
theorem p7_mono (params : ScoreParams) (pc : PeerCounters) {x : Rat}
    (h : pc.behaviourPenalty ≤ x) : params.p7 pc ≤ params.p7 { pc with behaviourPenalty := x } := by
  unfold ScoreParams.p7
  dsimp only
  split <;> split
  · exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · linarith
  · positivity
  · exact le_refl _

/-- A larger behaviour penalty never raises the score, with a nonpositive weight. -/
theorem score_antitone_behaviourPenalty (params : ScoreParams) (now : Nat) (pc : PeerCounters)
    {x : Rat} (h : pc.behaviourPenalty ≤ x) (hw : params.behaviourPenaltyWeight ≤ 0) :
    params.score now { pc with behaviourPenalty := x } ≤ params.score now pc := by
  have := mul_le_mul_of_nonpos_left (p7_mono params pc h) hw
  simp only [ScoreParams.score, ScoreParams.topicScore, ScoreParams.p6] at this ⊢
  linarith

/-- `P₇` is zero while the counter of the behaviour penalty is at most the threshold. -/
theorem p7_of_le_threshold (params : ScoreParams) (pc : PeerCounters)
    (h : pc.behaviourPenalty ≤ params.behaviourPenaltyThreshold) : params.p7 pc = 0 := by
  simp [ScoreParams.p7, not_lt.mpr h]

/-- A prune adds `P₃` at the time of the prune to the mesh failure penalty. -/
theorem prune_meshFailurePenalty (tp : TopicScoreParams) (now : Nat) (tc : TopicCounters) :
    (tp.prune now tc).meshFailurePenalty = tc.meshFailurePenalty + tp.p3 now tc :=
  rfl

/-- A prune never lowers the mesh failure penalty. -/
theorem le_prune_meshFailurePenalty (tp : TopicScoreParams) (now : Nat) (tc : TopicCounters) :
    tc.meshFailurePenalty ≤ (tp.prune now tc).meshFailurePenalty :=
  le_add_of_nonneg_right (p3_nonneg tp now tc)

/-- With valid parameters, a peer alone on its IP address has no `P₆`. -/
theorem p6_alone {params : ScoreParams} (hv : params.Valid) {pc : PeerCounters}
    (h : pc.ipColocated ≤ 1) : params.p6 pc = 0 :=
  (p6_eq_zero_iff params pc).2 (le_trans h hv.2.2.2.2.1)

/-- A first delivery keeps the counter of `P₂` within its cap. -/
theorem firstDelivery_le_cap (tp : TopicScoreParams) (tc : TopicCounters) :
    (tp.firstDelivery tc).firstMessageDeliveries ≤ tp.firstMessageDeliveriesCap := by
  unfold TopicScoreParams.firstDelivery
  dsimp only
  split <;> exact min_le_right _ _

/-- A delivery in the mesh keeps the counter of `P₃` within its cap. -/
theorem meshDelivery_le_cap (tp : TopicScoreParams) (tc : TopicCounters) :
    (tp.meshDelivery tc).meshMessageDeliveries ≤ tp.meshMessageDeliveriesCap :=
  min_le_right _ _

/-- With valid thresholds, each threshold below a score implies the next ones below it too.

The graylist comes first, then the publish, gossip and zero thresholds. -/
theorem standing_chain {t : ScoreThresholds} (hv : t.Valid) (score : Rat) :
    ((t.standing score).belowGraylist = true → (t.standing score).belowPublish = true) ∧
      ((t.standing score).belowPublish = true → (t.standing score).belowGossip = true) ∧
      ((t.standing score).belowGossip = true → (t.standing score).negative = true) := by
  obtain ⟨hg, hp, hgl, -, -⟩ := hv
  simp only [ScoreThresholds.standing, decide_eq_true_eq]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith

/-- A lower score raises every flag of the standing that a higher score raises.

So the standing is antitone in the score: no flag drops as the score falls. -/
theorem standing_antitone (t : ScoreThresholds) {a b : Rat} (h : a ≤ b) :
    ((t.standing b).negative = true → (t.standing a).negative = true) ∧
      ((t.standing b).belowGossip = true → (t.standing a).belowGossip = true) ∧
      ((t.standing b).belowPublish = true → (t.standing a).belowPublish = true) ∧
      ((t.standing b).belowGraylist = true → (t.standing a).belowGraylist = true) := by
  simp only [ScoreThresholds.standing, decide_eq_true_eq]
  refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> linarith

/-- A peer is graylisted exactly when its score is below the graylist threshold. -/
theorem standing_belowGraylist_iff (t : ScoreThresholds) (score : Rat) :
    (t.standing score).belowGraylist = true ↔ score < t.graylist := by
  simp [ScoreThresholds.standing]

end EthLib.Networking.Proofs.Gossip.Score
