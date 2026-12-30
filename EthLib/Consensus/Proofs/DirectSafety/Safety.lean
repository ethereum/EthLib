module

public import EthLib.Consensus.Proofs.DirectSafety.Drift

/-!
# Direct accountable safety of two executions

Two runs from one genesis share a prefix up to `x`.

Each then runs a tail of its own, and the two end in conflicting finalized checkpoints.

Then the accountable keys hold at least a third of the unslashed active stake at `x`.

Two thirds of the larger drift of the two tails are subtracted from that third.

Otherwise the hashes of the two runs show a collision or a zero root.

[Casper FFG] §2.1, Theorem 1, proves accountable safety for one set of validators.

[Gasper] §8.6, Theorem 8.3, proves it for changing sets.

These proofs do not go through those models.

[Casper FFG]: https://arxiv.org/abs/1710.09437
[Gasper]: https://arxiv.org/abs/2003.03052v3
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Stake of conflicting attesters

The denominator includes all active keys, slashed or not.
-/

/-- Change in voting support from the active keys at `x` to one quorum call. -/
noncomputable def QuorumCall.attesterDrift {g a : ForkedBeaconState preset}
    {run : Run config checks g a} (call : QuorumCall run) (x : ForkedBeaconState preset) : Nat :=
  -- Only a previous-epoch voter can contribute weight outside the active set.
  let support := activeKeys call.cached ∪ call.voters
  -- Charge losses twice, including the full balance of a key that leaves the support.
  2 * (∑ k ∈ activeKeys x.state, (effectiveWeight x.state k -
    Models.supported support (effectiveWeight call.cached) k)) +
  -- Charge gains once, including the full balance of a new key.
  (∑ k ∈ support, (effectiveWeight call.cached k -
    Models.supported (activeKeys x.state) (effectiveWeight x.state) k)) +
  -- Charge twice the voters outside the active keys of the call, which its denominator omits.
  2 * Models.stake (effectiveWeight call.cached) (support \ activeKeys call.cached)

/-- The call keeps the active keys and weights of `x` and counts only active keys. -/
def QuorumCall.StableAt {g a : ForkedBeaconState preset} {run : Run config checks g a}
    (call : QuorumCall run) (x : ForkedBeaconState preset) : Prop :=
  -- The call has the active keys of `x`.
  activeKeys call.cached = activeKeys x.state ∧
  -- Every voter of the call is active at the call.
  call.voters ⊆ activeKeys call.cached ∧
  -- Each active key of `x` has the same effective balance at the call as at `x`.
  ∀ k ∈ activeKeys x.state, effectiveWeight call.cached k = effectiveWeight x.state k

/-- A call that is stable at `x` has no drift from `x`. -/
theorem QuorumCall.attesterDrift_eq_zero {g a x : ForkedBeaconState preset}
    {run : Run config checks g a} {call : QuorumCall run} (stable : call.StableAt x) :
    call.attesterDrift x = 0 := by
  obtain ⟨keys, voters, weights⟩ := stable
  rw [keys] at voters
  -- Both sums range over the same keys with the same weights.
  simp only [attesterDrift, keys, Finset.union_eq_left.mpr voters, Finset.sdiff_self,
    Models.stake_empty]
  rw [Finset.sum_eq_zero (fun k hk => by simp [Models.supported, hk, weights k hk]),
    Finset.sum_eq_zero (fun k hk => by simp [Models.supported, hk, weights k hk])]
  rfl

/-- The target intervals of two calls, and their stake bound measured at `x`. -/
structure AttesterBound {g a b : ForkedBeaconState preset}
    (x : ForkedBeaconState preset) {left : Run config checks g a} {right : Run config checks g b}
    (one : QuorumCall left) (two : QuorumCall right) : Prop where
  /-- The first call targets an epoch between the two finalized epochs. -/
  oneTargetWithin : a.state.finalizedCheckpoint.epoch ≤ one.target.epoch ∧
    one.target.epoch ≤ b.state.finalizedCheckpoint.epoch
  /-- The second call targets an epoch between the two finalized epochs. -/
  twoTargetWithin : a.state.finalizedCheckpoint.epoch ≤ two.target.epoch ∧
    two.target.epoch ≤ b.state.finalizedCheckpoint.epoch
  /-- The active stake at `x` is at most three times the common stake plus both drifts. -/
  bound : Models.stake (effectiveWeight x.state) (activeKeys x.state) ≤
    3 * Models.stake (effectiveWeight x.state) (activeKeys x.state ∩ (one.voters ∩ two.voters)) +
    one.attesterDrift x + two.attesterDrift x

/-- With stable membership and weights and no previous-only voters, the overlap holds a third. -/
theorem AttesterBound.third {g x a b : ForkedBeaconState preset}
    -- One quorum call per run.
    {left : Run config checks g a} {right : Run config checks g b}
    {one : QuorumCall left} {two : QuorumCall right}
    -- Their common voters meet the bound with both changes of support.
    (attester : AttesterBound x one two)
    -- Each left call that targets an epoch between the finalized epochs is stable at `x`.
    (stableA : ∀ call : QuorumCall left,
      a.state.finalizedCheckpoint.epoch ≤ call.target.epoch →
        call.target.epoch ≤ b.state.finalizedCheckpoint.epoch → call.StableAt x)
    -- So is each such call of the right run.
    (stableB : ∀ call : QuorumCall right,
      a.state.finalizedCheckpoint.epoch ≤ call.target.epoch →
        call.target.epoch ≤ b.state.finalizedCheckpoint.epoch → call.StableAt x) :
    -- The common voters hold at least a third of the stake active at `x`.
    Models.stake (effectiveWeight x.state) (activeKeys x.state) ≤
      3 * Models.stake (effectiveWeight x.state)
        (activeKeys x.state ∩ (one.voters ∩ two.voters)) := by
  -- Both selected calls lie in the window, so both drifts vanish.
  have zeroOne := QuorumCall.attesterDrift_eq_zero
    (stableA one attester.oneTargetWithin.1 attester.oneTargetWithin.2)
  have zeroTwo := QuorumCall.attesterDrift_eq_zero
    (stableB two attester.twoTargetWithin.1 attester.twoTargetWithin.2)
  simpa only [zeroOne, zeroTwo, Nat.add_zero] using attester.bound

/-- Conflicting finalizations bound the stake of voters with a conflicting vote on each run. -/
theorem accountable_safety_attestations {g x a b : ForkedBeaconState preset}
    -- A shared run from genesis to `x`, then two tails.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The left run has active stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has active stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The left finalized epoch is at most the right one.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The headers of the runs differ up to the first slot of the earlier finalized epoch.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    -- Each run supplies a call.
    (∃ (one : QuorumCall (shared.append left)) (two : QuorumCall (shared.append right)),
      -- Their targets lie between the finalized epochs and their common voters meet the bound.
      AttesterBound x one two ∧
      -- For each common key the runs accepted conflicting votes for these links.
      ∀ key ∈ one.voters ∩ two.voters, ∃ d1 d2,
        ConflictingVotes (shared.append left) (shared.append right)
          one.source one.target two.source two.target key d1 d2) ∨
      -- Otherwise the runs show a hash collision or a zero root.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  rcases view_conflicting_fields_votes (shared.append left) (shared.append right)
      parameters genesis .realized .realized b.state.finalizedCheckpoint (.inr (.inr rfl))
      ordered conflict with ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, votes⟩ | hashes
  · obtain ⟨one, rfl⟩ := one.eq_inl_of_realized
    obtain ⟨two, rfl⟩ := two.eq_inl_of_realized
    refine .inl ⟨one, two,
      { oneTargetWithin :=
          ⟨UInt64.le_iff_toNat_le.mpr lowerOne, UInt64.le_iff_toNat_le.mpr upperOne⟩
        twoTargetWithin :=
          ⟨UInt64.le_iff_toNat_le.mpr lowerTwo, UInt64.le_iff_toNat_le.mpr upperTwo⟩
        bound := ?_ }, votes⟩
    -- Use the full active denominators and count only the intersection as accountable.
    have bound := Models.stake_le_accountable_add_change (activeKeys x.state)
      (activeKeys one.cached) (activeKeys two.cached)
      (activeKeys one.cached ∪ one.voters) (activeKeys two.cached ∪ two.voters)
      one.voters two.voters (one.voters ∩ two.voters)
      (effectiveWeight x.state) (effectiveWeight one.cached) (effectiveWeight two.cached)
      _ _ _ _ _ _ Finset.subset_union_left Finset.subset_union_left
      Finset.subset_union_right Finset.subset_union_right
      (quorum_count _ genesis enoughA one upperOne)
      (quorum_count _ genesis enoughB two upperTwo)
      (Finset.Subset.refl _)
      -- Charging every loss also covers the losses outside the intersection.
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (by intros; exact Nat.zero_le _))
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (by intros; exact Nat.zero_le _))
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    unfold QuorumCall.attesterDrift
    dsimp only
    omega
  · exact .inr hashes

/-! ## Accountability including slashings in the two tails -/

/-- The unslashed keys active at `x` that are accountable on the two tails. -/
noncomputable def accountableKeys {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) : Finset BLSPubkey := by
  classical
  -- A key is accountable when the runs accepted two of its votes that meet the slashing test.
  --
  -- It is also accountable when a block of either tail applied a slashing that names it.
  --
  -- That slashing may be a proposer slashing.
  --
  -- The votes are the attestations that the blocks of the runs applied, read by public key.
  --
  -- A slashing in the shared prefix does not make a key accountable by itself.
  --
  -- A key slashed by `x` is outside the reference set and outside the accountable keys.
  --
  -- A prefix slashing can name a key without slashing it, so it can stay in the reference set.
  --
  -- Such a key is accountable only through double votes or through evidence in a tail.
  exact (unslashedKeys x.state).filter (Accountable shared left right)

/-- The direct-safety bound on two tails, or hash evidence on the two runs. -/
def AccountableOrHashEvidence {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (epoch : Nat) : Prop :=
  -- The unslashed stake at `x` is at most three times the accountable stake.
  --
  -- The weights are the effective balances at the states of the runs.
  Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
      3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
      -- Twice the larger drift of the two tails is added, each up to one epoch past `epoch`.
      --
      -- The drift charges twice the stake that leaves or loses balance after `x`.
      --
      -- It charges once the stake that joins or gains balance.
      --
      -- It also charges twice the stake active only at the previous epoch.
      --
      -- It is zero when the active validators and their effective balances stay the same.
      --
      -- They must stay so from the epoch before `x` to one epoch past `epoch`.
      --
      -- It is the largest drift that the tails observe, not a bound in closed form.
      --
      -- A key slashed by `x` stays out of the later drift only while its slashed flag stays set.
      --
      -- The proofs do not need that fact, because the drift is observed, not bounded.
      2 * max (derivedDrift epoch left) (derivedDrift epoch right) ∨
    -- Otherwise SHA-256 collides in the root of a header of the runs.
    --
    -- Or a header or state of the runs has root zero.
    HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)

/-- The direct-safety evidence up to an epoch holds up to any later epoch.

A later epoch reads more states, so each drift can only grow. -/
theorem AccountableOrHashEvidence.mono {g x a b : ForkedBeaconState preset}
    {shared : Run config checks g x} {left : Run config checks x a}
    {right : Run config checks x b} {epoch later : Nat}
    (evidence : AccountableOrHashEvidence shared left right epoch) (le : epoch ≤ later) :
    AccountableOrHashEvidence shared left right later := by
  refine evidence.imp (fun bound => bound.trans ?_) id
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (max_le_max (derivedDrift_mono le left) (derivedDrift_mono le right))) _

open Classical in
/-- Loss, gain and boundary drift measured against an unslashed reference subset. -/
noncomputable def stateDriftOn (reference : Finset BLSPubkey)
    (x y : ForkedBeaconState preset) : Nat :=
  2 * (∑ k ∈ reference.filter (¬ SlashedAt y.state ·),
    (effectiveWeight x.state k -
      Models.supported (recentKeys y.state) (effectiveWeight y.state) k)) +
    (∑ k ∈ recentKeys y.state, (effectiveWeight y.state k -
      Models.supported reference (effectiveWeight x.state) k)) + 2 * boundaryStake y

/-- A validator slashed at a quorum in a tail was slashed at `x`, or the tail has evidence. -/
theorem view_quorum_slashed_evidence {g x z : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and a tail from `x` to `z`.
    (shared : Run config checks g x) (tail : Run config checks x z)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The state `x` is no later than the first slot of epoch `low`.
    {low : Nat} (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    -- The quorum is a quorum call of the run, or the test of the step of the view of `z`.
    {view : TerminalView z} (call : ViewQuorum (shared.append tail) view)
    -- The quorum targets epoch `low` or later.
    (lower : low ≤ call.target.epoch.toNat) :
    -- Each slashed validator at the state of the quorum was slashed at `x` or named in the tail.
    ∀ v ∈ call.state.state.validators.data.toList, v.slashed = true →
      SlashedAt x.state v.pubkey ∨ tail.SlashingEvidence v.pubkey := by
  cases call with
  | inr c => exact tail.slashed_evidence
  | inl c =>
    intro v found flag
    -- The call is in the tail, so the run up to it starts at `x`.
    obtain ⟨pre, post, split⟩ := tail.contains_split (.slot c.advanced)
      (call_after_reference shared tail parameters low starts c lower)
    obtain ⟨_, _, _, _, validators, _⟩ := c.toEpochCall.selected_prefix
    refine (pre.slashed_evidence v
      (by simpa only [ViewQuorum.state, validators] using found) flag).imp_right ?_
    rintro ⟨u, w, step, inside, evidence⟩
    refine ⟨u, w, step, ?_, evidence⟩
    rw [split]
    exact (Run.contains_append _ post step).mpr (.inl (.earlier inside _))

open Classical in
/-- Two quorums with slashable common voters bound a subset of the unslashed stake at `x`. -/
private theorem view_pair_reference_bound {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The state `x` is no later than the first slot of epoch `low`.
    {low high : Nat} (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    -- The left run has active stake above 1.5 increments at epoch calls through `high + 1`.
    (enoughA : EnoughStake (shared.append left) high)
    -- The right run has active stake above 1.5 increments at epoch calls through `high + 1`.
    (enoughB : EnoughStake (shared.append right) high)
    -- The view of `a` has the stake floor that its step needs.
    {va : TerminalView a} {vb : TerminalView b} (terminalA : va.enough high)
    -- The view of `b` has the stake floor that its step needs.
    (terminalB : vb.enough high)
    -- Each quorum is a quorum call of its run, or the test of the step of its view.
    (one : ViewQuorum (shared.append left) va) (two : ViewQuorum (shared.append right) vb)
    -- The first quorum is in the tails: it targets epoch `low` or later.
    (lowerOne : low ≤ one.target.epoch.toNat)
    -- The second quorum is in the tails: it targets epoch `low` or later.
    (lowerTwo : low ≤ two.target.epoch.toNat)
    -- The first quorum targets epoch `high` or earlier.
    (withinOne : one.target.epoch.toNat ≤ high)
    -- The second quorum targets epoch `high` or earlier.
    (withinTwo : two.target.epoch.toNat ≤ high)
    -- The runs accepted two slashable votes from each key that both quorums counted.
    (overlap : ∀ key ∈ one.voters ∩ two.voters,
      Slashable (shared.append left) (shared.append right) key)
    -- The reference keys are unslashed keys active at `x`.
    (reference : Finset BLSPubkey) (referenceSubset : reference ⊆ unslashedKeys x.state) :
    -- The stake of the reference set is at most three times its accountable stake plus two drifts.
    Models.stake (effectiveWeight x.state) reference ≤
      3 * Models.stake (effectiveWeight x.state)
          (reference.filter (Accountable shared left right)) +
      -- Each drift is that of the reference set, from `x` to the state of a quorum.
      stateDriftOn reference x one.state + stateDriftOn reference x two.state := by
  classical
  -- A key slashed at a quorum and unslashed at `x` has slashing evidence in the tail of the quorum.
  let bad := reference.filter (Accountable shared left right)
  have facts {z : ForkedBeaconState preset} {tail : Run config checks x z}
      {view : TerminalView z}
      (enough : EnoughStake (shared.append tail) high) (terminal : view.enough high)
      (included : ∀ k, tail.SlashingEvidence k → Accountable shared left right k)
      (call : ViewQuorum (shared.append tail) view) (lower : low ≤ call.target.epoch.toNat)
      (within : call.target.epoch.toNat ≤ high) :
      call.voters ⊆ recentKeys call.state.state ∧
      2 * Models.stake (effectiveWeight call.state.state) (unslashedKeys call.state.state) ≤
        3 * Models.stake (effectiveWeight call.state.state) call.voters ∧
      (∑ k ∈ reference \ bad,
        (effectiveWeight x.state k - Models.supported (recentKeys call.state.state)
          (effectiveWeight call.state.state) k)) ≤
      ∑ k ∈ reference.filter (¬ SlashedAt call.state.state ·),
        (effectiveWeight x.state k - Models.supported (recentKeys call.state.state)
          (effectiveWeight call.state.state) k) := by
    -- Removing slashed keys from the denominator keeps a quorum.
    refine ⟨view_voters_recent _ parameters genesis call,
      (Nat.mul_le_mul_left 2 (Models.stake_mono (Finset.filter_subset _ _))).trans
        (view_quorum_count _ genesis enough terminal call within), ?_⟩
    -- A slashed validator at the state of the quorum was slashed at `x`, or the tail has evidence.
    have slashed := view_quorum_slashed_evidence shared tail parameters starts call lower
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨fresh, absent⟩ := Finset.mem_sdiff.mp hk
      refine Finset.mem_filter.mpr ⟨fresh, ?_⟩
      rintro ⟨v, found, key, flag⟩
      rcases slashed v found flag with early | evidence
      · exact (Finset.mem_filter.mp (referenceSubset fresh)).2 (key ▸ early)
      · exact absent (Finset.mem_filter.mpr ⟨fresh, key ▸ included _ evidence⟩)
    · intros; exact Nat.zero_le _
  obtain ⟨recentOne, quorumOne, lossOne⟩ :=
    facts enoughA terminalA (fun _ h => .inr (.inl h)) one lowerOne withinOne
  obtain ⟨recentTwo, quorumTwo, lossTwo⟩ :=
    facts enoughB terminalB (fun _ h => .inr (.inr h)) two lowerTwo withinTwo
  -- Include overlap outside the reference set; it contributes no reference weight.
  let accountable := bad ∪ (one.voters ∩ two.voters)
  have outsideLoss (s : ForkedBeaconState preset)
      (bound : (∑ k ∈ reference \ bad,
        (effectiveWeight x.state k - Models.supported (recentKeys s.state)
          (effectiveWeight s.state) k)) ≤
        ∑ k ∈ reference.filter (¬ SlashedAt s.state ·),
          (effectiveWeight x.state k - Models.supported (recentKeys s.state)
            (effectiveWeight s.state) k)) :
      (∑ k ∈ reference \ accountable,
        (effectiveWeight x.state k - Models.supported (recentKeys s.state)
          (effectiveWeight s.state) k)) ≤
        ∑ k ∈ reference.filter (¬ SlashedAt s.state ·),
          (effectiveWeight x.state k - Models.supported (recentKeys s.state)
            (effectiveWeight s.state) k) := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; omega)) bound
    exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left
  have same : reference ∩ accountable = bad := by
    ext k
    simp only [accountable, bad, Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨fresh, h | h⟩
      · exact h
      · exact ⟨fresh, .inl (overlap k (Finset.mem_inter.mpr h))⟩
    · intro h; exact ⟨h.1, .inl h⟩
  -- Recent keys are unslashed, so the unslashed active keys are recent.
  have inside (y : ForkedBeaconState preset) : unslashedKeys y.state ⊆ recentKeys y.state := by
    intro k member
    obtain ⟨active, fresh⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ active, fresh⟩
  -- A recent key outside the unslashed active keys is outside the active keys.
  have outside (y : ForkedBeaconState preset) :
      Models.stake (effectiveWeight y.state) (recentKeys y.state \ unslashedKeys y.state) ≤
        boundaryStake y := by
    apply Models.stake_mono
    intro k member
    obtain ⟨recent, notUnslashed⟩ := Finset.mem_sdiff.mp member
    exact Finset.mem_sdiff.mpr ⟨recent, fun active =>
      notUnslashed (Finset.mem_filter.mpr ⟨active, (Finset.mem_filter.mp recent).2⟩)⟩
  have bound := Models.stake_le_accountable_add_change reference
    (unslashedKeys one.state.state) (unslashedKeys two.state.state)
    (recentKeys one.state.state) (recentKeys two.state.state) one.voters two.voters
    accountable (effectiveWeight x.state) (effectiveWeight one.state.state)
    (effectiveWeight two.state.state)
    (∑ k ∈ reference.filter (¬ SlashedAt one.state.state ·),
      (effectiveWeight x.state k - Models.supported (recentKeys one.state.state)
        (effectiveWeight one.state.state) k))
    (∑ k ∈ reference.filter (¬ SlashedAt two.state.state ·),
      (effectiveWeight x.state k - Models.supported (recentKeys two.state.state)
        (effectiveWeight two.state.state) k))
    (∑ k ∈ recentKeys one.state.state, (effectiveWeight one.state.state k -
      Models.supported reference (effectiveWeight x.state) k))
    (∑ k ∈ recentKeys two.state.state, (effectiveWeight two.state.state k -
      Models.supported reference (effectiveWeight x.state) k))
    (boundaryStake one.state) (boundaryStake two.state)
    (inside one.state) (inside two.state) recentOne recentTwo quorumOne quorumTwo
    Finset.subset_union_right (outsideLoss one.state lossOne) (outsideLoss two.state lossTwo)
    (Nat.le_refl _) (Nat.le_refl _) (outside one.state) (outside two.state)
  rw [same] at bound
  dsimp only [bad] at bound
  unfold stateDriftOn
  omega

/-- The original reference set is one instance of the shared quorum transfer. -/
private theorem view_pair_bound {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The state `x` is no later than the first slot of epoch `low`.
    {low high : Nat} (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    -- The left run has active stake above 1.5 increments at epoch calls through `high + 1`.
    (enoughA : EnoughStake (shared.append left) high)
    -- The right run has active stake above 1.5 increments at epoch calls through `high + 1`.
    (enoughB : EnoughStake (shared.append right) high)
    -- The view of `a` has the stake floor that its step needs.
    {va : TerminalView a} {vb : TerminalView b} (terminalA : va.enough high)
    -- The view of `b` has the stake floor that its step needs.
    (terminalB : vb.enough high)
    -- Each quorum is a quorum call of its run, or the test of the step of its view.
    (one : ViewQuorum (shared.append left) va) (two : ViewQuorum (shared.append right) vb)
    -- The first quorum targets epoch `low` or later.
    (lowerOne : low ≤ one.target.epoch.toNat)
    -- The second quorum targets epoch `low` or later.
    (lowerTwo : low ≤ two.target.epoch.toNat)
    -- The first quorum targets epoch `high` or earlier.
    (withinOne : one.target.epoch.toNat ≤ high)
    -- The second quorum targets epoch `high` or earlier.
    (withinTwo : two.target.epoch.toNat ≤ high)
    -- Each key that voted in both quorums is slashable on the two runs.
    (overlap : ∀ key ∈ one.voters ∩ two.voters,
      Slashable (shared.append left) (shared.append right) key) :
    -- The unslashed stake at `x` is at most three times the accountable stake plus two drifts.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
      3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
      -- Each drift runs from `x` to the state of a quorum.
      stateDrift x one.state + stateDrift x two.state := by
  exact view_pair_reference_bound shared left right parameters genesis starts enoughA enoughB
    terminalA terminalB one two lowerOne lowerTwo withinOne withinTwo overlap
    (unslashedKeys x.state) (Finset.Subset.refl _)

/-- A conflict between two checkpoints puts `x` no later than the first slot of the earlier epoch.

The first checkpoint has the earlier epoch. -/
theorem conflict_starts {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (f j : Checkpoint) (ordered : f.epoch ≤ j.epoch)
    (conflict : Conflict (shared.append left) (shared.append right) f j) :
    x.state.slot.toNat ≤ f.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat := by
  apply shared.slot_le_of_checkpointPath_ne left right
  simpa only [Conflict, UInt64.min_def, ite_eq_left ordered] using conflict

open Classical in
/-- The conflict's selected calls transfer a reference chosen from their target epochs. -/
theorem accountable_safety_at_calls_reference {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    (j : Checkpoint)
    -- The left run has active stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    -- The right run has active stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    -- The checkpoint `j` is a justified field or the finalized field of `b`.
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint ∨
      j = b.state.finalizedCheckpoint)
    -- It is at the finalized epoch of `a` or later.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    -- The finalized field of `a` conflicts with `j` on the two runs.
    (conflict : Conflict (shared.append left) (shared.append right) a.state.finalizedCheckpoint j)
    -- A reference set for each pair of target epochs.
    (reference : Nat → Nat → Finset BLSPubkey)
    -- Each reference set is inside the unslashed keys active at `x`.
    (inside : ∀ e f, reference e f ⊆ unslashedKeys x.state) :
    -- Either two quorum calls of the runs bound the reference set of their target epochs.
    (∃ one two : EitherCall (shared.append left) (shared.append right),
      -- The first targets an epoch from the finalized epoch of `a` through the epoch of `j`.
      a.state.finalizedCheckpoint.epoch.toNat ≤ one.targetEpoch ∧ one.targetEpoch ≤ j.epoch.toNat ∧
      -- The second targets an epoch in that range too.
      a.state.finalizedCheckpoint.epoch.toNat ≤ two.targetEpoch ∧ two.targetEpoch ≤ j.epoch.toNat ∧
      -- The set `r` is the reference set of the two target epochs.
      let r := reference one.targetEpoch two.targetEpoch
      -- The stake of `r` at `x` is at most three times its accountable stake plus two drifts.
      Models.stake (effectiveWeight x.state) r ≤
        3 * Models.stake (effectiveWeight x.state) (r.filter (Accountable shared left right)) +
          -- Each drift is that of `r`, from `x` to the state of a call.
          stateDriftOn r x one.state + stateDriftOn r x two.state) ∨
      -- Or the hash objects of the two runs hold hash evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  rcases view_conflicting_fields_quorums (shared.append left) (shared.append right)
      parameters genesis .realized .realized j field ordered conflict with
    ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, overlap⟩ | hashes
  · have bound := view_pair_reference_bound shared left right parameters genesis
      (conflict_starts shared left right _ j ordered conflict) enoughA enoughB
      (va := .realized) (vb := .realized) trivial trivial one two lowerOne lowerTwo
      upperOne upperTwo overlap (reference one.target.epoch.toNat two.target.epoch.toNat)
          (inside _ _)
    obtain ⟨one, rfl⟩ := one.eq_inl_of_realized
    obtain ⟨two, rfl⟩ := two.eq_inl_of_realized
    exact .inl ⟨.inl one, .inr two, lowerOne, upperOne, lowerTwo, upperTwo, bound⟩
  · exact .inr hashes

/-- Conflicting fields of the runs give two quorum calls that bound the stake, or hash evidence. -/
theorem accountable_safety_at_calls {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    (j : Checkpoint)
    -- The left run has active stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    -- The right run has active stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    -- The field of the right run is justified or finalized.
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint ∨
      j = b.state.finalizedCheckpoint)
    -- It is at the finalized epoch of `a` or later.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    -- The finalized field of `a` conflicts with `j` on the two runs.
    (conflict : Conflict (shared.append left) (shared.append right) a.state.finalizedCheckpoint j) :
    -- Either two quorum calls of the runs bound the unslashed stake at `x`.
    (∃ one two : EitherCall (shared.append left) (shared.append right),
      -- The first targets an epoch from the finalized epoch of `a` through the epoch of `j`.
      a.state.finalizedCheckpoint.epoch.toNat ≤ one.targetEpoch ∧ one.targetEpoch ≤ j.epoch.toNat ∧
      -- The second targets an epoch in that range too.
      a.state.finalizedCheckpoint.epoch.toNat ≤ two.targetEpoch ∧ two.targetEpoch ≤ j.epoch.toNat ∧
      -- The unslashed stake at `x` is at most three times the accountable stake plus two drifts.
      Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
        -- Each drift runs from `x` to the state of a call.
        stateDrift x one.state + stateDrift x two.state) ∨
      -- Otherwise SHA-256 collides in a header root of the runs, or a header or state root is zero.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  exact accountable_safety_at_calls_reference shared left right parameters genesis j enoughA enoughB
    field ordered conflict (fun _ _ => unslashedKeys x.state) (fun _ _ => Finset.Subset.refl _)

/-- The drift of a tail observes its last state when that state is within the horizon. -/
private theorem stateDrift_le_derivedDrift {x z : ForkedBeaconState preset} {high : Nat}
    (run : Run config checks x z) (bounded : (getCurrentEpoch z.state).toNat ≤ high + 1) :
    stateDrift x z ≤ derivedDrift high run := by
  cases run with
  | nil => exact Nat.le_refl _
  | snoc pre step =>
    simp only [derivedDrift, ite_eq_left bounded]; exact Nat.le_max_right _ _

/-- Caching the slot keeps the slot and validators.

So a quorum call's cached state keeps the epoch, slashed flags, recent keys and drift. -/
theorem QuorumCall.cached_frame {g y : ForkedBeaconState preset}
    {run : Run config checks g y} (call : QuorumCall run) (x : ForkedBeaconState preset) :
    getCurrentEpoch call.cached = getCurrentEpoch call.before.state ∧
    SlashedAt call.cached = SlashedAt call.before.state ∧
    recentKeys call.cached = recentKeys call.before.state ∧
    stateDrift x ⟨call.before.fork, call.cached⟩ = stateDrift x call.before := by
  obtain ⟨_, _, _, frame, validators, _⟩ := call.toEpochCall.selected_prefix
  have sameEpoch : getCurrentEpoch call.cached = getCurrentEpoch call.before.state := frame.epochs.1
  have weight : effectiveWeight call.cached = effectiveWeight call.before.state := by
    funext k
    simp only [effectiveWeight, validators]
  have slashed : SlashedAt call.cached = SlashedAt call.before.state := by
    funext k
    simp only [SlashedAt, validators]
  have keys : keysAt call.cached = keysAt call.before.state := by
    funext indices
    unfold keysAt
    rw [validators]
  have indices : getActiveValidatorIndices call.cached =
      getActiveValidatorIndices call.before.state := by
    funext epoch
    unfold getActiveValidatorIndices
    rw [validators]
  have active : activeKeys call.cached = activeKeys call.before.state := by
    unfold activeKeys
    rw [keys, indices, sameEpoch]
  have recent : recentKeys call.cached = recentKeys call.before.state := by
    unfold recentKeys getPreviousEpoch
    rw [slashed, active, keys, indices, sameEpoch]
  refine ⟨sameEpoch, slashed, recent, ?_⟩
  simp only [stateDrift, referenceLoss, referenceGain, boundaryStake]
  rw [weight, slashed, recent, active]

private theorem selected_call_drift_le {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y)
    (parameters : Parameters preset) (low high : Nat)
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (call : QuorumCall (shared.append tail))
    (lower : low ≤ call.target.epoch.toNat) (upper : call.target.epoch.toNat ≤ high) :
    stateDrift x ⟨call.before.fork, call.cached⟩ ≤ derivedDrift high tail := by
  have member := call_after_reference shared tail parameters low starts call lower
  obtain ⟨pre, post, split⟩ := tail.contains_split (.slot call.advanced) member
  let before := call.before
  have cached := call.cached_frame x
  have epoch : (getCurrentEpoch before.state).toNat ≤ high + 1 := by
    have target := call.currentEpoch_le
    rw [cached.1] at target
    dsimp only [before]
    omega
  have mono {u v : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u v) :
      derivedDrift high pre ≤ derivedDrift high (pre.append post) := by
    induction post with
    | nil => exact Nat.le_refl _
    | snoc post step ih =>
      simp only [Run.append, derivedDrift]
      split
      · exact ih.trans (Nat.le_max_left _ _)
      · exact ih
  have next : derivedDrift high pre ≤ derivedDrift high (pre.snoc (.slot call.advanced)) := by
    simp only [derivedDrift]
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  rw [cached.2.2.2]
  have result := (stateDrift_le_derivedDrift pre epoch).trans (next.trans (mono _ post))
  simpa only [← split] using result

/-- The drift at the state of a call of either run is at most the larger drift of the tails.

The call targets an epoch from `low` to `high`, and `x` is no later than the first slot of `low`. -/
private theorem either_call_drift_le {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (low high : Nat)
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    (c : EitherCall (shared.append left) (shared.append right))
    (lower : low ≤ c.targetEpoch) (upper : c.targetEpoch ≤ high) :
    stateDrift x c.state ≤ max (derivedDrift high left) (derivedDrift high right) := by
  cases c with
  | inl c => exact (selected_call_drift_le shared left parameters low high starts c lower
      upper).trans (Nat.le_max_left _ _)
  | inr c => exact (selected_call_drift_le shared right parameters low high starts c lower
      upper).trans (Nat.le_max_right _ _)

/-- Conflicting finalized fields of the two runs give the direct-safety bound or hash evidence. -/
theorem accountable_safety {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The left run has active stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has active stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The left finalized epoch is at most the right one.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The conflict puts `x` no later than the first slot of the earlier finalized epoch.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    -- The direct-safety bound holds to one past the right finalized epoch, or hashes show evidence.
    AccountableOrHashEvidence shared left right b.state.finalizedCheckpoint.epoch.toNat := by
  rcases accountable_safety_at_calls shared left right parameters genesis
    b.state.finalizedCheckpoint enoughA enoughB (.inr (.inr rfl)) ordered conflict with
    witnesses | hashes
  · obtain ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, bound⟩ := witnesses
    have start := conflict_starts shared left right _ _ ordered conflict
    have first := either_call_drift_le shared left right parameters _ _ start one lowerOne upperOne
    have second := either_call_drift_le shared left right parameters _ _ start two lowerTwo upperTwo
    exact .inl (by omega)
  · exact .inr hashes

/-- Two conflicting finalized checkpoints put the epoch of `x` at or before the earlier one.

The first checkpoint has the earlier epoch. -/
theorem epoch_le_of_conflict {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    (getCurrentEpoch x.state).toNat ≤ a.state.finalizedCheckpoint.epoch.toNat := by
  have start := conflict_starts shared left right _ _ ordered conflict
  rw [getCurrentEpoch_toNat]
  -- The slot of `x` is at most the first slot of the earlier epoch.
  rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
  · simp [zero]
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact start)

/-- Direct accountable safety in its one-third form, for a stable set of unslashed active keys. -/
theorem accountable_safety_third {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    -- The left run has active stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right run has active stake above 1.5 increments to the finalized epoch of `b` plus one.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The left finalized epoch is at most the right one.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The finalized checkpoints of the two runs conflict.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    -- Each state `u` of the left tail, `x` included, keeps the keys and has recent keys active.
    (stableA : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u a), pre.append post = left →
        -- The current epoch of `u` is at most one past the later finalized epoch.
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          -- Its unslashed active keys and balances are those of `x`, less the keys slashed since.
          StableKeys x u)
    -- Each state `u` of the right tail, `x` included, keeps the keys and has recent keys active.
    (stableB : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u b), pre.append post = right →
        -- The current epoch of `u` is at most one past the later finalized epoch.
        (getCurrentEpoch u.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
          -- Its unslashed active keys and balances are those of `x`, less the keys slashed since.
          StableKeys x u) :
    -- The accountable keys hold at least a third of the unslashed active stake at `x`.
    Models.stake (effectiveWeight x.state) (unslashedKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) ∨
      -- Otherwise SHA-256 collides in a header root of the runs, or a header or state root is zero.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) := by
  -- The epoch of `x` is at or before the earlier finalized epoch, so within the window.
  have startEpoch : (getCurrentEpoch x.state).toNat ≤
      b.state.finalizedCheckpoint.epoch.toNat + 1 := by
    have earlier := epoch_le_of_conflict shared left right ordered conflict
    have later := UInt64.le_iff_toNat_le.mp ordered
    omega
  have zeroA := derivedDrift_eq_zero_of_stableKeys _ left startEpoch stableA
  have zeroB := derivedDrift_eq_zero_of_stableKeys _ right startEpoch stableB
  rcases accountable_safety shared left right parameters genesis enoughA enoughB ordered
    conflict with bound | hashes
  · rw [zeroA, zeroB] at bound
    exact .inl (by simpa using bound)
  · exact .inr hashes

/-- The drift at the state of a quorum of the view is at most the drift of the tail.

The quorum targets an epoch from `low` to `high`, and `x` is no later than the first slot of `low`.

The test of the step counts at the last state, at most one epoch past `high`. -/
theorem view_drift {g x a : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x a)
    (parameters : Parameters preset) (low high : Nat)
    (starts : x.state.slot.toNat ≤ low * preset.SLOTS_PER_EPOCH.toNat)
    {view : TerminalView a} (call : ViewQuorum (shared.append tail) view)
    (lower : low ≤ call.target.epoch.toNat) (upper : call.target.epoch.toNat ≤ high) :
    stateDrift x call.state ≤ derivedDrift high tail := by
  cases call with
  | inl c => exact selected_call_drift_le shared tail parameters low high starts c lower upper
  | inr c =>
    exact stateDrift_le_derivedDrift tail
      (c.currentEpoch_le.trans (Nat.add_le_add_right upper 1))

/-- Conflicting finalized and justified fields of the views give the bound or hash evidence. -/
theorem accountable_safety_justified_terminal {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- A view is the last state of a run, or one justification step on it, as fork choice runs it.
    (va : TerminalView a) (vb : TerminalView b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    (j : Checkpoint)
    -- The left run has active stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    -- The right run has active stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    -- The view of `a` has the stake floor that its step needs, through `j.epoch + 1`.
    (terminalA : va.enough j.epoch.toNat)
    -- The view of `b` has the stake floor that its step needs, through `j.epoch + 1`.
    (terminalB : vb.enough j.epoch.toNat)
    -- The checkpoint `j` is a justified field of the view of `b`.
    (field : j = vb.state.previousJustifiedCheckpoint ∨ j = vb.state.currentJustifiedCheckpoint)
    -- The justified field is at the finalized epoch of the view of `a` or later.
    (ordered : va.state.finalizedCheckpoint.epoch ≤ j.epoch)
    -- The finalized field of the view of `a` conflicts with `j` on the two runs.
    (conflict : Conflict (shared.append left) (shared.append right)
      va.state.finalizedCheckpoint j) :
    -- The direct-safety bound holds through `j.epoch + 1`, or the hashes of the runs show evidence.
    AccountableOrHashEvidence shared left right j.epoch.toNat := by
  rcases view_conflicting_fields_quorums (shared.append left) (shared.append right)
      parameters genesis va vb j (field.imp_right Or.inl) ordered conflict with
    ⟨one, two, lowerOne, upperOne, lowerTwo, upperTwo, overlap⟩ | hashes
  · have starts := conflict_starts shared left right _ _ ordered conflict
    have bound := view_pair_bound shared left right parameters genesis starts enoughA enoughB
      terminalA terminalB one two lowerOne lowerTwo upperOne upperTwo overlap
    -- The step of a view counts at the last state, which lies within the horizon of the drift.
    have first := view_drift shared left parameters _ _ starts one lowerOne upperOne
    have second := view_drift shared right parameters _ _ starts two lowerTwo upperTwo
    exact .inl (by omega)
  · exact .inr hashes

/-- Conflicting finalized and justified fields of the runs give the bound or hash evidence. -/
theorem accountable_safety_justified {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    (j : Checkpoint)
    -- The left run has active stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    -- The right run has active stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    -- The checkpoint `j` is a justified field of `b`.
    (field : j = b.state.previousJustifiedCheckpoint ∨ j = b.state.currentJustifiedCheckpoint)
    -- The justified field is at the finalized epoch of `a` or later.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ j.epoch)
    -- With that order, the conflict puts `x` no later than the first slot of the finalized epoch.
    (conflict : Conflict (shared.append left) (shared.append right) a.state.finalizedCheckpoint j) :
    -- The direct-safety bound holds through `j.epoch + 1`, or the hashes of the runs show evidence.
    AccountableOrHashEvidence shared left right j.epoch.toNat :=
  accountable_safety_justified_terminal shared left right .realized .realized parameters genesis
    j enoughA enoughB trivial trivial field ordered conflict

/-- Two justified fields of the views at one epoch are equal, or bound the accountable stake. -/
theorem accountable_justified_unique_terminal {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, two tails from `x` to `a` and to `b`, and their views.
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b) (va : TerminalView a) (vb : TerminalView b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    (j k : Checkpoint)
    -- The left run has active stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    -- The right run has active stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    -- The view of `a` has the stake floor that its step needs, through `j.epoch + 1`.
    (terminalA : va.enough j.epoch.toNat)
    -- The view of `b` has the stake floor that its step needs, through `j.epoch + 1`.
    (terminalB : vb.enough j.epoch.toNat)
    -- The checkpoint `j` is a justified field of the view of `a`.
    (fieldA : j = va.state.previousJustifiedCheckpoint ∨ j = va.state.currentJustifiedCheckpoint)
    -- The checkpoint `k` is a justified field of the view of `b`.
    (fieldB : k = vb.state.previousJustifiedCheckpoint ∨ k = vb.state.currentJustifiedCheckpoint)
    -- The two checkpoints have one epoch.
    (epoch : j.epoch = k.epoch)
    -- The state `x` is no later than the first slot of that epoch.
    (starts : x.state.slot.toNat ≤ j.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    -- The checkpoints are equal.
    j = k ∨
      -- Or the direct-safety bound holds through `j.epoch + 1`, or the runs' hashes show evidence.
      AccountableOrHashEvidence shared left right j.epoch.toNat := by
  classical
  by_cases same : j = k
  · exact .inl same
  rcases view_justified_fields (shared.append left) genesis va j fieldA with
    initialA | ⟨one, targetA⟩ <;>
  rcases view_justified_fields (shared.append right) genesis vb k fieldB with
    initialB | ⟨two, targetB⟩
  · exact .inl (initialA.trans initialB.symm)
  · have zero : j.epoch.toNat = 0 := by rw [initialA]; rfl
    have pos := view_quorum_target_epoch_pos two
    rw [targetB, ← epoch] at pos
    omega
  · have zero : k.epoch.toNat = 0 := by rw [initialB]; rfl
    have pos := view_quorum_target_epoch_pos one
    rw [targetA, epoch] at pos
    omega
  have overlap := view_same_epoch _ _ parameters genesis one two
    (by rw [targetA, targetB]; exact epoch) (by rw [targetA, targetB]; exact same)
  have withinA : one.target.epoch.toNat = j.epoch.toNat := by rw [targetA]
  have withinB : two.target.epoch.toNat = j.epoch.toNat := by rw [targetB, epoch]
  have bound := view_pair_bound shared left right parameters genesis starts enoughA enoughB
    terminalA terminalB one two withinA.ge withinB.ge withinA.le withinB.le overlap
  have first := view_drift shared left parameters _ _ starts one withinA.ge withinA.le
  have second := view_drift shared right parameters _ _ starts two withinB.ge withinB.le
  exact .inr (.inl (by omega))

/-- Two justified fields of the runs at one epoch are equal, or they bound the accountable stake. -/
theorem accountable_justified_unique {g x a b : ForkedBeaconState preset}
    -- A shared run from `g` to `x`, and two tails from `x` to `a` and to `b`.
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b)
    -- The preset meets the conditions of the direct safety proof.
    (parameters : Parameters preset)
    -- The runs start at a genesis built from deposits.
    (genesis : Genesis config checks g)
    (j k : Checkpoint)
    -- The left run has active stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughA : EnoughStake (shared.append left) j.epoch.toNat)
    -- The right run has active stake above 1.5 increments at epoch calls through `j.epoch + 1`.
    (enoughB : EnoughStake (shared.append right) j.epoch.toNat)
    -- The checkpoint `j` is a justified field of `a`.
    (fieldA : j = a.state.previousJustifiedCheckpoint ∨ j = a.state.currentJustifiedCheckpoint)
    -- The checkpoint `k` is a justified field of `b`.
    (fieldB : k = b.state.previousJustifiedCheckpoint ∨ k = b.state.currentJustifiedCheckpoint)
    -- The two checkpoints have one epoch.
    (epoch : j.epoch = k.epoch)
    -- The state `x` is no later than the first slot of that epoch.
    (starts : x.state.slot.toNat ≤ j.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    -- The checkpoints are equal.
    j = k ∨
      -- Or the direct-safety bound holds through `j.epoch + 1`, or the runs' hashes show evidence.
      AccountableOrHashEvidence shared left right j.epoch.toNat :=
  accountable_justified_unique_terminal shared left right .realized .realized parameters genesis
    j k enoughA enoughB trivial trivial fieldA fieldB epoch starts

/-- Data that one of the two runs checked in an aggregate that names `key`. -/
def VerifiedEither {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (key : BLSPubkey) (data : AttestationData) : Prop :=
  (∃ c : AttestationCheck left key, c.indexed.data = data) ∨
    ∃ c : AttestationCheck right key, c.indexed.data = data

/-- Two conflicting messages that name `key`, each with a check that one of the runs executed. -/
def VerifiedConflict {g a b : ForkedBeaconState preset} (left : Run config checks g a)
    (right : Run config checks g b) (key : BLSPubkey) : Prop :=
  (∃ d₁ d₂, VerifiedEither left right key d₁ ∧ VerifiedEither left right key d₂ ∧
      isSlashableAttestationData d₁ d₂ = true) ∨
    (∃ c : HeaderCheck left key, ProposerConflict c.slashing) ∨
    ∃ c : HeaderCheck right key, ProposerConflict c.slashing

/-- A slashing that a block of one run applied gives two checks of its own.

They are two checks of attestations that conflict, or two checks of conflicting headers. -/
theorem checked_of_slashingEvidence {g a : ForkedBeaconState preset}
    {run : Run config checks g a} {key : BLSPubkey} (evidence : run.SlashingEvidence key) :
    (∃ one two : AttestationCheck run key,
      isSlashableAttestationData one.indexed.data two.indexed.data = true) ∨
    ∃ c : HeaderCheck run key, ProposerConflict c.slashing := by
  obtain ⟨x, y, step, member, evidence⟩ := evidence
  cases step with
  | slot _ => exact evidence.elim
  | block engine signed due applied =>
    rcases evidence with ⟨slashing, included, v, found, rfl⟩ |
      ⟨slashing, included, i, named, v, found, rfl⟩
    · obtain ⟨c, same, conflict⟩ := Run.headerCheck_of_proposerSlashing member included found
      exact .inr ⟨c, same ▸ conflict⟩
    · obtain ⟨one, two, first, second, conflict⟩ :=
        Run.attestationChecks_of_attesterSlashing member included named found
      exact .inl ⟨one, two, by rw [first, second]; exact conflict⟩

/-- Every accountable key has two conflicting messages, each checked by one of the runs.

Each check is that of an indexed attestation or of a header, and it accepted.

It holds for any signature checks, so it says which checks accepted, not who signed.

It needs more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem verifiedConflict_of_accountable {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a)
    (right : Run config checks x b)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 2 <
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) (key : BLSPubkey)
    (accountable : Accountable shared left right key) :
    VerifiedConflict (shared.append left) (shared.append right) key := by
  -- Evidence in a tail is evidence in the run that the tail ends.
  have lift {z : ForkedBeaconState preset} (tail : Run config checks x z)
      (evidence : tail.SlashingEvidence key) : (shared.append tail).SlashingEvidence key := by
    obtain ⟨u, w, step, member, evidence⟩ := evidence
    exact ⟨u, w, step, (shared.contains_append tail step).mpr (.inr member), evidence⟩
  rcases accountable with ⟨d₁, d₂, first, second, conflict⟩ | evidence | evidence
  · have verified {data : AttestationData}
        (accepted : AcceptedEither (shared.append left) (shared.append right) key data) :
        VerifiedEither (shared.append left) (shared.append right) key data :=
      accepted.imp (Run.attestationCheck_of_accepted lookahead)
        (Run.attestationCheck_of_accepted lookahead)
    exact .inl ⟨d₁, d₂, verified first, verified second, conflict⟩
  · rcases checked_of_slashingEvidence (lift left evidence) with
      ⟨one, two, conflict⟩ | ⟨c, conflict⟩
    · exact .inl ⟨_, _, .inl ⟨one, rfl⟩, .inl ⟨two, rfl⟩, conflict⟩
    · exact .inr (.inl ⟨c, conflict⟩)
  · rcases checked_of_slashingEvidence (lift right evidence) with
      ⟨one, two, conflict⟩ | ⟨c, conflict⟩
    · exact .inl ⟨_, _, .inr ⟨one, rfl⟩, .inr ⟨two, rfl⟩, conflict⟩
    · exact .inr (.inr ⟨c, conflict⟩)

end EthLib.Consensus.DirectSafety
