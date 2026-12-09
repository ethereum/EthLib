module

public import EthLib.Consensus.Proofs.Transition.LookaheadActive

/-!
# Proofs: lookahead proposer activity across the PQ upgrade

The upgrade to PQ keeps the Heze lookahead, and exits each unregistered validator by the fork epoch.

Along a run, an inactive entry's epoch is at most the minimum seed lookahead past the fork epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- At PQ, an epoch at most the minimum seed lookahead after the fork epoch is carried over. -/
private def PqCarried (config : Config) (fork : Fork) (epoch : Epoch) : Prop :=
  Fork.pq ≤ fork ∧ epoch.toNat ≤ config.PQ_FORK_EPOCH.toNat + preset.MIN_SEED_LOOKAHEAD.toNat

/-- Each lookahead entry is active in its epoch, or that epoch is carried over at PQ. -/
private abbrev LookaheadCarried (config : Config) (s : BeaconState preset fork) : Prop :=
  LookaheadActiveOr (PqCarried (preset := preset) config fork) s

/-- At PQ in the fork epoch, every lookahead entry lies inside the carried-over window. -/
private theorem lookaheadCarried_of_pq_epoch {s : BeaconState preset fork} (pq : Fork.pq ≤ fork)
    (atFork : getCurrentEpoch s = config.PQ_FORK_EPOCH) : LookaheadCarried config s := by
  intro fulu k inside e he
  refine .inr ⟨pq, ?_⟩
  have q : k / preset.SLOTS_PER_EPOCH.toNat < preset.MIN_SEED_LOOKAHEAD.toNat + 1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside)
  rw [he, atFork]
  omega

/-- Upgrades that cross into PQ finish in the PQ fork epoch. -/
private theorem crossing_pq_epoch {forked after : ForkedBeaconState preset}
    (early : forked.fork < .pq) (late : Fork.pq ≤ after.fork)
    (ok : processUpgrades config checks forked = .ok after) :
    getCurrentEpoch after.state = config.PQ_FORK_EPOCH := by
  have ends := processUpgrades_induction_due (config := config) (checks := checks)
    (property := fun u => u.fork < .pq ∨ getCurrentEpoch u.state = config.PQ_FORK_EPOCH)
    (fun {pre post} due _ stepOk => by
      by_cases reached : Fork.pq ≤ post.val.fork
      · exact .inr
          ((congrArg (computeEpochAtSlot preset) (upgradeFrame_upgradeNext stepOk).slot).trans
          (upgradeNext_epoch_of_pq due stepOk reached))
      · exact .inl (Nat.lt_of_not_le reached))
    (.inl early) ok
  rcases ends with before | atFork
  · exact absurd late (Nat.not_le_of_lt before)
  · exact atFork

/-- Along a run from genesis, the carried-over lookahead invariant holds. -/
private theorem lookaheadCarried_of_run
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x) : LookaheadCarried config x.state := by
  induction run with
  | nil =>
    intro hfulu
    exact (Nat.not_le_of_lt genesis.before (Nat.le_trans (by decide) hfulu)).elim
  | @snoc m y pre step ih =>
    by_cases early : y.fork < .pq
    · intro hfulu k' inside' e' he'
      exact .inl (Run.lookaheadActive covers genesis (.snoc pre step) early hfulu k' inside' e' he')
    · have late : Fork.pq ≤ y.fork := Nat.le_of_not_lt early
      cases step with
      | slot ok =>
        obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
        by_cases before : m.fork < .pq
        · exact lookaheadCarried_of_pq_epoch late
            (crossing_pq_epoch (forked := ⟨m.fork, advanced⟩) before late upgraded)
        · have stays := processUpgrades_induction (config := config) (checks := checks)
            (forked := ⟨m.fork, advanced⟩)
            (property := fun u => LookaheadCarried config u.state ∧ Fork.pq ≤ u.fork)
            (fun held stepOk => absurd (fork_lt_pq_of_upgradeNext stepOk) (Nat.not_lt_of_le held.2))
            ⟨LookaheadActiveOr.advanceSlot covers ih advancedOk, Nat.le_of_not_lt before⟩ upgraded
          exact stays.1
      | block engine signed due ok =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        exact LookaheadActiveOr.processBlock covers ih blockRun.processedOk

/-- Along a run from genesis, each lookahead proposer is active in its epoch.

At PQ, an epoch up to the minimum seed lookahead after the fork epoch is excepted. -/
theorem Run.lookaheadActive_or_pq_carried
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x)
    (fulu : Fork.fusaka ≤ x.fork) (k : Nat)
    (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)
    (epoch : Epoch)
    (he : epoch.toNat = (getCurrentEpoch x.state).toNat + k / preset.SLOTS_PER_EPOCH.toNat) :
    isActiveAt x.state epoch ((x.state.proposerLookahead fulu)[k]'inside).toNat = true ∨
      (Fork.pq ≤ x.fork ∧
        epoch.toNat ≤ config.PQ_FORK_EPOCH.toNat + preset.MIN_SEED_LOOKAHEAD.toNat) :=
  lookaheadCarried_of_run covers genesis run fulu k inside epoch he

/-- Past the carried-over PQ window, the lookahead activity invariant holds again. -/
theorem Run.lookaheadActive_of_pq_past_window
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x)
    (past : config.PQ_FORK_EPOCH.toNat + preset.MIN_SEED_LOOKAHEAD.toNat <
      (getCurrentEpoch x.state).toNat) :
    LookaheadActive x.state := by
  intro fulu k inside e he
  rcases Run.lookaheadActive_or_pq_carried covers genesis run fulu k inside e he with
    active | ⟨-, stale⟩
  · exact active
  · generalize k / preset.SLOTS_PER_EPOCH.toNat = d at he
    omega

/-- At the PQ upgrade, a lookahead proposer with no accepted PQ registration is inactive.

That holds in every epoch from the upgrade on, so in the epoch of its slot. -/
theorem upgradeToPq_lookahead_inactive_of_unregistered
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post)
    (k : Nat) (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)
    {epoch : Epoch} (late : getCurrentEpoch pre ≤ epoch)
    (unnamed : ∀ registration ∈ getValidatorPqRegistrations pre,
      registration.validatorIndex ≠ (pre.proposerLookahead (by decide))[k]'inside) :
    isActiveAt post epoch ((post.proposerLookahead (by decide))[k]'inside).toNat = false := by
  have look : post.proposerLookahead (by decide) = pre.proposerLookahead (by decide) := by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp ok
    rfl
  rw [upgradeToPq_isActiveAt ok, look]
  have notBefore : decide (epoch < getCurrentEpoch pre) = false :=
    decide_eq_false (UInt64.not_lt.mpr late)
  have none : (getValidatorPqRegistrations pre).any
      (·.validatorIndex == ((pre.proposerLookahead (by decide))[k]'inside).toNat.toUInt64) =
      false := by
    rw [Array.any_eq_false']
    intro registration member same
    exact unnamed registration member (by simpa using same)
  rw [notBefore, none]
  simp

end EthLib.Consensus
