module

public import EthLib.Consensus.Proofs.Transition.LookaheadActivePq
import EthLib.Consensus.Proofs.AggregationCommittee
import EthLib.Consensus.Proofs.AggregationWindowContracts
import EthLib.Consensus.Proofs.PayloadTimeliness
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: activity of payload timeliness and aggregation committees across PQ

Along a run, each member of a payload timeliness committee for a current or later slot is active.

The PQ upgrade keeps the Heze payload committees, which can seat validators it makes inactive.

So epochs at most the minimum seed lookahead past the PQ fork epoch are excepted.

From PQ, each member of an aggregation committee for a current or later slot is active.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## Drawn members are active -/

/-- Each member of a computed payload timeliness committee is active at the epoch of its slot. -/
theorem isActiveAt_of_computePtc {state : BeaconState preset fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset fork}
    (computed : computePtc config state slot = .ok committee)
    {member : ValidatorIndex} (mem : member ∈ committee.toList) :
    isActiveAt state (computeEpochAtSlot preset slot) member.toNat = true := by
  obtain ⟨members, found, sub⟩ := mem_of_computePtc computed
  obtain ⟨_, _, _, cut, seated⟩ := (mem_slotCommitteeMembers found).mp (sub member mem)
  exact isActiveAt_of_getBeaconCommittee cut seated

/-- Each member of a computed aggregation committee is active at the epoch of its slot. -/
theorem isActiveAt_of_computeAggregationCommittees {state : BeaconState preset fork}
    {slot : Slot} {committees : AggregationCommittees}
    (computed : computeAggregationCommittees config state slot = .ok committees)
    {aggregators : AggregationCommittee} (listed : aggregators ∈ committees.data)
    {member : ValidatorIndex} (mem : member ∈ aggregators.data) :
    isActiveAt state (computeEpochAtSlot preset slot) member.toNat = true := by
  obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp listed
  obtain ⟨_, cut, sub⟩ := mem_getBeaconCommittee_of_computeAggregationCommittees computed lt
  exact isActiveAt_of_getBeaconCommittee cut (sub member mem)

/-! ## An invariant shared by both windows -/

/-- Each seat from the current epoch on is active in its position's epoch, or that epoch is excused.

Position `p` is `p / SLOTS_PER_EPOCH - 1` epochs after the current epoch. -/
private def WindowActiveOr (excused : Epoch → Prop) (s : BeaconState preset fork)
    (seated : (p : Nat) →
      p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat →
      ValidatorIndex → Prop) : Prop :=
  ∀ (p : Nat) (inside : p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
    preset.SLOTS_PER_EPOCH.toNat ≤ p → ∀ epoch : Epoch,
      epoch.toNat + 1 = (getCurrentEpoch s).toNat + p / preset.SLOTS_PER_EPOCH.toNat →
      ∀ member, seated p inside member → isActiveAt s epoch member.toNat = true ∨ excused epoch

/-- A window position's epoch, shifted by at most one, is no later than the fixed epoch. -/
private theorem window_le_fixed
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {s : BeaconState preset fork} {p : Nat}
    (inside : p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)
    {epoch : Epoch} {shift : Nat}
    (he : epoch.toNat + 1 = (getCurrentEpoch s).toNat + shift + p / preset.SLOTS_PER_EPOCH.toNat)
    (small : shift ≤ 1) : epoch ≤ activityFixedEpoch s := by
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
  have q : p / preset.SLOTS_PER_EPOCH.toNat < preset.MIN_SEED_LOOKAHEAD.toNat + 2 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside)
  have := epoch.toNat_lt
  generalize p / preset.SLOTS_PER_EPOCH.toNat = d at he q
  omega

/-- A state of the same epoch and activity, with fewer seats, keeps the invariant. -/
private theorem WindowActiveOr.keep {excused : Epoch → Prop}
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {s t : BeaconState preset fork} {seated seated'}
    (h : WindowActiveOr excused s seated) (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (fewer : ∀ p inside member, seated' p inside member → seated p inside member)
    (kept : ActiveKept (activityFixedEpoch s) s t) : WindowActiveOr excused t seated' := by
  intro p inside after e he member mem
  rw [epoch] at he
  rw [kept e (window_le_fixed covers inside (shift := 0) (by omega) (Nat.zero_le _))]
  exact h p inside after e he member (fewer p inside member mem)

/-- One epoch on, seats kept from one epoch later and active new seats keep the invariant. -/
private theorem WindowActiveOr.shift {excused : Epoch → Prop}
    -- The largest seed lookahead is at least the smallest plus one.
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {s t : BeaconState preset fork} {seated seated'}
    -- The invariant holds at `s`.
    (h : WindowActiveOr excused s seated)
    -- The state `t` is one epoch on.
    (next : (getCurrentEpoch t).toNat = (getCurrentEpoch s).toNat + 1)
    -- The step keeps activity up to the fixed epoch.
    (kept : ActiveKept (activityFixedEpoch s) s t)
    -- Each seat before the last epoch was the seat one epoch later.
    (shifted : ∀ p inside (later : p + preset.SLOTS_PER_EPOCH.toNat <
        (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) member,
      seated' p inside member → seated (p + preset.SLOTS_PER_EPOCH.toNat) later member)
    -- Each seat of the last epoch is active in that epoch.
    (fresh : ∀ p inside, (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat ≤
        p + preset.SLOTS_PER_EPOCH.toNat → ∀ epoch : Epoch,
      epoch.toNat = (getCurrentEpoch s).toNat + p / preset.SLOTS_PER_EPOCH.toNat →
      ∀ member, seated' p inside member → isActiveAt t epoch member.toNat = true) :
    -- The invariant holds at `t`.
    WindowActiveOr excused t seated' := by
  intro p inside after e he member mem
  rw [next] at he
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
  by_cases later : p + preset.SLOTS_PER_EPOCH.toNat <
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat
  · rw [kept e (window_le_fixed covers inside (shift := 1) (by omega) (Nat.le_refl _))]
    exact h _ later (by omega) e (by rw [Nat.add_div_right _ positive]; omega) member
      (shifted p inside later member mem)
  · exact .inl (fresh p inside (by omega) e (by omega) member mem)

/-- A seat of the last epoch drawn at the epoch after the lookahead lies in that epoch. -/
private theorem fresh_epoch {s : BeaconState preset fork} {nextEpoch : Epoch}
    -- The new epoch is the one after the lookahead of `s`.
    (nextNat : nextEpoch.toNat =
      (getCurrentEpoch s).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) {p : Nat}
    -- The position is inside the window,
    (inside : p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)
    -- in its last epoch.
    (last : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat ≤
      p + preset.SLOTS_PER_EPOCH.toNat) {slot : Slot}
    -- The slot of that position in the new epoch.
    (slotOk : committeeWindowSlot preset nextEpoch (p + preset.SLOTS_PER_EPOCH.toNat -
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) = .ok slot)
    -- The epoch of the position, counted from `s`.
    {e : Epoch} (he : e.toNat = (getCurrentEpoch s).toNat + p / preset.SLOTS_PER_EPOCH.toNat) :
    -- It is the epoch of the slot.
    e = computeEpochAtSlot preset slot := by
  have whole : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat =
      (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat +
        preset.SLOTS_PER_EPOCH.toNat := Nat.succ_mul _ _
  have top : p / preset.SLOTS_PER_EPOCH.toNat = preset.MIN_SEED_LOOKAHEAD.toNat + 1 :=
    Nat.div_eq_of_lt_le (by omega) inside
  rw [computeEpochAtSlot_committeeWindowSlot (by omega) slotOk]
  exact UInt64.toNat_inj.mp (by omega)

/-- A seat that an upgrade draws at its own state lies in its position's epoch. -/
private theorem drawn_epoch {s : BeaconState preset fork} {p : Nat} {slot : Slot}
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (after : preset.SLOTS_PER_EPOCH.toNat ≤ p)
    (slotOk : committeeWindowSlot preset (getCurrentEpoch s) (p - preset.SLOTS_PER_EPOCH.toNat) =
      .ok slot) {e : Epoch}
    (he : e.toNat + 1 = (getCurrentEpoch s).toNat + p / preset.SLOTS_PER_EPOCH.toNat) :
    e = computeEpochAtSlot preset slot := by
  rw [computeEpochAtSlot_committeeWindowSlot_eq_add positive slotOk]
  have shifted : (p - preset.SLOTS_PER_EPOCH.toNat) / preset.SLOTS_PER_EPOCH.toNat =
      p / preset.SLOTS_PER_EPOCH.toNat - 1 := by
    have := Nat.sub_mul_div p preset.SLOTS_PER_EPOCH.toNat 1
    rwa [Nat.mul_one] at this
  apply UInt64.toNat_inj.mp
  have := e.toNat_lt
  rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat', shifted]
  have q : 1 ≤ p / preset.SLOTS_PER_EPOCH.toNat := (Nat.le_div_iff_mul_le positive).mpr (by omega)
  omega

/-- The window position of a current or later slot lies in the slot's epoch, past the first. -/
private theorem window_position {out : AccessorError} {s : BeaconState preset fork} {slot : Slot}
    {pos : UInt64} (ok : committeeWindowPosition out s slot = .ok pos)
    (current : getCurrentEpoch s ≤ computeEpochAtSlot preset slot)
    (inside : pos.toNat < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) :
    preset.SLOTS_PER_EPOCH.toNat ≤ pos.toNat ∧ (computeEpochAtSlot preset slot).toNat + 1 =
      (getCurrentEpoch s).toNat + pos.toNat / preset.SLOTS_PER_EPOCH.toNat := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
  have currentNat := UInt64.le_iff_toNat_le.mp current
  rcases committeeWindowPosition_eq_ok_iff.mp ok with ⟨previous, -⟩ | ⟨-, -, -, -, posNat⟩
  · omega
  · rw [posNat, Nat.add_comm _ (slot.toNat % _), Nat.add_mul_div_right _ _ positive,
      Nat.div_eq_of_lt (Nat.mod_lt _ positive)]
    exact ⟨by rw [Nat.succ_mul]; omega, by omega⟩

/-! ## Payload timeliness committees -/

/-- Each payload committee seat from the current epoch on is active, or its epoch is PQ-carried. -/
private def PtcCarried (config : Config) (s : BeaconState preset fork) : Prop :=
  ∀ gloas : Fork.glamsterdam ≤ fork, WindowActiveOr (PqCarried (preset := preset) config fork) s
    fun p inside member => member ∈ ((s.ptcWindow gloas)[p]'inside).toList

/-- A slot keeps the payload invariant. -/
private theorem PtcCarried.advanceSlot
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {s after : BeaconState preset fork} (h : PtcCarried config s)
    (ok : Consensus.advanceSlot config checks s = .ok after) : PtcCarried config after := by
  have kept := activeKept_advanceSlot ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  intro gloas
  rcases processEpochIfLastSlot_cases epochedOk with ⟨boundary, epochOk⟩ | ⟨inner, same⟩
  · -- The epoch moves the window, and draws its last epoch from the registry it ends with.
    obtain ⟨m, moved, mSlot, mWindow, move, -, movedWindow, validators⟩ :=
      processEpoch_ptcWindow_cut gloas epochOk
    obtain ⟨keptEntries, nextEpoch, nextNat, fresh⟩ := processPtcWindow_spec move
    have curM : (getCurrentEpoch m).toNat = (getCurrentEpoch s).toNat := by
      simp only [getCurrentEpoch_toNat, mSlot]
    refine (h gloas).shift covers (by
        simp only [getCurrentEpoch_toNat]
        exact nextSlot_epoch_of_boundary run.next_toNat boundary) kept
      (fun p inside later member mem => ?_) (fun p inside last e he member mem => ?_)
    · rw [congrFun movedWindow gloas, keptEntries p later, congrFun mWindow gloas] at mem
      exact mem
    · rw [congrFun movedWindow gloas] at mem
      obtain ⟨slot, slotOk, computed⟩ := fresh p inside last
      obtain rfl :=
        fresh_epoch (s := m) (e := e) nextNat inside last slotOk (by rw [curM]; exact he)
      rw [ActiveKept.of_validators (show run.result.validators.data = m.validators.data from
        congrArg (·.data) validators) _ _ (UInt64.le_refl _)]
      exact isActiveAt_of_computePtc computed mem
  · -- Inside an epoch the slot keeps the epoch, the window and the registry.
    rw [AdvanceSlotRun.result, same]
    refine (h gloas).keep covers (UInt64.toNat_inj.mp ?_) (fun _ _ _ mem => mem)
      (ActiveKept.of_validators rfl _)
    simp only [getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_inside run.next_toNat inner

/-- The upgrade to Gloas starts the payload invariant: it draws the window at its own state. -/
private theorem PtcCarried.upgradeToGloas {pre : BeaconState preset .fusaka}
    {post : BeaconState preset .glamsterdam}
    (ok : Consensus.upgradeToGloas config checks pre = .ok post) : PtcCarried config post := by
  unfold Consensus.upgradeToGloas at ok
  obtain ⟨root, -, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨window, initialized, onboarded⟩ := bind_ok_iff.mp rest
  obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
  rw [liftAccessor_ok, initializePtcWindow_eq] at initialized
  obtain ⟨committees, mapped, rfl⟩ := map_ok_iff.mp initialized
  intro gloas p inside after e he member mem
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
  have entry := vector_mapM_ok_getElem mapped p inside
  simp only [Vector.getElem_range, Nat.not_lt.mpr after, ↓reduceIte, bind_ok_iff] at entry
  obtain ⟨slot, slotOk, computed⟩ := entry
  obtain rfl := drawn_epoch positive after slotOk he
  exact .inl (isActiveAt_of_computePtc computed mem)

/-- An upgrade to a fork before PQ keeps the payload invariant; the upgrade to Gloas starts it. -/
private theorem PtcCarried.upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (h : PtcCarried config pre.state)
    (ok : Consensus.upgradeNext config checks pre = .ok post)
    (beforePq : post.val.fork < .pq) : PtcCarried config post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case glamsterdam =>
    -- The upgrade to Heze keeps the state.
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    intro gloas p inside after e he member mem
    rcases h (by decide : Fork.glamsterdam ≤ Fork.glamsterdam) p inside after e he member mem with
      active | ⟨bad, -⟩
    · exact .inl active
    · exact absurd bad (by dsimp only; decide)
  case fusaka =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    exact PtcCarried.upgradeToGloas upgraded
  case hegota =>
    obtain ⟨_, -, rfl⟩ := ok
    exact absurd beforePq (Nat.lt_irrefl _)
  all_goals
    obtain ⟨_, -, rfl⟩ := ok
    exact fun gloas => absurd gloas (by dsimp only; decide)

/-- At PQ in the fork epoch, every seat of the window from the current epoch on is carried over. -/
private theorem ptcCarried_of_pq_epoch {s : BeaconState preset fork} (pq : Fork.pq ≤ fork)
    (atFork : getCurrentEpoch s = config.PQ_FORK_EPOCH) : PtcCarried config s := by
  intro gloas p inside after e he member mem
  refine .inr ⟨pq, ?_⟩
  have q : p / preset.SLOTS_PER_EPOCH.toNat < preset.MIN_SEED_LOOKAHEAD.toNat + 2 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside)
  rw [atFork] at he
  omega

/-- Along a run from genesis, every state meets the payload invariant. -/
private theorem ptcCarried_of_run
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x) : PtcCarried config x.state := by
  induction run with
  | nil => exact fun gloas => absurd (genesis.phase0 ▸ gloas) (by decide)
  | @snoc m y pre step ih =>
    cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      have adv := ih.advanceSlot covers advancedOk
      by_cases early : y.fork < .pq
      · exact processUpgrades_induction_within (config := config) (checks := checks)
          (forked := ⟨m.fork, advanced⟩) (property := fun u => PtcCarried config u.state)
          (fun held stepOk later => held.upgradeNext stepOk later) adv upgraded (.inl early)
      · have late : Fork.pq ≤ y.fork := Nat.le_of_not_lt early
        by_cases before : m.fork < .pq
        · -- The slot that crosses into PQ ends in the fork epoch.
          exact ptcCarried_of_pq_epoch late
            (crossing_pq_epoch (forked := ⟨m.fork, advanced⟩) before late upgraded)
        · -- From PQ there is no upgrade.
          have stays := processUpgrades_induction (config := config) (checks := checks)
            (forked := ⟨m.fork, advanced⟩)
            (property := fun u => PtcCarried config u.state ∧ Fork.pq ≤ u.fork)
            (fun held stepOk => absurd (fork_lt_pq_of_upgradeNext stepOk) (Nat.not_lt_of_le held.2))
            ⟨adv, Nat.le_of_not_lt before⟩ upgraded
          exact stays.1
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have processed := blockRun.processedOk
      exact fun gloas => (ih gloas).keep covers
        (by simp only [getCurrentEpoch, (frame_processBlock processed).slot])
        (fun _ _ _ mem => by rwa [processBlock_ptcWindow processed] at mem)
        (activeKept_processBlock processed)

/-! ## Aggregation committees -/

/-- From PQ, each aggregation committee member from the current epoch on is active. -/
private def AggregationActive (s : BeaconState preset fork) : Prop :=
  ∀ pq : Fork.pq ≤ fork, WindowActiveOr (fun _ => False) s fun p inside member =>
    ∃ aggregators ∈ ((s.aggregationCommitteeWindow pq)[p]'inside).data, member ∈ aggregators.data

/-- A slot keeps the aggregation invariant. -/
private theorem AggregationActive.advanceSlot
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {s after : BeaconState preset fork} (h : AggregationActive s)
    (ok : Consensus.advanceSlot config checks s = .ok after) : AggregationActive after := by
  have kept := activeKept_advanceSlot ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  intro pq
  rcases processEpochIfLastSlot_cases epochedOk with ⟨boundary, epochOk⟩ | ⟨inner, same⟩
  · -- The epoch moves the window, and draws its last epoch from the registry it ends with.
    obtain ⟨m, moved, mSlot, mWindow, move, -, movedWindow, validators⟩ :=
      processEpoch_aggregationWindow_cut pq epochOk
    simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at move
    obtain ⟨window, shifted, rfl⟩ := move
    obtain ⟨keptEntries, nextEpoch, nextNat, fresh⟩ := shiftAggregationCommitteeWindow_spec shifted
    have curM : (getCurrentEpoch m).toNat = (getCurrentEpoch s).toNat := by
      simp only [getCurrentEpoch_toNat, mSlot]
    refine (h pq).shift covers (by
        simp only [getCurrentEpoch_toNat]
        exact nextSlot_epoch_of_boundary run.next_toNat boundary) kept
      (fun p inside later member mem => ?_) (fun p inside last e he member mem => ?_)
    · rw [congrFun movedWindow pq] at mem
      simp only at mem
      rw [keptEntries p later, congrFun mWindow pq] at mem
      exact mem
    · rw [congrFun movedWindow pq] at mem
      obtain ⟨aggregators, listed, seated⟩ := mem
      obtain ⟨slot, slotOk, computed⟩ := fresh p inside last
      obtain rfl :=
        fresh_epoch (s := m) (e := e) nextNat inside last slotOk (by rw [curM]; exact he)
      rw [ActiveKept.of_validators (show run.result.validators.data = m.validators.data from
        congrArg (·.data) validators) _ _ (UInt64.le_refl _)]
      exact isActiveAt_of_computeAggregationCommittees computed listed seated
  · rw [AdvanceSlotRun.result, same]
    refine (h pq).keep covers (UInt64.toNat_inj.mp ?_) (fun _ _ _ mem => mem)
      (ActiveKept.of_validators rfl _)
    simp only [getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_inside run.next_toNat inner

/-- Every upgrade ends in the aggregation invariant: the upgrade to PQ draws the window. -/
private theorem AggregationActive.upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : Consensus.upgradeNext config checks pre = .ok post) :
    AggregationActive post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case hegota =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨validators, payments, withdrawals, ptcWindow, window, -, -, -, -, initialized, rfl⟩ :=
      upgradeToPq_ok_iff.mp upgraded
    obtain ⟨-, -, rooted, rootedOk, rfl⟩ :=
      initializeAggregationCommitteeWindow_eq_ok_iff_entries.mp initialized
    rw [initializeCommitteeWindow_eq _ _ _ _ _ (computeAggregationCommittees config
      (upgradePqFields config state validators payments withdrawals ptcWindow))
      (fun _ => rfl)] at rootedOk
    obtain ⟨entries, mapped, rfl⟩ := map_ok_iff.mp rootedOk
    intro pq p inside after e he member ⟨aggregators, listed, seated⟩
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
      Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
    have entry := vector_mapM_ok_getElem mapped p inside
    simp only [Vector.getElem_range, Nat.not_lt.mpr after, ↓reduceIte, bind_ok_iff] at entry
    obtain ⟨slot, slotOk, computed⟩ := entry
    obtain rfl := drawn_epoch positive after slotOk he
    exact .inl (isActiveAt_of_computeAggregationCommittees computed listed seated)
  all_goals
    obtain ⟨_, -, rfl⟩ := ok
    exact fun pq => absurd pq (by dsimp only; decide)

/-- Along a run from genesis, every state meets the aggregation invariant. -/
private theorem aggregationActive_of_run
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x) : AggregationActive x.state := by
  induction run with
  | nil => exact fun pq => absurd (genesis.phase0 ▸ pq) (by decide)
  | @snoc m y pre step ih =>
    cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      exact processUpgrades_induction (config := config) (checks := checks)
        (forked := ⟨m.fork, advanced⟩) (property := fun u => AggregationActive u.state)
        (fun _ stepOk => AggregationActive.upgradeNext stepOk) (ih.advanceSlot covers advancedOk)
        upgraded
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have processed := blockRun.processedOk
      exact fun pq => (ih pq).keep covers
        (by simp only [getCurrentEpoch, (frame_processBlock processed).slot])
        (fun _ _ _ mem => by rwa [processBlock_aggregationCommitteeWindow processed] at mem)
        (activeKept_processBlock processed)

/-! ## Reading a window -/

/-- A payload committee read for a current or later slot comes from that slot's window position. -/
private theorem getPtc_position {s : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {slot : Slot} {committee : PayloadTimelinessCommittee preset fork}
    -- The payload committee lookup succeeds.
    (ok : getPtc config s gloas slot = .ok committee)
    -- The slot is in the current epoch or a later epoch.
    (current : getCurrentEpoch s ≤ computeEpochAtSlot preset slot) :
    -- Some window position from the current epoch on,
    ∃ (p : Nat)
      (inside : p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
      preset.SLOTS_PER_EPOCH.toNat ≤ p ∧
        -- in the slot's epoch,
        (computeEpochAtSlot preset slot).toNat + 1 =
          (getCurrentEpoch s).toNat + p / preset.SLOTS_PER_EPOCH.toNat ∧
        -- holds that committee.
        committee = (s.ptcWindow gloas)[p]'inside := by
  simp only [getPtc, bind_ok_iff] at ok
  obtain ⟨pos, posOk, found⟩ := ok
  rw [ptcWindowPosition_eq (ptcWindowPosition_sound posOk).1] at posOk
  generalize hc : (s.ptcWindow gloas).elements[pos.toNat]? = c at found
  rcases c with _ | c
  · simp [throw, throwThe, MonadExceptOf.throw] at found
  · simp only [pure, Except.pure, Except.ok.injEq] at found
    subst found
    obtain ⟨inside, rfl⟩ := Vector.getElem?_eq_some_iff.mp hc
    obtain ⟨after, he⟩ := window_position posOk current inside
    exact ⟨pos.toNat, inside, after, he, rfl⟩

/-- An aggregation committee read for a current or later slot comes from the window. -/
private theorem getAggregationCommittee_position {s : BeaconState preset fork} {pq : .pq ≤ fork}
    {slot : Slot} {index : CommitteeIndex} {aggregators : AggregationCommittee}
    -- The aggregation committee lookup succeeds.
    (ok : getAggregationCommittee s pq slot index = .ok aggregators)
    -- The slot is in the current epoch or a later epoch.
    (current : getCurrentEpoch s ≤ computeEpochAtSlot preset slot) :
    -- Some window position from the current epoch on,
    ∃ (p : Nat)
      (inside : p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat),
      preset.SLOTS_PER_EPOCH.toNat ≤ p ∧
        -- in the slot's epoch,
        (computeEpochAtSlot preset slot).toNat + 1 =
          (getCurrentEpoch s).toNat + p / preset.SLOTS_PER_EPOCH.toNat ∧
        -- holds that committee.
        aggregators ∈ ((s.aggregationCommitteeWindow pq)[p]'inside).data := by
  obtain ⟨pos, posOk, committees, found, entry⟩ := (getAggregationCommittee_eq_ok_iff pq).mp ok
  obtain ⟨inside, rfl⟩ := Vector.getElem?_eq_some_iff.mp found
  obtain ⟨after, he⟩ := window_position posOk current inside
  exact ⟨pos.toNat, inside, after, he, Array.mem_of_getElem? entry⟩

/-! ## Results -/

/-- Along a run, a payload committee member is active, or its epoch is carried over at PQ. -/
theorem Run.getPtc_isActiveAt_or_pq_carried {g x : ForkedBeaconState preset}
    -- The largest seed lookahead is at least the smallest plus one.
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The run starts at a genesis state.
    (genesis : Genesis config checks g)
    -- The state is reached by a consensus run from that genesis state.
    (run : Run config checks g x)
    -- The reached state is at Gloas or a later fork.
    (gloas : Fork.glamsterdam ≤ x.fork)
    -- The queried slot is in the current epoch or a later epoch.
    {slot : Slot} (current : getCurrentEpoch x.state ≤ computeEpochAtSlot preset slot)
    {committee : PayloadTimelinessCommittee preset x.fork}
    -- The payload timeliness committee is read from the state window.
    (ok : getPtc config x.state gloas slot = .ok committee)
    -- The validator holds a seat in the returned committee.
    {member : ValidatorIndex} (mem : member ∈ committee.toList) :
    -- The validator is active in the slot's epoch,
    isActiveAt x.state (computeEpochAtSlot preset slot) member.toNat = true ∨
      -- or the state is from PQ and the epoch is at most the minimum seed lookahead past the fork.
      (Fork.pq ≤ x.fork ∧ (computeEpochAtSlot preset slot).toNat ≤
        config.PQ_FORK_EPOCH.toNat + preset.MIN_SEED_LOOKAHEAD.toNat) := by
  obtain ⟨p, inside, after, he, rfl⟩ := getPtc_position ok current
  exact ptcCarried_of_run covers genesis run gloas p inside after _ he member mem

/-- Outside the epochs carried over at PQ, a payload committee member is active. -/
theorem Run.getPtc_isActiveAt_of_not_pq_carried {g x : ForkedBeaconState preset}
    -- The largest seed lookahead is at least the smallest plus one.
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The run starts at a genesis state.
    (genesis : Genesis config checks g)
    -- The state is reached by a consensus run from that genesis state.
    (run : Run config checks g x)
    -- The reached state is at Gloas or a later fork.
    (gloas : Fork.glamsterdam ≤ x.fork)
    -- The queried slot is in the current epoch or a later epoch.
    {slot : Slot} (current : getCurrentEpoch x.state ≤ computeEpochAtSlot preset slot)
    -- The state is before PQ, or the epoch is past the minimum seed lookahead after the fork epoch.
    (outside : x.fork < .pq ∨ config.PQ_FORK_EPOCH.toNat + preset.MIN_SEED_LOOKAHEAD.toNat <
      (computeEpochAtSlot preset slot).toNat)
    {committee : PayloadTimelinessCommittee preset x.fork}
    -- The payload timeliness committee is read from the state window.
    (ok : getPtc config x.state gloas slot = .ok committee)
    -- The validator holds a seat in the returned committee.
    {member : ValidatorIndex} (mem : member ∈ committee.toList) :
    -- The validator is active in the slot's epoch.
    isActiveAt x.state (computeEpochAtSlot preset slot) member.toNat = true := by
  rcases Run.getPtc_isActiveAt_or_pq_carried covers genesis run gloas current ok mem with
    active | ⟨pq, carried⟩
  · exact active
  · rcases outside with early | past
    · exact absurd pq (Nat.not_le_of_lt early)
    · omega

/-- Along a run from PQ, an aggregation committee member of a current or later slot is active. -/
theorem Run.getAggregationCommittee_isActiveAt {g x : ForkedBeaconState preset}
    -- The largest seed lookahead is at least the smallest plus one.
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The run starts at a genesis state.
    (genesis : Genesis config checks g)
    -- The state is reached by a consensus run from that genesis state.
    (run : Run config checks g x)
    -- The reached state is at PQ or a later fork.
    (pq : Fork.pq ≤ x.fork)
    -- The queried slot is in the current epoch or a later epoch.
    {slot : Slot} (current : getCurrentEpoch x.state ≤ computeEpochAtSlot preset slot)
    {index : CommitteeIndex} {aggregators : AggregationCommittee}
    -- The aggregation committee is read from the state window.
    (ok : getAggregationCommittee x.state pq slot index = .ok aggregators)
    -- The validator holds a seat in the returned committee.
    {member : ValidatorIndex} (mem : member ∈ aggregators.data) :
    -- The validator is active in the slot's epoch.
    isActiveAt x.state (computeEpochAtSlot preset slot) member.toNat = true := by
  obtain ⟨p, inside, after, he, held⟩ := getAggregationCommittee_position ok current
  exact (aggregationActive_of_run covers genesis run pq p inside after _ he member
    ⟨aggregators, held, mem⟩).resolve_right id

/-- At the PQ upgrade, an unregistered validator can keep a payload committee seat while inactive.

That is why the epochs carried over at PQ are excepted. -/
theorem upgradeToPq_ptcWindow_inactive_of_unregistered {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq}
    -- The state upgrades from Heze to PQ.
    (ok : upgradeToPq config pre = .ok post)
    -- The position is inside the window of payload timeliness committees.
    {p : Nat} (inside : p < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat)
    -- The seat survives the cut to the PQ committee size.
    {seat : Nat} (seated : seat < (ptcSize preset .pq).toNat)
    -- The validator holds that seat before the upgrade.
    {v : ValidatorIndex} (held : ((pre.ptcWindow (by decide))[p]'inside)[seat]? = some v)
    -- No PQ registration names that validator.
    (unnamed : ∀ registration ∈ getValidatorPqRegistrations pre, registration.validatorIndex ≠ v) :
    -- The validator still holds that seat after the upgrade,
    ((post.ptcWindow (by decide))[p]'inside)[seat]? = some v ∧
      -- and is inactive in every epoch from the upgrade epoch on.
      ∀ epoch : Epoch, getCurrentEpoch pre ≤ epoch → isActiveAt post epoch v.toNat = false := by
  obtain ⟨within, same⟩ := getElem_cutPtcWindow (upgradeToPq_ptcWindow ok) inside seated
  obtain ⟨_, rfl⟩ := Vector.getElem?_eq_some_iff.mp held
  exact ⟨Vector.getElem?_eq_some_iff.mpr ⟨seated, same⟩, fun _ late =>
    upgradeToPq_isActiveAt_eq_false_of_unregistered ok (by simpa using unnamed) late⟩

end EthLib.Consensus
