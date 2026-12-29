module

public import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Credentials
import EthLib.Consensus.Proofs.DirectSafety.ChurnBounds
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
import EthLib.Consensus.Proofs.Transition.RegistryWrites
import EthLib.Consensus.Proofs.Transition.ValidatorStep

/-!
# Proofs: an exited validator keeps its balance once its sync committee seats end

Once its sync seats and delay end, an exited validator loses balance only to own withdrawals.
-/

@[expose] public section

namespace EthLib.Consensus


section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t : BeaconState p f}

/-! ## The sync committees after an exit -/

/-- Each key of a newly drawn committee belongs to a validator active in the next epoch. -/
private theorem drawn {d : .altair ≤ f ∧ f < .pq} (lim : s.RegistryWithinLimit)
    (bd : (getCurrentEpoch s + 1) % p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0)
    (ok : processSyncCommitteeUpdates s d = .ok t) :
    ∀ key ∈ (t.nextSyncCommittee d).value.pubkeys.toList, ∃ (j : ℕ) (w : Validator),
      s.validators.data[j]? = some w ∧ w.pubkey = key ∧
        isActiveAt s (getCurrentEpoch s + 1) j = true := by
  have h := processSyncCommitteeUpdates_next bd ok
  obtain ⟨ix, hi, hk, -⟩ := getNextSyncCommittee_eq_ok_iff.mp h
  have act := mem_getNextSyncCommitteeIndices hi
  intro key m
  obtain ⟨n, hn, e⟩ := List.getElem_of_mem m
  have hn' : n < p.SYNC_COMMITTEE_SIZE.toNat := by simpa using hn
  obtain ⟨w, hw, kw⟩ := hk ⟨n, hn'⟩
  have a := act _ (by simp : ix[(⟨n, hn'⟩ : Fin _)] ∈ ix.toList)
  obtain ⟨u, hu, ac⟩ := (mem_getActiveValidatorIndices
    (state := { s with currentSyncCommittee := fun _ => s.nextSyncCommittee d }) lim).mp a
  have hw := getValidator_eq_ok_iff.mp hw
  cases hw.symm.trans hu
  exact ⟨_, w, hw, by rw [← kw, ← e]; simp, isActiveAt_eq_true_iff.mpr ⟨w, hw, ac⟩⟩

/-- The stages after the draw keep the registry, the slot and the next committee. -/
private theorem after_draw
    (tr : EpochTrace (EpochStage.action c K) (EpochStage.stagesAfter .syncCommittees) s t) :
    t.validators = s.validators ∧ t.slot = s.slot ∧ t.nextSyncCommittee = s.nextSyncCommittee := by
  refine tr.transport (fun a b : BeaconState p f => b.validators = a.validators ∧ b.slot = a.slot ∧
      b.nextSyncCommittee = a.nextSyncCommittee) (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun x y => ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.trans x.2.2⟩) ?_
  intro k mem a b ok
  have edge := EpochStage.action_cases.mp ok
  have mem' : k ∈ [EpochStage.proposerLookahead, .ptcWindow, .aggregationWindow] := mem
  have ne : k ≠ .rewards ∧ k ≠ .registry ∧ k ≠ .slashings ∧ k ≠ .pendingDeposits ∧
      k ≠ .pendingConsolidations ∧ k ≠ .effectiveBalances := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem'
    rcases mem' with rfl | rfl | rfl <;> decide
  have same := edge.records ne
  refine ⟨same.1, same.2.2.2.2, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem'
  rcases mem' with rfl | rfl | rfl <;> simp only [EpochStage.Edge] at edge
  · by_cases l : .fusaka ≤ f <;> simp only [l, ↓reduceDIte] at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · rw [edge]
  · by_cases l : .glamsterdam ≤ f <;> simp only [l, ↓reduceDIte] at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · rw [edge]
  · by_cases l : .pq ≤ f <;> simp only [l, ↓reduceDIte] at edge
    · simp only [processAggregationCommitteeWindow, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, rfl⟩ := edge
      rfl
    · rw [edge]

/-- The carried fields hold the keys of the next committee. -/
private theorem carry_next {g : Fork} (up : f < g) (early : g < .glamsterdam)
    (d : .altair ≤ f ∧ f < .pq) (e : .altair ≤ g ∧ g < .pq) :
    ((carryFields c g s up early).nextSyncCommittee e).value.pubkeys.toList =
      (s.nextSyncCommittee d).value.pubkeys.toList := by
  simp [carryFields, d]

/-- An upgrade before PQ keeps the keys of the next committee. -/
private theorem up_next {pre : ForkedBeaconState p}
    {post : {post : ForkedBeaconState p // pre.fork < post.fork}}
    (ok : upgradeNext c K pre = .ok post) (a : .altair ≤ post.val.fork ∧ post.val.fork < .pq)
    (a' : .altair ≤ pre.fork ∧ pre.fork < .pq) :
    (post.val.state.nextSyncCommittee a).value.pubkeys.toList =
      (pre.state.nextSyncCommittee a').value.pubkeys.toList := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 => exact absurd a'.1 (by change ¬ Fork.altair ≤ Fork.phase0; decide)
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact carry_next (by dsimp; decide) (by dsimp; decide) a' a
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨u, up, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at up
    obtain ⟨_, _, _, _, _, _, _, _, _, queued, compounded⟩ := up
    let R := fun s t : BeaconState p .pectra => t.nextSyncCommittee = s.nextSyncCommittee
    have laws : KeptLaws R := .eq _
    have one := laws.foldlM (fun _ _ _ ok => by
      simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
        Except.ok.injEq] at ok
      obtain ⟨_, _, _, _, _, _, b, balance, _, set, rfl⟩ := ok
      obtain ⟨_, rfl⟩ := setBalance_ok balance
      obtain ⟨_, rfl⟩ := setValidator_ok set
      rfl) queued
    have two := laws.foldlM (fun _ _ _ ok => by
      rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
      · rfl
      · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queueOk
        rfl) compounded
    have both : u.nextSyncCommittee = _ := two.trans one
    change (u.nextSyncCommittee a).value.pubkeys.toList = _
    rw [both]
    exact carry_next (c := c) (g := .pectra)
      (by change Fork.dencun < Fork.pectra; decide) (by decide) a' a
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, up, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at up
    obtain ⟨_, _, rfl⟩ := up
    exact carry_next (c := c) (g := .fusaka) (by change Fork.pectra < Fork.fusaka; decide)
      (by decide) a' a
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, up, rfl⟩ := ok
    simp only [upgradeToGloas, bind_ok_iff] at up
    obtain ⟨_, _, _, _, onboarded⟩ := up
    obtain ⟨⟨_, _, rfl⟩, _⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    rfl
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, up, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp up
    rfl
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, rfl⟩ := ok
    exact absurd a.2 (Nat.lt_irrefl _)
  all_goals simp only [upgradeNext] at ok; cases ok
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t : BeaconState p f}

/-- Each key of the next committee belongs to a validator that is active in the epoch `B`. -/
private def Drawn (B : Epoch) (z : ForkedBeaconState p) : Prop :=
  ∀ d : .altair ≤ z.fork ∧ z.fork < .pq, ∀ key ∈ (z.state.nextSyncCommittee d).value.pubkeys.toList,
    ∃ (j : ℕ) (w : Validator), z.state.validators.data[j]? = some w ∧ w.pubkey = key ∧
      isActiveAt z.state B j = true

/-- A slot that starts a period of sync committees draws the next committee. -/
private theorem slot_draws {u z : ForkedBeaconState p} (ok : advanceSlotAcross c K u = .ok z)
    (altair : .altair ≤ u.fork) (early : z.fork < .pq) (lim : z.state.RegistryWithinLimit)
    (bd : (getCurrentEpoch z.state).toNat % p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = 0)
    (cross : (getCurrentEpoch u.state).toNat < (getCurrentEpoch z.state).toNat) :
    (getCurrentEpoch z.state).toNat = (getCurrentEpoch u.state).toNat + 1 ∧
      Drawn (getCurrentEpoch z.state) z := by
  obtain ⟨adv, slotOk, ups⟩ := bind_ok_iff.mp ok
  have forks : u.fork ≤ z.fork := (ChainStep.slot ok).fork_le
  have d : .altair ≤ u.fork ∧ u.fork < .pq := ⟨altair, Nat.lt_of_le_of_lt forks early⟩
  have epz : getCurrentEpoch z.state = getCurrentEpoch adv := by
    simp only [getCurrentEpoch, processUpgrades_slot ups]
  rw [epz] at bd cross ⊢
  obtain ⟨run, rfl⟩ := advanceSlot_steps slotOk
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have ce : getCurrentEpoch run.cached = getCurrentEpoch u.state := by rw [cachedEq]; rfl
  obtain ⟨last, epochOk⟩ | ⟨inside, -⟩ := processEpochIfLastSlot_cases run.epochedOk
  swap
  · have : (getCurrentEpoch run.result).toNat = (getCurrentEpoch u.state).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_inside run.next_toNat inside
    omega
  have next : (getCurrentEpoch run.result).toNat = (getCurrentEpoch u.state).toNat + 1 := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_boundary run.next_toNat last
  refine ⟨next, ?_⟩
  obtain ⟨mid, mid', early', update, later⟩ := processEpoch_cut .syncCommittees epochOk
  have first : mid.slot = run.cached.slot :=
    early'.transport (fun a b : BeaconState p u.fork => b.slot = a.slot) (fun _ => rfl)
      (fun x y => y.trans x) (fun _ _ _ _ ok => (EpochStage.action_cases.mp ok).slot_eq)
  have edge := EpochStage.action_cases.mp update
  simp only [EpochStage.Edge, d, and_self, ↓reduceDIte] at edge
  have plus : getCurrentEpoch mid + 1 = getCurrentEpoch run.result := by
    apply UInt64.toNat_inj.mp
    have : getCurrentEpoch mid = getCurrentEpoch u.state := by
      rw [← ce]; simp only [getCurrentEpoch, first]
    have bound := (getCurrentEpoch run.result).toNat_lt
    rw [this, next, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have tail := after_draw later
  have kept := (EpochStage.action_cases.mp update).records (by decide)
  have vals : run.result.validators = mid.validators := tail.1.trans kept.1
  -- The upgrades keep the keys, the activity and the size of the registry.
  have size := (ChainStep.slot ok).validators_size_le
  have start : Drawn (getCurrentEpoch run.result) ⟨u.fork, run.result⟩ := by
    intro d' key mem
    have same : run.result.nextSyncCommittee = mid'.nextSyncCommittee := tail.2.2
    change key ∈ (run.result.nextSyncCommittee d').value.pubkeys.toList at mem
    rw [same] at mem
    have limit : mid.RegistryWithinLimit := by
      have := processUpgrades_validators_size ups
      unfold BeaconState.RegistryWithinLimit at lim ⊢
      rw [this] at lim
      change run.result.validators.data.size ≤ _ at lim
      rwa [vals] at lim
    obtain ⟨j, w, hw, hk, ac⟩ := drawn limit (by
      rw [plus]
      apply UInt64.toNat_inj.mp
      simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using bd) edge key mem
    refine ⟨j, w, by change run.result.validators.data[j]? = _; rw [vals]; exact hw, hk, ?_⟩
    rw [← plus]
    unfold isActiveAt at ac ⊢
    change ((run.result.validators.data[j]?.map _).getD false) = true
    rw [vals]; exact ac
  refine (processUpgrades_induction (property := fun q => q.fork < .pq →
    (.altair ≤ q.fork ∧ getCurrentEpoch q.state = getCurrentEpoch run.result ∧
      Drawn (getCurrentEpoch run.result) q))
    (forked := ⟨u.fork, run.result⟩) ?_ (fun _ => ⟨altair, rfl, start⟩) ups early).2.2
  intro pre post ih upOk early
  obtain ⟨a, e, dr⟩ := ih (Nat.lt_trans post.property early)
  have d2 : .altair ≤ pre.fork ∧ pre.fork < .pq := ⟨a, Nat.lt_trans post.property early⟩
  have frame := upgradeFrame_upgradeNext upOk
  refine ⟨Nat.le_trans a (Nat.le_of_lt post.property), ?_, fun d3 key mem => ?_⟩
  · rw [← e]; simp only [getCurrentEpoch, frame.slot]
  · rw [up_next upOk d3 d2] at mem
    obtain ⟨j, w, hw, hk, ac⟩ := dr d2 key mem
    have act := activeKept_upgradeNext upOk early
      (getCurrentEpoch run.result)
      (by rw [← e]; exact getCurrentEpoch_le_activityFixedEpoch _) j
    obtain ⟨w', hw', hk'⟩ :=
      validators_getElem?_of_validatorKeys_prefix (frame.pubkeysPrefix early) hw
    exact ⟨j, w', hw', hk'.trans hk, act.trans ac⟩

/-- A run that enters an epoch `B` that starts a period passes a state in `B` with a fresh draw. -/
private theorem run_draws {u x : ForkedBeaconState p}
    (run : Run c K u x) (altair : .altair ≤ u.fork)
    (early : x.fork < .pq) (lim : x.state.RegistryWithinLimit) {B : ℕ}
    (bd : B % p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = 0)
    (low : (getCurrentEpoch u.state).toNat < B) (high : B ≤ (getCurrentEpoch x.state).toNat) :
    ∃ z, Nonempty (Run c K z x) ∧ .altair ≤ z.fork ∧ (getCurrentEpoch z.state).toNat = B ∧
      Drawn (getCurrentEpoch z.state) z := by
  induction run with
  | nil => omega
  | @snoc m l pre step ih =>
    have forks := step.chainStep.fork_le
    have limit : m.state.RegistryWithinLimit :=
      Nat.le_trans step.chainStep.validators_size_le lim
    by_cases h : B ≤ (getCurrentEpoch m.state).toNat
    · obtain ⟨z, ⟨r⟩, rest⟩ := ih (Nat.lt_of_le_of_lt forks early) limit h
      exact ⟨z, ⟨r.snoc step⟩, rest⟩
    have a : .altair ≤ m.fork := Nat.le_trans altair (fork_le_of_chainSteps pre.chainSteps)
    cases step with
    | @block _ b _ engine signed due ok =>
      obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
      have : getCurrentEpoch br.result = getCurrentEpoch b := by
        simp only [getCurrentEpoch, (frame_processBlock br.processedOk).slot]
      have high : B ≤ (getCurrentEpoch br.result).toNat := high
      rw [this] at high
      exact absurd high h
    | slot ok =>
      have one : (getCurrentEpoch l.state).toNat ≤ (getCurrentEpoch m.state).toNat + 1 := by
        obtain ⟨adv, slotOk, ups⟩ := bind_ok_iff.mp ok
        have : getCurrentEpoch l.state = getCurrentEpoch adv := by
          simp only [getCurrentEpoch, processUpgrades_slot ups]
        rw [this, getCurrentEpoch_toNat, getCurrentEpoch_toNat, advanceSlot_slot slotOk]
        rw [Nat.succ_div]
        by_cases h : p.SLOTS_PER_EPOCH.toNat ∣ m.state.slot.toNat + 1 <;> simp [h]
      have e : (getCurrentEpoch l.state).toNat = B := by omega
      exact ⟨l, ⟨.nil⟩, Nat.le_trans a forks, e,
        (slot_draws ok a early lim (by rw [e]; exact bd) (by omega)).2⟩
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t : BeaconState p f}

/-- A run from genesis past Altair passes a state of the Altair fork epoch, at Altair or later. -/
private theorem altair_state {g x : ForkedBeaconState p}
    (run : Run c K g x) (start : g.fork < .altair)
    (altair : .altair ≤ x.fork) :
    ∃ u, Nonempty (Run c K u x) ∧ .altair ≤ u.fork ∧
      getCurrentEpoch u.state = c.ALTAIR_FORK_EPOCH := by
  induction run with
  | nil => exact absurd altair (Nat.not_le_of_lt start)
  | @snoc m l pre step ih =>
    by_cases h : .altair ≤ m.fork
    · obtain ⟨u, ⟨r⟩, rest⟩ := ih h
      exact ⟨u, ⟨r.snoc step⟩, rest⟩
    refine ⟨l, ⟨.nil⟩, altair, ?_⟩
    cases step with
    | block engine signed due ok => exact absurd altair h
    | slot ok =>
      obtain ⟨adv, slotOk, ups⟩ := bind_ok_iff.mp ok
      have := processUpgrades_induction_due (forked := ⟨m.fork, adv⟩)
        (property := fun q => .altair ≤ q.fork → getCurrentEpoch q.state = c.ALTAIR_FORK_EPOCH)
        (fun {pre post} due ih upOk _ => by
          have slot := (upgradeFrame_upgradeNext upOk).slot
          have epoch : getCurrentEpoch post.val.state = getCurrentEpoch pre.state := by
            simp only [getCurrentEpoch, slot]
          rw [epoch]
          by_cases a : .altair ≤ pre.fork
          · exact ih a
          obtain ⟨fork, state⟩ := pre
          cases fork
          case phase0 =>
            simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
              beq_iff_eq] at due
            exact due.2
          all_goals first
            | exact absurd (by dsimp only; decide) a
            | (simp only [upgradeNext] at upOk; cases upOk))
        (fun a => absurd a h) ups
      exact this altair

/-- After its exit and one whole period, a validator holds no seat in the sync committee. -/
private theorem seat {g x : ForkedBeaconState p}
    -- A run from genesis reaches `x`.
    (run : Run c K g x) (genesis : Genesis c K g)
    -- The fork is between Altair and PQ, and the registry stays within limit.
    (d : .altair ≤ x.fork ∧ x.fork < .pq) (lim : x.state.RegistryWithinLimit)
    -- A sync committee period has at least one epoch.
    (period : p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0)
    -- The validator sits at index `i`.
    {i : ℕ} {v : Validator} (at_i : x.state.validators.data[i]? = some v)
    -- Period `n` starts after Altair.
    {n : ℕ} (after : c.ALTAIR_FORK_EPOCH.toNat < n * p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
    -- The validator exited by the start of period `n`.
    (out : v.exitEpoch.toNat ≤ n * p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
    -- Period `n` has finished by `x`.
    (late : (n + 1) * p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat ≤ (getCurrentEpoch x.state).toNat) :
    -- The validator has no seat in the current sync committee.
    v.pubkey ∉ (x.state.currentSyncCommittee d).value.pubkeys.toList := by
  obtain ⟨u, ⟨r⟩, ua, ue⟩ := altair_state run genesis.before d.1
  have pos : 0 < p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := Nat.pos_of_ne_zero fun h =>
    period (UInt64.toNat_inj.mp (by rw [h]; rfl))
  have maxed : max 1 p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
    p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := Nat.max_eq_right pos
  -- The period before the current one starts at the epoch `B`.
  generalize hq : (getCurrentEpoch x.state).toNat / p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = q
  have q1 : n + 1 ≤ q := by rw [← hq]; exact (Nat.le_div_iff_mul_le pos).mpr late
  have q2 : q * p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat ≤ (getCurrentEpoch x.state).toNat := by
    rw [← hq]; exact Nat.div_mul_le_self ..
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have nk :=
    Nat.mul_le_mul_right p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat (Nat.le_of_succ_le_succ q1)
  obtain ⟨z, ⟨tail⟩, za, ze, dr⟩ := run_draws r ua d.2 lim
    (B := k * p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) (Nat.mul_mod_left ..)
    (by rw [ue]; omega)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) q2)
  have zf : z.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) d.2
  rw [tail.currentSyncCommittee_eq_nextSyncCommittee_of_next_period period
    (by rw [maxed, hq, ze, Nat.mul_div_cancel _ pos]) d.1 za d.2]
  intro mem
  obtain ⟨j, w, hw, hk, ac⟩ := dr ⟨za, zf⟩ _ mem
  have un : PqUncrossed z.fork x.fork := .inl d.2
  have ij := DirectSafety.index_eq_of_validatorKeys_prefix
    (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps un).1
    (run.pubkeysDistinct genesis d.2) hw at_i hk
  subst ij
  have act := activeKept_of_chainSteps tail.chainSteps un _
    (getCurrentEpoch_le_activityFixedEpoch _) j
  rw [ac] at act
  obtain ⟨v', hv, av⟩ := isActiveAt_eq_true_iff.mp act
  cases at_i.symm.trans hv
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at av
  have := UInt64.lt_iff_toNat_lt.mp av.2
  omega
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t u : BeaconState p f}

/-- An unslashed validator whose exit is past and whose balance is withdrawable at the epoch `E`. -/
private structure Out (E : Epoch) (v : Validator) : Prop where
  clean : v.slashed = false
  exited : v.exitEpoch < E
  free : v.withdrawableEpoch ≤ E

private theorem Out.far {E : Epoch} {v : Validator} (o : Out E v) :
    v.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  intro h
  have := UInt64.lt_iff_toNat_lt.mp o.exited
  have e := E.toNat_lt
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  rw [h] at this; omega

/-- No pending consolidation takes the balance of the validator `i`. -/
private def NoSrc (i : ℕ) (s : BeaconState p f) : Prop :=
  ∀ e : .pectra ≤ f, ∀ q ∈ (s.pendingConsolidations e).data.toList, q.sourceIndex.toNat ≠ i

/-- What stays of a retired validator: its exit, and an execution address once set. -/
private structure Same (v w : Validator) : Prop where
  clean : w.slashed = false
  exit : w.exitEpoch = v.exitEpoch
  free : w.withdrawableEpoch = v.withdrawableEpoch
  address : hasExecutionWithdrawalCredential v = true →
    w.withdrawalCredentials = v.withdrawalCredentials

/-- A step inside a slot that leaves the validator `i` alone, or credits it, once it is out. -/
private structure Stay (i : ℕ) (s t : BeaconState p f) : Prop where
  slot : t.slot = s.slot
  next : t.nextWithdrawalIndex = s.nextWithdrawalIndex
  go : ∀ v, s.validators.data[i]? = some v → Out (getCurrentEpoch s) v → NoSrc i s →
    (∃ w, t.validators.data[i]? = some w ∧ Same v w) ∧ NoSrc i t ∧
      actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i

private theorem Same.refl {v : Validator} (h : v.slashed = false) : Same v v :=
  ⟨h, rfl, rfl, fun _ => rfl⟩

private theorem Same.trans {a b d : Validator} (x : Same a b) (y : Same b d) : Same a d where
  clean := y.clean
  exit := y.exit.trans x.exit
  free := y.free.trans x.free
  address h := by
    have e := x.address h
    rw [y.address (by
      simpa only [hasExecutionWithdrawalCredential, hasEth1WithdrawalCredential,
        hasCompoundingWithdrawalCredential, e] using h), e]

private theorem Same.out {E E' : Epoch} {v w : Validator}
    (x : Same v w) (o : Out E v) (h : E ≤ E') :
    Out E' w :=
  ⟨x.clean, x.exit ▸ UInt64.lt_of_lt_of_le o.exited h, x.free ▸ UInt64.le_trans o.free h⟩

private theorem Stay.refl {i : ℕ} (s : BeaconState p f) : Stay i s s :=
  ⟨rfl, rfl, fun v h o q => ⟨⟨v, h, .refl o.clean⟩, q, Nat.le_refl _⟩⟩

private theorem Stay.trans {i : ℕ} (x : Stay i s t) (y : Stay i t u) : Stay i s u where
  slot := y.slot.trans x.slot
  next := y.next.trans x.next
  go v h o q := by
    obtain ⟨⟨w, hw, a⟩, q', b⟩ := x.go v h o q
    have e : getCurrentEpoch s ≤ getCurrentEpoch t := by
      simp only [getCurrentEpoch, x.slot]; exact UInt64.le_refl _
    obtain ⟨⟨z, hz, a'⟩, q'', b'⟩ := y.go w hw (a.out o e) q'
    exact ⟨⟨z, hz, a.trans a'⟩, q'', Nat.le_trans b b'⟩

/-- A step that keeps the record of validator `i` and its balance from below once exited. -/
private structure Hold (i : ℕ) (s t : BeaconState p f) : Prop where
  slot : t.slot = s.slot
  next : t.nextWithdrawalIndex = s.nextWithdrawalIndex
  go : ∀ v, s.validators.data[i]? = some v → Out (getCurrentEpoch s) v →
    t.validators.data[i]? = some v ∧ actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i

private theorem Hold.refl {i : ℕ} (s : BeaconState p f) : Hold i s s :=
  ⟨rfl, rfl, fun _ h _ => ⟨h, Nat.le_refl _⟩⟩

private theorem Hold.trans {i : ℕ} (x : Hold i s t) (y : Hold i t u) : Hold i s u where
  slot := y.slot.trans x.slot
  next := y.next.trans x.next
  go v h o := by
    obtain ⟨hw, b⟩ := x.go v h o
    have e : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, x.slot]
    obtain ⟨hz, b'⟩ := y.go v hw (e ▸ o)
    exact ⟨hz, Nat.le_trans b b'⟩

private theorem Hold.stay {i : ℕ} (x : Hold i s t) (queue : NoSrc i s → NoSrc i t) : Stay i s t :=
  ⟨x.slot, x.next, fun v h o q =>
    have ⟨a, d⟩ := x.go v h o
    ⟨⟨v, a, .refl o.clean⟩, queue q, d⟩⟩

private theorem NoSrc.same {i : ℕ} (h : SamePendingQueue s t) (q : NoSrc i s) : NoSrc i t := by
  unfold SamePendingQueue at h; unfold NoSrc; rw [h]; exact q

private theorem writes_kept (h : WritesRegistry s t) :
    t.slot = s.slot ∧ t.nextWithdrawalIndex = s.nextWithdrawalIndex :=
  h.keeps (R := fun s t => t.slot = s.slot ∧ t.nextWithdrawalIndex = s.nextWithdrawalIndex)
    fun _ _ => ⟨rfl, rfl⟩

private theorem bal_eq {i : ℕ} (h : t.balances = s.balances) :
    actualBalanceAt ⟨f, t⟩ i = actualBalanceAt ⟨f, s⟩ i := by
  simp only [actualBalanceAt, h]

private theorem set_ne {j : ValidatorIndex} {i : ℕ} {v : Validator} (h : s.setValidator j v = .ok t)
    (ne : j.toNat ≠ i) : t.validators.data[i]? = s.validators.data[i]? := by
  obtain ⟨_, rfl⟩ := setValidator_ok h
  simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    ne]

private theorem set_bal {j : ValidatorIndex} {v : Validator} (h : s.setValidator j v = .ok t) :
    t.balances = s.balances := by
  obtain ⟨_, rfl⟩ := setValidator_ok h; rfl

/-- Starting an exit leaves a validator alone that has an exit, and keeps the balances. -/
private theorem exit_kept {i : ℕ} {j : ValidatorIndex} {v : Validator}
    (h : s.validators.data[i]? = some v) (far : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : initiateValidatorExit c s j = .ok t) :
    t.validators.data[i]? = some v ∧ t.balances = s.balances := by
  obtain ⟨w, found, ⟨_, rfl⟩ | ⟨unset, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · exact ⟨h, rfl⟩
  · have same := exitQueue_validators_removed queue
    have ne : j.toNat ≠ i := by
      rintro rfl
      exact far (Option.some.inj (h.symm.trans (getValidator_eq_ok_iff.mp found)) ▸ unset)
    exact ⟨by rw [set_ne set ne, same.1, h], (set_bal set).trans same.2⟩

/-- Slashing a slashable validator leaves a retired one alone. -/
private theorem hold_slash {i : ℕ} {j : ValidatorIndex} {w : Validator}
    (found : getValidator s j = .ok w)
    (able : isSlashableValidator w (getCurrentEpoch s) = true)
    (ok : slashValidator c s j = .ok t) : Hold i s t := by
  have k := writes_kept (writesRegistry_slashValidator ok)
  refine ⟨k.1, k.2, fun v h o => ⟨?_, ?_⟩⟩
  all_goals
    have ne : j.toNat ≠ i := by
      rintro rfl
      cases Option.some.inj (h.symm.trans (getValidator_eq_ok_iff.mp found))
      simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at able
      exact UInt64.lt_irrefl _ (UInt64.lt_of_lt_of_le able.2 o.free)
    obtain ⟨r, rfl⟩ := slashValidator_ok ok
    have x := exit_kept h o.far r.exitedOk
  · rw [r.validators_result, increaseBalance_validators r.whistleblowerPaidOk,
      increaseBalance_validators r.raisedOk, decreaseBalance_validators r.loweredOk]
    exact (set_ne r.markedOk ne).trans x.1
  · rw [bal_eq r.balances_result, actualBalanceAt_increaseBalance r.whistleblowerPaidOk,
      actualBalanceAt_increaseBalance r.raisedOk, actualBalanceAt_decreaseBalance r.loweredOk]
    simp only [ne, Nat.sub_zero, ↓reduceIte]
    have e : actualBalanceAt ⟨f, { r.marked with slashings := r.slashings }⟩ i =
        actualBalanceAt ⟨f, s⟩ i := bal_eq ((set_bal r.markedOk).trans x.2)
    rw [e]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

private theorem fold_hold {i : ℕ} {α ε : Type}
    {step : BeaconState p f → α → Except ε (BeaconState p f)}
    {l : List α} (each : ∀ a x b, step a x = .ok b → Hold i a b) (ok : l.foldlM step s = .ok t) :
    Hold i s t :=
  foldlM_ok_rel (Hold i) .refl .trans each ok

private theorem fold_stay {i : ℕ} {α ε : Type}
    {step : BeaconState p f → α → Except ε (BeaconState p f)}
    {l : List α} (each : ∀ a x b, step a x = .ok b → Stay i a b) (ok : l.foldlM step s = .ok t) :
    Stay i s t :=
  foldlM_ok_rel (Stay i) .refl .trans each ok

private theorem stay_proposer {i : ℕ} {x : ProposerSlashing f}
    (ok : processProposerSlashing c K s x = .ok t) : Stay i s t := by
  have ⟨r, _⟩ := processProposerSlashing_steps ok
  exact (hold_slash r.proposerOk r.slashable (slashValidator_of_processProposerSlashing ok)).stay
    (.same (.proposer ok))

private theorem stay_attester {i : ℕ} {x : AttesterSlashing p f}
    (ok : processAttesterSlashing c K s x = .ok t) : Stay i s t :=
  (foldlM_slashIfSlashable_rel (Hold i) .refl .trans (fun o n h => hold_slash o n h)
    (foldlM_slashIfSlashable_of_processAttesterSlashing ok)).stay (.same (.attester ok))

private theorem hold_exit {i : ℕ} {j : ValidatorIndex} (ok : initiateValidatorExit c s j = .ok t) :
    Hold i s t := by
  have k := writes_kept (writesRegistry_initiateValidatorExit ok)
  exact ⟨k.1, k.2, fun v h o =>
    have x := exit_kept h o.far ok
    ⟨x.1, Nat.le_of_eq (bal_eq x.2).symm⟩⟩

private theorem hold_eq {i : ℕ}
    (w : t.slot = s.slot ∧ t.nextWithdrawalIndex = s.nextWithdrawalIndex)
    (v : t.validators = s.validators) (b : t.balances = s.balances) : Hold i s t :=
  ⟨w.1, w.2, fun _ h _ => ⟨by rw [v]; exact h, Nat.le_of_eq (bal_eq b).symm⟩⟩

/-- An attestation writes flags and pays the proposer. -/
private theorem stay_attestation {i : ℕ} (e : .pectra ≤ f) {n : Slot} {x : Attestation p f}
    (ok : processAttestation c K s n x = .ok t) : Stay i s t := by
  refine Hold.stay ?_ (.same (.attestation e ok))
  have a : .altair ≤ f := Nat.le_trans (by decide) e
  rw [processAttestation_of_altair a] at ok
  obtain ⟨r, rfl⟩ := processAttestationAltair_steps ok
  rw [r.result_writes]
  have paid := r.raisedOk
  rw [setEpochParticipation_eq] at paid
  have w := writes_kept (writesRegistry_increaseBalance paid)
  refine ⟨w.1, w.2, fun v h _ => ⟨?_, ?_⟩⟩
  · exact (congrArg (·.data[i]?) (increaseBalance_validators paid)).trans h
  · exact Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq (actualBalanceAt_increaseBalance paid i).symm)

/-- From Electra a deposit is queued, and at most adds a record at the end. -/
private theorem stay_deposit {i : ℕ} (e : .pectra ≤ f) {b : f < .hegota} {x : Deposit}
    (ok : processDeposit c K b s x = .ok t) : Stay i s t := by
  have w := writes_kept (writesRegistry_processDeposit ok)
  refine Hold.stay ⟨w.1, w.2, fun v h _ => ?_⟩ (.same (.deposit e ok))
  obtain ⟨-, -, n, -, ap⟩ := processDeposit_ok ok
  have new {m : BeaconState p f}
      (added : addValidatorToRegistry { s with eth1DepositIndex := fun _ => n } x.data.pubkey
        x.data.withdrawalCredentials 0 = .ok m) :
      m.validators.data[i]? = some v ∧ actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, m⟩ i := by
    have l : i < s.validators.data.size := (Array.getElem?_eq_some_iff.mp h).1
    obtain ⟨-, q, -⟩ := addValidatorToRegistry_kept (Nat.le_trans (by decide) e) added
      (index := i) l
    refine ⟨?_, Nat.le_of_eq ?_⟩
    · simpa [addValidatorToRegistry_validators_eq_push added, Array.getElem?_push,
        Nat.ne_of_lt l] using h
    · simp only [actualBalanceAt, q]
  rcases applyDeposit_cases ap with rfl | ⟨_, m, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨no, -⟩
  · exact ⟨h, Nat.le_refl _⟩
  · exact ⟨h, Nat.le_refl _⟩
  · have k := new added
    exact k
  · exact absurd e (Nat.not_le_of_lt no)

private theorem stay_voluntary {i : ℕ} {x : SignedVoluntaryExit}
    (ok : processVoluntaryExit c K s x = .ok t) : Stay i s t :=
  (hold_exit (processVoluntaryExit_initiates ok)).stay (.same (.voluntary ok))

/-- A change of BLS credentials gives an address to a validator that has none. -/
private theorem stay_change {i : ℕ} {x : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange c K s x = .ok t) : Stay i s t := by
  have queue : SamePendingQueue s t := .bls ok
  obtain ⟨r, rfl⟩ := processBlsToExecutionChange_ok ok
  have w := writes_kept (writesRegistry_setValidator r.nextOk)
  refine ⟨w.1, w.2, fun v h o q => ⟨?_, .same queue q,
    Nat.le_of_eq (bal_eq (set_bal r.nextOk)).symm⟩⟩
  by_cases ne : x.message.validatorIndex.toNat = i
  · subst ne
    have at_ := getValidator_eq_ok_iff.mp r.validatorOk
    refine ⟨_, getValidator_eq_ok_iff.mp (getValidator_setValidator_self r.nextOk), ?_⟩
    cases Option.some.inj (h.symm.trans at_)
    refine ⟨o.clean, rfl, rfl, fun ex => absurd ex ?_⟩
    have z := r.blsPrefix
    rw [hasExecutionWithdrawalCredential_iff, z]
    decide
  · exact ⟨v, (set_ne r.nextOk ne).trans h, .refl o.clean⟩

private theorem stay_depositRequest {i : ℕ} {e : .pectra ≤ f} {x : DepositRequest}
    (ok : processDepositRequest s e x = .ok t) : Stay i s t :=
  (hold_eq (writes_kept (writesRegistry_processDepositRequest ok))
    (validators_processDepositRequest ok) (balances_processDepositRequest ok)).stay
    (.same (.depositRequest ok))

private theorem stay_withdrawalRequest {i : ℕ} {e : .pectra ≤ f} {x : WithdrawalRequest}
    (ok : processWithdrawalRequest c s e x = .ok t) : Stay i s t := by
  refine Hold.stay ?_ (.same (.withdrawalRequest ok))
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, requested⟩
  · exact .refl _
  · exact hold_exit exited
  · have k := requestPartialWithdrawal_kept requested
    exact hold_eq (writes_kept (writesRegistry_requestPartialWithdrawal requested)) k.1 k.2.1

/-- A consolidation request needs a source with no exit, so it leaves a retired validator alone. -/
private theorem stay_consolidation {i : ℕ} {e : .pectra ≤ f} {x : ConsolidationRequest}
    (ok : processConsolidationRequest c s e x = .ok t) : Stay i s t := by
  have w := writes_kept (writesRegistry_processConsolidationRequest ok)
  rcases consolidationRequest_cases ok with rfl | ⟨j, z, acc, switched⟩ |
    ⟨j, z, k, tz, acc, queued⟩
  · exact .refl _
  · refine Hold.stay ⟨w.1, w.2, fun v h o => ?_⟩ (.same (.compounding switched))
    have ne : j.toNat ≠ i := by
      rintro rfl
      cases Option.some.inj (h.symm.trans acc.found)
      have := acc.valid
      simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true, beq_iff_eq] at this
      exact o.far this.2
    obtain ⟨r, rfl⟩ := switchToCompoundingValidator_steps switched
    refine ⟨by
      rw [queueExcessActiveBalance_validators r.queuedOk]
      exact (set_ne r.switchedOk ne).trans h, Nat.le_of_eq ?_⟩
    have low : r.queued.balances.data[i]? = r.switched.balances.data[i]? := by
      obtain ⟨x, hx⟩ := queueExcessActiveBalance_steps r.queuedOk
      rw [hx, x.balances_result]
      by_cases above : p.MIN_ACTIVATION_BALANCE < x.balance
      · simp only [above, ↓reduceIte]
        obtain ⟨_, h⟩ := setBalance_ok (x.loweredOk above)
        rw [h]
        simp [BeaconState.putBalance, ne]
      · simp only [above, ↓reduceIte]
    simp only [actualBalanceAt, low, set_bal r.switchedOk]
  · refine ⟨w.1, w.2, fun v h o q => ?_⟩
    have ne : j.toNat ≠ i := by
      rintro rfl
      cases Option.some.inj (h.symm.trans acc.sourceAt)
      exact o.far acc.sourceStays
    refine ⟨⟨v, ?_, .refl o.clean⟩, ?_,
      Nat.le_of_eq (bal_eq (queueConsolidation_balances queued)).symm⟩
    · obtain ⟨r, rfl⟩ := queueConsolidation_steps queued
      exact (set_ne r.writtenOk ne).trans h
    · intro e' y m
      obtain ⟨r, rfl⟩ := queueConsolidation_steps queued
      obtain ⟨_, hw⟩ := setValidator_ok r.writtenOk
      have grown : (r.result.pendingConsolidations e').data.toList =
          (s.pendingConsolidations e').data.toList ++ [⟨j, k⟩] := by
        have := appendWithinLimit_data r.pendingOk
        have same : r.written.pendingConsolidations = s.pendingConsolidations := by rw [hw]; rfl
        rw [same] at this
        exact (congrArg Array.toList this).trans (by simp)
      rw [grown, List.mem_append, List.mem_singleton] at m
      rcases m with m | rfl
      · exact q e' y m
      · exact ne
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t u : BeaconState p f}

/-- The withdrawal goes to the address of the validator that it names, in the state `s`. -/
private def Home (s : BeaconState p f) (w : Withdrawal) : Prop :=
  ∃ v, getValidator s w.validatorIndex = .ok v ∧ hasWithdrawalAddress f v = true ∧
    w.address = credentialAddress v.withdrawalCredentials

private theorem home_push {l l' : Array Withdrawal} {n n' : WithdrawalIndex} {j : ValidatorIndex}
    {a : ExecutionAddress} {m : Gwei} (ok : appendWithdrawal l n j a m = .ok (l', n'))
    (held : ∀ w ∈ l.toList, Home s w) {v : Validator} (hv : getValidator s j = .ok v)
    (h : hasWithdrawalAddress f v = true) (e : a = credentialAddress v.withdrawalCredentials) :
    ∀ w ∈ l'.toList, Home s w := by
  simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨_, _, rfl, _⟩ := ok
  intro w m
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at m
  rcases m with m | rfl
  · exact held w m
  · exact ⟨v, hv, h, e⟩

/-- Every withdrawal of the validator sweep goes to the address of its validator. -/
private theorem sweep_home {prior : Array Withdrawal} {E : Epoch} {k lim : ℕ} :
    ∀ (n : ℕ) (l : Array Withdrawal) (w : WithdrawalIndex) (j : ValidatorIndex) (q : ℕ)
      {r : WithdrawalsPart}, (∀ w ∈ l.toList, Home s w) →
      getValidatorsSweepWithdrawals.loop s prior E k lim n l w j q = .ok r →
      ∀ w ∈ r.withdrawals.toList, Home s w
  | 0, _, _, _, _, _, held, ok => by
    simp only [getValidatorsSweepWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok; exact held
  | n + 1, l, w, j, q, r, held, ok => by
    simp only [getValidatorsSweepWithdrawals.loop] at ok
    by_cases stop : lim ≤ prior.size + l.size
    · simp only [stop, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
      subst ok; exact held
    simp only [stop, ↓reduceIte, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨v, hv, b, hb, ok⟩ := ok
    by_cases full : isFullyWithdrawableValidator f v b E = true
    · simp only [full, ↓reduceIte, bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨⟨l', w'⟩, ap, _, _, rest⟩ := ok
      refine sweep_home n _ _ _ _ (home_push ap held hv ?_ rfl) rest
      simp only [isFullyWithdrawableValidator, Bool.and_eq_true] at full
      exact full.1.1
    by_cases part : isPartiallyWithdrawableValidator p f v b = true
    · simp only [full, part, Bool.false_eq_true, ↓reduceIte, bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨⟨l', w'⟩, ap, _, _, rest⟩ := ok
      refine sweep_home n _ _ _ _ (home_push ap held hv ?_ rfl) rest
      simp only [isPartiallyWithdrawableValidator, Bool.and_eq_true] at part
      exact part.1.1
    · simp only [full, part, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        exists_eq_left', Bool.false_eq_true] at ok
      obtain ⟨_, _, rest⟩ := ok
      exact sweep_home n _ _ _ _ held rest

/-- An expected withdrawal of a validator with an exit goes to the address of that validator. -/
private theorem expected_home {capella : .shapella ≤ f} (e : .pectra ≤ f) {x : ExpectedWithdrawals}
    (ok : getExpectedWithdrawals s capella = .ok x) {i : ValidatorIndex} {v : Validator}
    (hv : s.validators.data[i.toNat]? = some v) (far : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (plain : isBuilderIndex i = false) :
    ∀ w ∈ x.withdrawals.toList, w.validatorIndex = i →
      hasExecutionWithdrawalCredential v = true ∧
        w.address = credentialAddress v.withdrawalCredentials := by
  obtain ⟨B, P, S, V, n1, n2, n3, n4, c1, c2, c3, c4, all, -, hB, hB', hP, -, hS, hS', hV⟩ :=
    getExpectedWithdrawals_parts ok
  intro w m same
  have named {b : BuilderIndex} : w.validatorIndex ≠ convertBuilderIndexToValidatorIndex b := by
    intro h
    have := isBuilderIndex_convertBuilderIndexToValidatorIndex b
    rw [← h, same, plain] at this
    cases this
  rw [all] at m
  simp only [Array.toList_append, List.mem_append] at m
  rcases m with ((m | m) | m) | m
  · by_cases g : .glamsterdam ≤ f
    · obtain ⟨_, _, h, _⟩ := getBuilderWithdrawals_pays (hB g) w m
      exact absurd h named
    · rw [(hB' (Nat.lt_of_not_le g)).1] at m; cases m
  · obtain ⟨k, l, rfl⟩ := List.getElem_of_mem m
    obtain ⟨q, -, z, b, -, a, hz, -, el, -⟩ := getPendingPartialWithdrawals_pays (hP e) k l
    simp only [Array.getElem_toList] at same
    rw [← a, same] at hz
    cases Option.some.inj (hv.symm.trans (getValidator_eq_ok_iff.mp hz))
    simp only [isEligibleForPartialWithdrawals, Bool.and_eq_true, beq_iff_eq] at el
    exact absurd el.1.1 far
  · by_cases g : .glamsterdam ≤ f
    · obtain ⟨k, l, rfl⟩ := List.getElem_of_mem m
      obtain ⟨_, _, _, h, -⟩ := getBuildersSweepWithdrawals_pays (hS g) k l
      exact absurd h named
    · rw [(hS' (Nat.lt_of_not_le g)).1] at m; cases m
  · unfold getValidatorsSweepWithdrawals at hV
    simp only [bind_ok_iff, ensure_ok_iff] at hV
    obtain ⟨_, _, hV⟩ := hV
    obtain ⟨z, hz, ex, ad⟩ := sweep_home _ _ _ _ _ (by simp) hV w m
    rw [same] at hz
    cases Option.some.inj (hv.symm.trans (getValidator_eq_ok_iff.mp hz))
    simp only [hasWithdrawalAddress, e, ↓reduceIte] at ex
    exact ⟨ex, ad⟩

/-- The next withdrawal index follows the last withdrawal, and stays when there is none. -/
private theorem index_moves {l : Array Withdrawal} (ok : updateNextWithdrawalIndex s l = .ok t)
    (d : .shapella ≤ f) (run : ∀ k (h : k < l.size),
      l[k].index.toNat = (s.nextWithdrawalIndex d).toNat + k) :
    (t.nextWithdrawalIndex d).toNat = (s.nextWithdrawalIndex d).toNat + l.size := by
  cases h : l.back? with
  | none =>
    simp only [updateNextWithdrawalIndex, h, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp [Array.back?_eq_none_iff.mp h]
  | some w =>
    simp only [updateNextWithdrawalIndex, h, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
      liftArith, mapError_ok_iff, Uint64.addChecked_ok_iff] at ok
    obtain ⟨n, ⟨-, hn⟩, rfl⟩ := ok
    have pos : 0 < l.size := Array.size_pos_iff.mpr fun e => by simp [e] at h
    have := run (l.size - 1) (by omega)
    rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem (by omega)] at h
    rw [Option.some.inj h] at this
    change n.toNat = _
    rw [hn, this]
    simp only [UInt64.toNat_one]; omega

/-- The withdrawal step moves the next withdrawal index past the withdrawals that it applies. -/
private theorem apply_index {d : .shapella ≤ f} {x : ExpectedWithdrawals}
    (hx : getExpectedWithdrawals s d = .ok x) (ok : applyExpectedWithdrawals s d x = .ok t) :
    (t.nextWithdrawalIndex d).toNat = (s.nextWithdrawalIndex d).toNat + x.withdrawals.size := by
  simp only [applyExpectedWithdrawals, bind_ok_iff] at ok
  obtain ⟨a, ha, b, hb, m, hm, z, hz, ok⟩ := ok
  have e1 : a.nextWithdrawalIndex = s.nextWithdrawalIndex := by
    unfold applyWithdrawals at ha
    rw [← Array.foldlM_toList] at ha
    exact foldlM_ok_rel (fun a b : BeaconState p f => b.nextWithdrawalIndex = a.nextWithdrawalIndex)
      (fun _ => rfl) (fun x y => y.trans x)
      (fun _ _ _ h => by rw [applyWithdrawal_eq h]) ha
  have e2 := index_moves hb d (fun k h => by rw [e1]; exact getExpectedWithdrawals_index hx k h)
  have e3 : m.nextWithdrawalIndex = b.nextWithdrawalIndex := by
    by_cases g : .glamsterdam ≤ f
    · simp only [g, ↓reduceDIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hm
      obtain ⟨y, hy, rfl⟩ := hm
      by_cases w : x.withdrawals.size ≤ p.MAX_WITHDRAWALS_PER_PAYLOAD.toNat
      · simp only [updatePayloadExpectedWithdrawals, w, ↓reduceDIte, Except.ok.injEq] at hy
        subst hy; rfl
      · simp only [updatePayloadExpectedWithdrawals, w, ↓reduceDIte, reduceCtorEq] at hy
    · simp only [g, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at hm
      rw [hm]
  have e4 : z.nextWithdrawalIndex = m.nextWithdrawalIndex := by
    by_cases g : .glamsterdam ≤ f
    · have e : .pectra ≤ f := Nat.le_trans (by decide) g
      simp only [g, e, ↓reduceDIte, updateNextWithdrawalBuilderIndex] at hz
      by_cases w : ((updatePendingPartialWithdrawals m e
          x.processedPartialWithdrawalsCount).builders g).data.size = 0
      · simp only [w, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hz
        subst hz; rfl
      · simp only [w, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at hz
        obtain ⟨_, _, rfl⟩ := hz; rfl
    · simp only [g, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at hz
      subst hz
      by_cases e : .pectra ≤ f
      · simp only [e, ↓reduceDIte]; rfl
      · simp only [e, ↓reduceDIte]
  have e5 : t.nextWithdrawalIndex = z.nextWithdrawalIndex := by
    simp only [updateNextWithdrawalValidatorIndex, bind_ok_iff] at ok
    obtain ⟨_, _, ok⟩ := ok
    by_cases w : z.validators.data.size = 0
    · simp only [w, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at ok
      cases ok
    · simp only [w, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
      subst ok; rfl
  rw [e5, e4, e3, e2, e1]
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t u : BeaconState p f}

/-- A step that writes none of the fields that matter here. -/
private theorem stay_eq {i : ℕ}
    (w : t.slot = s.slot ∧ t.nextWithdrawalIndex = s.nextWithdrawalIndex)
    (v : t.validators = s.validators) (b : t.balances = s.balances)
    (q : t.pendingConsolidations = s.pendingConsolidations) : Stay i s t :=
  (hold_eq w v b).stay (.same q)

private theorem stay_exitRequest {i : ℕ} {e : .pq ≤ f} {x : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest c s e x = .ok t) : Stay i s t := by
  refine Hold.stay ?_ (.same (.voluntaryExitRequest ok))
  rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, _, exited⟩
  · exact .refl _
  · exact hold_exit exited

private theorem stay_requests {i : ℕ} {b : BeaconBlockBody p f} {e : .pectra ≤ f ∧ f < .glamsterdam}
    (ok : processExecutionRequests c s b e = .ok t) : Stay i s t :=
  processExecutionRequests_step_of (Stay i) .refl .trans stay_depositRequest
    stay_withdrawalRequest stay_consolidation ok

/-- From Gloas the requests of the parent payload run first, and leave a retired validator alone. -/
private theorem stay_parent {i : ℕ} {g : .glamsterdam ≤ f} {b : BeaconBlockBody p f}
    (ok : processParentExecutionPayload c K s g b = .ok t) : Stay i s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, a, _, _, _, _, x, v, y, r, _, h1, h2, h3, h4, h5, h6, -, h7, -, rfl⟩
  · exact .refl _
  have one : Stay i s a := by
    rw [settleParentPayment_eq h1]
    exact stay_eq ⟨rfl, rfl⟩ rfl rfl rfl
  refine one.trans <| (fold_stay (fun _ _ _ h => stay_depositRequest h) h2).trans <|
    (fold_stay (fun _ _ _ h => stay_withdrawalRequest h) h3).trans <|
    (fold_stay (fun _ _ _ h => stay_consolidation h) h4).trans <|
    (fold_stay (fun _ _ _ h => ?_) h5).trans <| (fold_stay (fun _ _ _ h => ?_) h6).trans <|
    (Stay.trans (t := { x with validatorPqRegistrations := v, builderPqRegistrations := y })
      (stay_eq ⟨rfl, rfl⟩ rfl rfl rfl) <|
    (processParentVoluntaryExits_rel (Stay i) .refl .trans stay_exitRequest h7).trans
      (stay_eq ⟨rfl, rfl⟩ rfl rfl rfl))
  · obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders h
    exact stay_eq ⟨rfl, rfl⟩ rfl rfl rfl
  · obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders h
    exact stay_eq ⟨rfl, rfl⟩ rfl rfl rfl

/-- The operations of a block leave a retired validator alone, or credit it. -/
private theorem stay_operations {i : ℕ} (e : .pectra ≤ f) {b : BeaconBlockBody p f} {n : Slot}
    (ok : processOperations c K s b n = .ok t) : Stay i s t := by
  obtain ⟨_, _, _, h1, h2, h3, h4⟩ := processOperations_folds_of (Stay i) .refl .trans
    (stay_deposit e) stay_voluntary stay_change stay_requests ok
  exact (fold_stay (fun _ _ _ h => stay_proposer h) h1).trans <|
    (fold_stay (fun _ _ _ h => stay_attester h) h2).trans <|
    (fold_stay (fun _ _ _ h => stay_attestation e h) h3).trans h4

/-- The sync aggregate writes balances only. -/
private theorem sync_writes {d : .altair ≤ f ∧ f < .pq} {A : SyncAggregate p}
    (ok : processSyncAggregate c K s d A = .ok t) : t = { s with balances := t.balances } := by
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok; rfl

/-- Without a seat, the sync aggregate takes nothing. -/
private theorem noseat {d : .altair ≤ f ∧ f < .pq} {i : ℕ} {v : Validator} {A : SyncAggregate p}
    (h : s.validators.data[i]? = some v)
    (free : v.pubkey ∉ (s.currentSyncCommittee d).value.pubkeys.toList)
    (ok : processSyncAggregate c K s d A = .ok t) :
    actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i := by
  cases hb : s.balances.data[i]? with
  | none => simp [actualBalanceAt, hb]
  | some b =>
    obtain ⟨r, q, ms, ch, -, -, hm, -, hf⟩ := processSyncAggregate_balance ok
    obtain ⟨b', e, eq⟩ := hf i b hb
    simp only [actualBalanceAt, hb, e, Option.map_some, Option.getD_some, eq]
    have away := signers_elsewhere_of_unseated (bits := A.syncCommitteeBits.bits.toArray) hm h free
    generalize (ms.zip A.syncCommitteeBits.bits.toArray).toList = l at away
    generalize b.toNat = n
    clear eq
    induction l generalizing n with
    | nil => exact Nat.le_refl _
    | cons x l ih =>
      have a := away x (by simp)
      refine Nat.le_trans ?_ (ih (fun m k => away m (by simp [k])) _)
      simp only [a, ite_false]
      by_cases z : x.2 = true
      · simp only [z, ↓reduceIte]
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      · simp [z]

/-- What a block takes from a retired validator with no seat: its expected withdrawals. -/
private theorem block_pays {E : ExecutionEngine p f} {b : BeaconBlock p f}
    -- The fork is between Electra and PQ.
    (e : .pectra ≤ f) (l : f < .pq)
    -- Processing the block takes `s` to `t`.
    (ok : processBlock c K E s b = .ok t)
    -- Index `i` is a validator index, not a builder index.
    {i : ValidatorIndex} (plain : isBuilderIndex i = false)
    -- Validator `v` sits at `i` and is already exited and withdrawable.
    {v : Validator} (hv : s.validators.data[i.toNat]? = some v) (o : Out (getCurrentEpoch s) v)
    -- No pending consolidation names `i` as source.
    (q : NoSrc i.toNat s)
    -- The fork is Capella or later.
    (d : .shapella ≤ f)
    -- The validator has no seat in the closing sync committee.
    (free : ∀ w, t.validators.data[i.toNat]? = some w → Same v w → w.pubkey ∉
      (t.currentSyncCommittee ⟨Nat.le_trans (by decide) e, l⟩).value.pubkeys.toList) :
    -- The validator keeps its record, slot and monotonic withdrawal index.
    ∃ w, t.validators.data[i.toNat]? = some w ∧ Same v w ∧ NoSrc i.toNat t ∧ t.slot = s.slot ∧
      (s.nextWithdrawalIndex d).toNat ≤ (t.nextWithdrawalIndex d).toNat ∧
      -- A block withdrawal list bounds the balance drop and pays its own address.
      ∃ (r : StateBeforeOperationsRun c K E s b) (paid : List Withdrawal),
        actualBalanceAt ⟨f, s⟩ i.toNat ≤
          actualBalanceAt ⟨f, t⟩ i.toNat + (paid.map (·.amount.toNat)).sum ∧
        paid.Pairwise (fun a b => a.index < b.index) ∧
        ∀ x ∈ paid, (s.nextWithdrawalIndex d).toNat ≤ x.index.toNat ∧
          x.index.toNat < (t.nextWithdrawalIndex d).toNat ∧ x.validatorIndex = i ∧
          hasExecutionWithdrawalCredential w = true ∧
          x.address = credentialAddress w.withdrawalCredentials ∧
          (∀ g : .glamsterdam ≤ f, isParentBlockFull r.headed g = true) ∧
          ∃ y, getExpectedWithdrawals r.headed d = .ok y ∧ x ∈ y.withdrawals.toList := by
  obtain ⟨r, rfl⟩ := processBlock_ok ok
  have al : .altair ≤ f ∧ f < .pq := ⟨Nat.le_trans (by decide) e, l⟩
  -- The steps before the withdrawals.
  have pre : Stay i.toNat s r.input.headed := by
    refine Stay.trans (t := r.input.parented) ?_ ?_
    · by_cases g : .glamsterdam ≤ f
      · exact stay_parent (r.input.parentedOk g)
      · rw [r.input.parentedBefore (Nat.lt_of_not_le g)]; exact .refl _
    · obtain ⟨_, _, h⟩ := processBlockHeader_eq r.input.headedOk
      rw [h]; exact stay_eq ⟨rfl, rfl⟩ rfl rfl rfl
  -- The steps between the withdrawals and the sync aggregate.
  have mid : Stay i.toNat r.input.executed r.operated := by
    refine Stay.trans (t := r.input.revealed) ?_ (Stay.trans (t := r.input.voted) ?_ ?_)
    · obtain ⟨_, h⟩ := processRandao_eq r.input.revealedOk
      rw [h]; exact stay_eq ⟨rfl, rfl⟩ rfl rfl rfl
    · by_cases g : f < .hegota
      · obtain ⟨_, _, h⟩ := processEth1Data_eq (r.input.votedOk g)
        rw [← h]; exact stay_eq ⟨rfl, rfl⟩ rfl rfl rfl
      · rw [r.input.votedSkipped (Nat.le_of_not_lt g)]; exact .refl _
    · exact stay_operations e r.operatedOk
  have last := r.syncedOk al
  have kept := BlockLedger.processSyncAggregate_kept last
  have only := sync_writes last
  have same : r.synced.slot = r.operated.slot ∧
      r.synced.nextWithdrawalIndex = r.operated.nextWithdrawalIndex := by
    rw [only]; exact ⟨rfl, rfl⟩
  have sync : ∀ w, r.operated.validators.data[i.toNat]? = some w → Same v w →
      actualBalanceAt ⟨f, r.operated⟩ i.toNat ≤ actualBalanceAt ⟨f, r.synced⟩ i.toNat := by
    intro w hw sm
    have hw' : r.synced.validators.data[i.toNat]? = some w := by rw [kept.1]; exact hw
    exact noseat hw (by rw [← kept.2]; exact free w hw' sm) last
  have queue : NoSrc i.toNat r.operated → NoSrc i.toNat r.synced :=
    .same (show r.synced.pendingConsolidations = r.operated.pendingConsolidations by rw [only])
  -- The withdrawals.
  have be : .bellatrix ≤ f := Nat.le_trans (by decide) e
  have ex := r.input.executedOk be
  have vals := processBlockExecution_validators ex
  have slot : r.input.executed.slot = r.input.headed.slot := (frame_processBlockExecution ex).slot
  obtain ⟨⟨a, ha, sa⟩, qa, ba⟩ := pre.go v hv o q
  have ea : getCurrentEpoch r.input.headed = getCurrentEpoch s := by
    simp only [getCurrentEpoch, pre.slot]
  have oa : Out (getCurrentEpoch r.input.headed) a := ea ▸ sa.out o (UInt64.le_refl _)
  have oa' : Out (getCurrentEpoch r.input.executed) a := by
    have : getCurrentEpoch r.input.executed = getCurrentEpoch r.input.headed := by
      simp only [getCurrentEpoch, slot]
    exact this ▸ oa
  obtain ⟨⟨w, hw, sw⟩, qw, bw⟩ :=
    mid.go a (by rw [vals]; exact ha) oa' (.same (.blockExecution ex) qa)
  refine ⟨w, by rw [kept.1]; exact hw, sa.trans sw, queue qw,
    same.1.trans (mid.slot.trans (slot.trans pre.slot)), ?_⟩
  have by' := sync w hw (sa.trans sw)
  obtain ⟨x, hx⟩ := processBlockExecution_ok ex
  have n1 : r.synced.nextWithdrawalIndex = x.withdrawn.nextWithdrawalIndex := by
    rw [same.2, mid.next, hx]
  have b1 : actualBalanceAt ⟨f, r.input.executed⟩ i.toNat =
      actualBalanceAt ⟨f, x.withdrawn⟩ i.toNat := by rw [hx]; rfl
  change (s.nextWithdrawalIndex d).toNat ≤ (r.synced.nextWithdrawalIndex d).toNat ∧ _
  rw [n1, ← pre.next]
  have paid := x.withdrawnOk d
  by_cases empty : ∃ g : .glamsterdam ≤ f, isParentBlockFull r.input.headed g = false
  · obtain ⟨g, no⟩ := empty
    have paid : x.withdrawn = r.input.headed := by
      rcases (processWithdrawals_eq_ok_iff_of_le g).mp paid with ⟨-, h⟩ | ⟨yes, -⟩
      · exact h
      · rw [no] at yes; cases yes
    rw [paid] at b1 ⊢
    refine ⟨Nat.le_refl _, r.input, [], ?_, .nil, fun _ m => by cases m⟩
    simp only [List.map_nil, List.sum_nil]
    change _ ≤ actualBalanceAt ⟨f, r.synced⟩ i.toNat + 0
    omega
  have full : ∀ g : .glamsterdam ≤ f, isParentBlockFull r.input.headed g = true := fun g => by
    cases h : isParentBlockFull r.input.headed g
    · exact absurd ⟨g, h⟩ empty
    · rfl
  have ex2 : ∃ y, getExpectedWithdrawals r.input.headed d = .ok y ∧
      applyExpectedWithdrawals r.input.headed d y = .ok x.withdrawn := by
    by_cases g : .glamsterdam ≤ f
    · rcases (processWithdrawals_eq_ok_iff_of_le g).mp paid with ⟨no, -⟩ | ⟨-, y, h, h'⟩
      · rw [full g] at no; cases no
      · exact ⟨y, h, h'⟩
    · obtain ⟨y, h, -, h'⟩ := (processWithdrawals_eq_ok_iff_of_lt (Nat.lt_of_not_le g)).mp paid
      exact ⟨y, h, h'⟩
  obtain ⟨y, hy, ap⟩ := ex2
  have moved := apply_index hy ap
  refine ⟨by omega, r.input, y.withdrawals.toList.filter (·.validatorIndex = i), ?_, ?_, ?_⟩
  · have fell : actualBalanceAt ⟨f, r.input.headed⟩ i.toNat ≤
        actualBalanceAt ⟨f, x.withdrawn⟩ i.toNat + withdrawnFrom y.withdrawals i := by
      cases hb : r.input.headed.balances.data[i.toNat]? with
      | none => simp [actualBalanceAt, hb]
      | some b =>
        rcases processWithdrawals_balance_any_fork paid with ⟨⟨g, no⟩, -⟩ | ⟨y', hy', fall⟩
        · rw [full g] at no; cases no
        cases hy.symm.trans hy'
        have := (fall (.inr plain) hb).2
        simp only [actualBalanceAt, hb, this, Option.map_some, Option.getD_some]
        omega
    change _ ≤ actualBalanceAt ⟨f, r.synced⟩ i.toNat + withdrawnFrom y.withdrawals i
    omega
  · refine List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun k l hk hl kl => ?_)
    simp only [Array.length_toList] at hk hl
    rw [UInt64.lt_iff_toNat_lt, Array.getElem_toList, Array.getElem_toList,
      getExpectedWithdrawals_index hy k hk, getExpectedWithdrawals_index hy l hl]
    omega
  · intro z m
    rw [List.mem_filter, decide_eq_true_eq] at m
    obtain ⟨m, zi⟩ := m
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
    have ix := getExpectedWithdrawals_index hy k (by simpa using hk)
    have home := expected_home e hy ha oa.far plain _ m zi
    rw [← Array.getElem_toList] at ix
    have cr := sw.address home.1
    refine ⟨by omega, by simp only [Array.length_toList] at hk; omega, zi, ?_, ?_, full, y, hy, m⟩
    · simpa only [hasExecutionWithdrawalCredential, hasEth1WithdrawalCredential,
        hasCompoundingWithdrawalCredential, cr] using home.1
    · rw [cr]; exact home.2
end

section
open EthLib EthLib.Base EthLib.Consensus Internal
variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t u : BeaconState p f}

/-- Two states with one next withdrawal index. -/
private def Idx (s t : BeaconState p f) : Prop := t.nextWithdrawalIndex = s.nextWithdrawalIndex

private theorem Idx.writes (h : WritesRegistry s t) : Idx s t := (writes_kept h).2

private theorem idx_laws : EpochFrameBaseLaws (@Idx p f) where
  refl _ := rfl
  trans one two := two.trans one
  setValidatorAt set _ _ _ _ _ := .writes (writesRegistry_setValidatorAt set)
  increaseBalance computed := .writes (writesRegistry_increaseBalance computed)
  decreaseBalance computed := .writes (writesRegistry_decreaseBalance computed)
  initiateValidatorExit computed := .writes (writesRegistry_initiateValidatorExit computed)
  eth1DataVotes _ _ := rfl
  inactivityScores _ _ := rfl
  slashings _ _ := rfl
  historicalRoots _ _ := rfl
  historicalSummaries _ _ := rfl
  participationRecords _ := rfl
  pendingConsolidations _ _ := rfl
  syncCommittees _ _ _ := rfl
  ptcWindow _ _ := rfl
  aggregationWindow _ _ := rfl
  addValidatorToRegistry added _ := .writes (writesRegistry_addValidatorToRegistry added)
  pendingDeposits _ _ _ := rfl

/-- No stage of an epoch moves the next withdrawal index. -/
private theorem edge_idx {k : EpochStage} (e : EpochStage.Edge c K k s t) : Idx s t := by
  have L := idx_laws (p := p) (f := f)
  cases k <;> simp only [EpochStage.Edge] at e
  case justification => rw [processJustificationAndFinalization_eq e]; rfl
  case randaoReset => obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq e; rfl
  case rewards => exact L.processRewardsAndPenalties e
  case registry => exact L.processRegistryUpdates e
  case slashings => exact L.processSlashings e
  case effectiveBalances => exact L.processEffectiveBalanceUpdates e
  case slashingsReset => exact L.processSlashingsReset e
  case payments =>
    by_cases g : .glamsterdam ≤ f
    · simp only [g, ↓reduceDIte] at e; rw [processBuilderPendingPayments_eq e]; rfl
    · simp only [g, ↓reduceDIte] at e; exact e ▸ rfl
  case history =>
    by_cases g : .shapella ≤ f
    · simp only [g, ↓reduceDIte] at e; exact L.processHistoricalSummariesUpdate e
    · simp only [g, ↓reduceDIte] at e; exact L.processHistoricalRootsUpdate e
  case participation =>
    by_cases g : .altair ≤ f
    · simp only [g, ↓reduceDIte] at e; subst e; rfl
    · simp only [g, ↓reduceDIte] at e; exact L.processParticipationRecordUpdates e
  case proposerLookahead =>
    by_cases g : .fusaka ≤ f
    · simp only [g, ↓reduceDIte] at e
      simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at e
      obtain ⟨_, _, _, _, rfl⟩ := e; rfl
    · simp only [g, ↓reduceDIte] at e; exact e ▸ rfl
  all_goals
    first
    | by_cases g : .altair ≤ f
      · simp only [g, ↓reduceDIte] at e; exact L.processInactivityUpdates e
      · simp only [g, ↓reduceDIte] at e; exact e ▸ rfl
    | by_cases g : f < .hegota
      · simp only [g, ↓reduceDIte] at e; exact L.processEth1DataReset e
      · simp only [g, ↓reduceDIte] at e; exact e ▸ rfl
    | by_cases g : .pectra ≤ f
      · simp only [g, ↓reduceDIte] at e
        first | exact L.processPendingDeposits e | exact L.processPendingConsolidations e
      · simp only [g, ↓reduceDIte] at e; exact e ▸ rfl
    | by_cases g : .altair ≤ f ∧ f < .pq
      · simp only [g, and_self, ↓reduceDIte] at e; exact L.processSyncCommitteeUpdates e
      · simp only [g, ↓reduceDIte] at e; exact e ▸ rfl
    | by_cases g : .glamsterdam ≤ f
      · simp only [g, ↓reduceDIte] at e; exact L.processPtcWindow e
      · simp only [g, ↓reduceDIte] at e; exact e ▸ rfl
    | by_cases g : .pq ≤ f
      · simp only [g, ↓reduceDIte] at e; exact L.processAggregationCommitteeWindow e
      · simp only [g, ↓reduceDIte] at e; exact e ▸ rfl

/-- The rewards step leaves a validator alone that was out in the previous epoch, leak or not. -/
private theorem idle (d : .altair ≤ f) {i : ℕ} {v : Validator} {b : Gwei} (ix : s.RegistryIndexable)
    (h : s.validators.data[i]? = some v) (hb : s.balances.data[i]? = some b)
    (out : v.exitEpoch ≤ getPreviousEpoch s) (clean : v.slashed = false)
    (later : getCurrentEpoch s ≠ GENESIS_EPOCH)
    (ok : processRewardsAndPenalties c s = .ok t) : t.balances.data[i]? = some b := by
  obtain ⟨li, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  obtain ⟨F, I, r, hF, hI, e, eq⟩ :=
    processRewardsAndPenalties_balance_unpaid_of_altair d later li hb ok
  have no {g} (k : isEligibleValidator (getPreviousEpoch s) s.validators.data[i] = .ok g) :
      g = false := by
    have : isActiveValidator s.validators.data[i] (getPreviousEpoch s) = false := by
      simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact .inr (UInt64.not_lt.mpr out)
    simp [isEligibleValidator, this, clean, pure, Except.pure] at k; exact k
  have z : ∀ x ∈ F ++ [I], x.1.getD i 0 = 0 ∧ x.2.getD i 0 = 0 := by
    intro x m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨n, -, hn⟩ := mapM_ok_mem hF x m
      obtain ⟨_, _, _, -, -, -, k⟩ :=
        getFlagIndexDeltas_getD (rewards := x.1) (penalties := x.2) ix hn
      obtain ⟨g, kg, a, -⟩ := k i li
      exact a (no kg)
    · cases List.mem_singleton.mp m
      obtain ⟨_, -, k⟩ := getInactivityPenaltyDeltas_getD_of_altair d ix hI
      obtain ⟨g, kg, a, b, -⟩ := k i li
      exact ⟨a, b (.inl (no kg))⟩
  have w : (F ++ [I]).map (fun x => ((x.1.getD i 0).toNat, (x.2.getD i 0).toNat)) =
      (F ++ [I]).map fun _ => (0, 0) :=
    List.map_congr_left fun x m => by rw [(z x m).1, (z x m).2]; rfl
  have up n : ∀ l : List RewardsAndPenalties,
      unpaidPenalty n (l.map fun _ => (0, 0)) = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simpa [unpaidPenalty, applyRewardPenaltyNat] using ih
  dsimp only at eq
  rw [w, up] at eq
  have : r = b := UInt64.toNat_inj.mp (by simpa [Function.comp_def] using eq)
  rw [e, this]

private theorem low_of {i : ℕ} (h : BalanceNotLowered i s t) :
    actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i := by
  cases hb : s.balances.data[i]? with
  | none => simp [actualBalanceAt, hb]
  | some b =>
    obtain ⟨b', h', le⟩ := h b hb
    simpa [actualBalanceAt, hb, h'] using UInt64.le_iff_toNat_le.mp le

/-- No stage of an epoch takes balance from a retired validator that no consolidation names. -/
private theorem edge_low {k : EpochStage} (e : EpochStage.Edge c K k s t) (el : .pectra ≤ f) {i : ℕ}
    {v : Validator} (h : s.validators.data[i]? = some v) (o : Out (getCurrentEpoch s) v)
    (q : NoSrc i s) (ix : s.RegistryIndexable) :
    actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i := by
  have al : .altair ≤ f := Nat.le_trans (by decide) el
  have li := (Array.getElem?_eq_some_iff.mp h).1
  by_cases other : k ≠ .rewards ∧ k ≠ .registry ∧ k ≠ .slashings ∧
      k ≠ .pendingDeposits ∧ k ≠ .pendingConsolidations ∧ k ≠ .effectiveBalances
  · exact Nat.le_of_eq (bal_eq (e.balances_eq other)).symm
  cases k
  case rewards =>
    cases hb : s.balances.data[i]? with
    | none => simp [actualBalanceAt, hb]
    | some b =>
      have ex := UInt64.lt_iff_toNat_lt.mp o.exited
      have ne : getCurrentEpoch s ≠ GENESIS_EPOCH := by
        intro z; rw [z] at ex; exact absurd ex (Nat.not_lt_zero _)
      have prev : v.exitEpoch ≤ getPreviousEpoch s := by
        rw [UInt64.le_iff_toNat_le, getPreviousEpoch_toNat]
        omega
      rw [actualBalanceAt, actualBalanceAt, hb, idle al ix h hb prev o.clean ne e]
  case registry => exact Nat.le_of_eq (bal_eq (processRegistryUpdates_balances e)).symm
  case slashings =>
    obtain ⟨_, _, -, -, -, k⟩ := processSlashings_balances_toNat_of_electra el ix e
    obtain ⟨w, hw, eq⟩ := (k i).1 li
    cases Option.some.inj (h.symm.trans hw)
    have no : ¬ SlashingPenaltyDue p (getCurrentEpoch s) v := by
      intro due
      have := due.1
      rw [o.clean] at this; cases this
    simp only [no, ↓reduceIte, Nat.sub_zero] at eq
    have : (t.balances.data[i]?.map UInt64.toNat).getD 0 =
        (s.balances.data[i]?.map UInt64.toNat).getD 0 := by rw [eq]
    exact Nat.le_of_eq this.symm
  case pendingDeposits =>
    simp only [EpochStage.Edge, el, ↓reduceDIte] at e
    exact low_of (processPendingDeposits_balanceNotLowered e li).2.1
  case pendingConsolidations =>
    simp only [EpochStage.Edge, el, ↓reduceDIte] at e
    exact low_of (processPendingConsolidations_balanceNotLowered e
      (fun x m => q el x (by simpa using m)))
  case effectiveBalances =>
    exact Nat.le_of_eq (bal_eq (processEffectiveBalanceUpdates_balances e)).symm
  all_goals exact absurd ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ other

/-- No stage of an epoch queues a consolidation. -/
private theorem edge_src {k : EpochStage} (e : EpochStage.Edge c K k s t) {i : ℕ} (q : NoSrc i s) :
    NoSrc i t := by
  by_cases other : k = .pendingConsolidations
  · subst other
    intro el x m
    simp only [EpochStage.Edge, el, ↓reduceDIte] at e
    rw [processPendingConsolidations_queue e] at m
    exact q el x ((List.dropWhile_sublist _).mem m)
  · exact .same (e.samePendingQueue other) q
end

section
open EthLib EthLib.Base EthLib.Consensus Internal
variable {p : Preset} {c : Config} {K : SignatureChecks} {f : Fork} {s t u : BeaconState p f}

/-- What a slot keeps of the validator `v` at `i`, across the forks from Electra to Heze. -/
private structure Rest (i : ℕ) (v : Validator) (x y : ForkedBeaconState p) : Prop where
  found : ∃ w, y.state.validators.data[i]? = some w ∧ Same v w
  queue : NoSrc i y.state
  low : actualBalanceAt x i ≤ actualBalanceAt y i
  next : ∀ (d : .shapella ≤ x.fork) (d' : .shapella ≤ y.fork),
    y.state.nextWithdrawalIndex d' = x.state.nextWithdrawalIndex d

/-- An epoch takes nothing from a retired validator, and keeps its record. -/
private theorem rest_epoch (el : .pectra ≤ f) (inv : Invariant s) {i : ℕ} {v : Validator}
    (h : s.validators.data[i]? = some v) (o : Out (getCurrentEpoch s) v) (q : NoSrc i s)
    (ok : processEpoch c K s = .ok t) : Rest i v ⟨f, s⟩ ⟨f, t⟩ := by
  have trace := processEpoch_trace ok
  have whole : NoSrc i s → (∃ w, s.validators.data[i]? = some w ∧ Out (getCurrentEpoch s) w) →
      s.RegistryIndexable → NoSrc i t ∧ (∃ w, t.validators.data[i]? = some w ∧
        Out (getCurrentEpoch t) w) ∧ t.RegistryIndexable ∧
        actualBalanceAt ⟨f, s⟩ i ≤ actualBalanceAt ⟨f, t⟩ i ∧ Idx s t := by
    refine trace.transport (fun a b : BeaconState p f => NoSrc i a →
      (∃ w, a.validators.data[i]? = some w ∧ Out (getCurrentEpoch a) w) →
      a.RegistryIndexable → NoSrc i b ∧ (∃ w, b.validators.data[i]? = some w ∧
        Out (getCurrentEpoch b) w) ∧ b.RegistryIndexable ∧
        actualBalanceAt ⟨f, a⟩ i ≤ actualBalanceAt ⟨f, b⟩ i ∧ Idx a b)
      (fun _ q w r => ⟨q, w, r, Nat.le_refl _, rfl⟩) (fun one two q w r => ?_) ?_
    · obtain ⟨q, w, r, l, n⟩ := one q w r
      obtain ⟨q, w, r, l', n'⟩ := two q w r
      exact ⟨q, w, r, Nat.le_trans l l', n'.trans n⟩
    · intro k _ a b ok q ⟨w, hw, o⟩ r
      have e := EpochStage.action_cases.mp ok
      have cap : CapStep c a b := .epochTrace (.cons ok .nil)
      have ep : getCurrentEpoch b = getCurrentEpoch a := by
        simp only [getCurrentEpoch, e.slot_eq]
      obtain ⟨z, hz, -⟩ := cap.monotone i w hw
      obtain ⟨z1, z2, z3⟩ := cap.retired i w z hw hz (UInt64.le_of_lt o.exited) o.clean o.free
      exact ⟨edge_src e q,
        ⟨z, hz, z1, by rw [z2, ep]; exact o.exited, by rw [z3, ep]; exact o.free⟩,
        e.registryIndexable r, edge_low e el hw o q r, edge_idx e⟩
  obtain ⟨q', -, -, low, idx⟩ := whole q ⟨v, h, o⟩ inv.registryIndexable
  have al : .altair ≤ f := Nat.le_trans (by decide) el
  obtain ⟨w, hw, cr⟩ := processEpochAltair_credentials ((processEpoch_of_altair al).symm.trans ok) h
  obtain ⟨z1, z2, z3⟩ := (CapStep.epochTrace trace).retired i v w h hw
    (UInt64.le_of_lt o.exited) o.clean o.free
  exact ⟨⟨w, hw, z1, z2, z3, fun _ => cr⟩, q', low, fun _ _ => congrFun idx _⟩

/-- An upgrade between Electra and Heze carries the records, balances and withdrawal index. -/
private theorem carry {x : ForkedBeaconState p} {y : {y : ForkedBeaconState p // x.fork < y.fork}}
    (el : .pectra ≤ x.fork) (ok : upgradeNext c K x = .ok y) (l : y.val.fork < .pq) :
    y.val.state.validators.data = x.state.validators.data ∧
      y.val.state.balances.data = x.state.balances.data ∧
      ∀ (d : .shapella ≤ x.fork) (d' : .shapella ≤ y.val.fork),
        y.val.state.nextWithdrawalIndex d' = x.state.nextWithdrawalIndex d := by
  refine ⟨upgradeNext_validators_of_electra el ok l, ?_⟩
  obtain ⟨f, s⟩ := x
  change .pectra ≤ f at el
  cases f
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, up, rfl⟩ := ok
    refine ⟨(upgradeToFulu_spec up).2.1, fun _ _ => ?_⟩
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at up
    obtain ⟨_, _, rfl⟩ := up; rfl
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, up, rfl⟩ := ok
    refine ⟨(upgradeToGloas_spec up).2.1, fun _ _ => ?_⟩
    simp only [upgradeToGloas, bind_ok_iff] at up
    obtain ⟨_, _, _, _, up⟩ := up
    obtain ⟨⟨_, _, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec up
    rfl
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, up, rfl⟩ := ok
    cases up
    exact ⟨rfl, fun _ _ => rfl⟩
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, rfl⟩ := ok
    exact absurd l (Nat.lt_irrefl _)
  case pq => exact absurd (Nat.lt_trans y.2 l) (Nat.lt_irrefl _)
  all_goals first | exact absurd el (by decide) | cases ok

private theorem carry_src {x : ForkedBeaconState p}
    {y : {y : ForkedBeaconState p // x.fork < y.fork}}
    {i : ℕ} (ok : upgradeNext c K x = .ok y) (q : NoSrc i x.state) : NoSrc i y.val.state := by
  refine upgradeNext_pending (fun {f} (s : BeaconState p f) => NoSrc i s) ?_ ?_ ?_ ?_ q ok
  · exact fun _ l e => absurd e (Nat.not_le_of_lt l)
  · intro _ _ h e x m; rw [h e] at m; cases m
  · intro _ _ _ _ a b _ _ _ _ h _ q _ x m; rw [h] at m; exact q a x m
  · intro _ _ _ _ h q _ x m; rw [h] at m; exact q _ x m

/-- One slot, with its epoch transition and its upgrades, takes nothing. -/
private theorem rest_slot {x y : ForkedBeaconState p} (el : .pectra ≤ x.fork) (l : y.fork < .pq)
    (inv : Invariant x.state) {i : ℕ} {v : Validator}
    (h : x.state.validators.data[i]? = some v) (o : Out (getCurrentEpoch x.state) v)
    (q : NoSrc i x.state) (ok : advanceSlotAcross c K x = .ok y) : Rest i v x y := by
  obtain ⟨f, s⟩ := x
  obtain ⟨m, adv, ups⟩ := bind_ok_iff.mp ok
  obtain ⟨r, rfl⟩ := advanceSlot_steps adv
  obtain ⟨w, hw⟩ := processSlot_ok r.cachedOk
  have invc : Invariant r.cached := (frame_processSlot r.cachedOk).invariant inv
  have hc : r.cached.validators.data[i]? = some v := by rw [hw]; exact h
  have oc : Out (getCurrentEpoch r.cached) v := by rw [hw]; exact o
  have qc : NoSrc i r.cached := NoSrc.same (by rw [hw]; exact rfl) q
  have slot : Rest i v ⟨f, s⟩ ⟨f, r.epoched⟩ := by
    have base : Rest i v ⟨f, r.cached⟩ ⟨f, r.epoched⟩ := by
      rcases processEpochIfLastSlot_cases r.epochedOk with ⟨-, k⟩ | ⟨-, k⟩
      · exact rest_epoch el invc hc oc qc k
      · rw [k]; exact ⟨⟨v, hc, .refl o.clean⟩, qc, Nat.le_refl _, fun _ _ => rfl⟩
    refine ⟨base.found, base.queue, Nat.le_trans (Nat.le_of_eq ?_) base.low, fun d d' => ?_⟩
    · rw [hw]; rfl
    · rw [base.next d d']; rw [hw]
  have slot' : Rest i v ⟨f, s⟩ ⟨f, r.result⟩ := ⟨slot.found, slot.queue, slot.low, slot.next⟩
  refine (processUpgrades_induction_within (property := fun z => .pectra ≤ z.fork ∧
    Rest i v ⟨f, s⟩ z) (fun {a b} ⟨e, r⟩ up lt => ⟨Nat.le_trans e (Nat.le_of_lt b.2), ?_⟩)
    (forked := ⟨f, r.result⟩) ⟨el, slot'⟩ ups (.inl l)).2
  obtain ⟨c1, c2, c3⟩ := carry e up lt
  refine ⟨by rw [c1]; exact r.found, carry_src up r.queue, ?_, fun d d' => ?_⟩
  · refine Nat.le_trans r.low (Nat.le_of_eq ?_)
    simp only [actualBalanceAt, c2]
  · rw [c3 (Nat.le_trans (by decide) e) d', r.next d]
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks}

/-- A block of the run that expects the withdrawal. -/
private def Paid {x y : ForkedBeaconState p} (run : Run c K x y) (w : Withdrawal) : Prop :=
  ∃ (f : Fork) (a b : BeaconState p f) (E : ExecutionEngine p f) (B : SignedBeaconBlock p f)
    (due : upgradeDue c ⟨f, a⟩ = false) (ok : applySignedBlock c K E a B true = .ok b)
    (r : StateBeforeOperationsRun c K E a B.message) (d : .shapella ≤ f)
    (e : ExpectedWithdrawals), run.Contains (.block E B due ok) ∧
    (∀ g : .glamsterdam ≤ f, isParentBlockFull r.headed g = true) ∧
    getExpectedWithdrawals r.headed d = .ok e ∧ w ∈ e.withdrawals.toList

private theorem Paid.snoc {x y z : ForkedBeaconState p} {run : Run c K x y} {w : Withdrawal}
    (h : Paid run w) (step : Step c K y z) : Paid (run.snoc step) w := by
  obtain ⟨f, a, b, E, B, due, ok, r, d, e, m, rest⟩ := h
  exact ⟨f, a, b, E, B, due, ok, r, d, e, .earlier m step, rest⟩

private theorem same_home {v w : Validator} (s : Same v w)
    (h : hasExecutionWithdrawalCredential v = true) :
    hasExecutionWithdrawalCredential w = true := by
  simpa only [hasExecutionWithdrawalCredential, hasEth1WithdrawalCredential,
    hasCompoundingWithdrawalCredential, s.address h] using h

/-- The whole run, by induction on its steps. -/
private theorem ledger {g x y : ForkedBeaconState p}
    -- A run from genesis reaches `x`, then continues to `y`.
    (first : Run c K g x) (genesis : Genesis c K g) (run : Run c K x y)
    -- The run stays between Electra and PQ, within the registry limit.
    (el : .pectra ≤ x.fork) (l : y.fork < .pq) (lim : y.state.RegistryWithinLimit)
    -- A sync committee period has at least one epoch.
    (period : p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0)
    -- Index `i` is a validator index, not a builder index.
    {i : ValidatorIndex} (plain : isBuilderIndex i = false) {v : Validator}
    -- Validator `v` sits at index `i` and is unslashed.
    (h : x.state.validators.data[i.toNat]? = some v) (clean : v.slashed = false)
    -- The validator is already withdrawable at `x`.
    (free : v.withdrawableEpoch ≤ getCurrentEpoch x.state)
    -- Period `n` starts after Altair.
    {n : ℕ} (after : c.ALTAIR_FORK_EPOCH.toNat < n * p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
    -- The validator exited by the start of period `n`.
    (out : v.exitEpoch.toNat ≤ n * p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
    -- Period `n` has finished by `x`.
    (late : (n + 1) * p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat ≤ (getCurrentEpoch x.state).toNat)
    -- No pending consolidation names `i` as source at `x`.
    (q : NoSrc i.toNat x.state) :
    -- At `y` the validator keeps its record and a paid withdrawal list bounds any balance drop.
    ∃ w, y.state.validators.data[i.toNat]? = some w ∧ Same v w ∧ NoSrc i.toNat y.state ∧
      .pectra ≤ y.fork ∧ getCurrentEpoch x.state ≤ getCurrentEpoch y.state ∧
      ∃ paid : List Withdrawal,
        actualBalanceAt x i.toNat ≤
          actualBalanceAt y i.toNat + (paid.map (·.amount.toNat)).sum ∧
        paid.Pairwise (fun a b => a.index < b.index) ∧
        ∀ a ∈ paid, (∀ d : .shapella ≤ y.fork,
            a.index.toNat < (y.state.nextWithdrawalIndex d).toNat) ∧
          a.validatorIndex = i ∧ hasExecutionWithdrawalCredential w = true ∧
          a.address = credentialAddress w.withdrawalCredentials ∧ Paid run a := by
  have pos : 0 < p.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat := Nat.pos_of_ne_zero fun h =>
    period (UInt64.toNat_inj.mp (by rw [h]; rfl))
  have o : Out (getCurrentEpoch x.state) v := ⟨clean, by
    rw [UInt64.lt_iff_toNat_lt]
    rw [Nat.succ_mul] at late
    omega, free⟩
  induction run with
  | nil =>
    exact ⟨v, h, .refl clean, q, el, UInt64.le_refl _, [], by simp, .nil, fun _ m => by cases m⟩
  | @snoc m z pre step ih =>
    have forks : m.fork ≤ z.fork := step.chainStep.fork_le
    obtain ⟨w, hw, sw, qw, em, ep, paid, low, rise, each⟩ := ih (Nat.lt_of_le_of_lt forks l)
      (Nat.le_trans step.chainStep.validators_size_le lim)
    have om : Out (getCurrentEpoch m.state) w := sw.out o ep
    have ep' : getCurrentEpoch m.state ≤ getCurrentEpoch z.state := step.chainStep.currentEpoch_le
    cases step with
    | slot ok =>
      have r := rest_slot em l (Run.invariant genesis.invariant (first.append pre)) hw om qw ok
      obtain ⟨u, hu, su⟩ := r.found
      refine ⟨u, hu, sw.trans su, r.queue, Nat.le_trans em forks, UInt64.le_trans ep ep', paid,
        Nat.le_trans low (Nat.add_le_add_right r.low _), rise, fun a ha => ?_⟩
      obtain ⟨a1, a2, a3, a4, a5⟩ := each a ha
      refine ⟨fun d => ?_, a2, same_home su a3, by rw [a4, su.address a3], a5.snoc _⟩
      rw [r.next (Nat.le_trans (by decide) em) d]; exact a1 _
    | @block f a b E B due ok =>
      obtain ⟨R, rfl⟩ := applySignedBlock_steps ok
      have d : .shapella ≤ f := Nat.le_trans (by decide) em
      obtain ⟨u, hu, su, qu, -, mv, r, new, low', rise', each'⟩ := block_pays em l R.processedOk
        plain hw om qw d (fun u hu su => by
          refine seat ((first.append pre).snoc (.block E B due ok)) genesis
            ⟨Nat.le_trans (by decide) em, l⟩ lim period hu after ?_ ?_
          · rw [(sw.trans su).exit]; exact out
          · exact Nat.le_trans late (UInt64.le_iff_toNat_le.mp (UInt64.le_trans ep ep')))
      refine ⟨u, hu, sw.trans su, qu, em, UInt64.le_trans ep ep', paid ++ new, ?_, ?_, ?_⟩
      · simp only [List.map_append, List.sum_append]
        exact Nat.le_trans low
          (by rw [← Nat.add_assoc, Nat.add_right_comm]; exact Nat.add_le_add_right low' _)
      · refine List.pairwise_append.mpr ⟨rise, rise', fun a ha a' ha' => ?_⟩
        exact UInt64.lt_iff_toNat_lt.mpr
          (Nat.lt_of_lt_of_le ((each a ha).1 d) (each' a' ha').1)
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨a1, a2, a3, a4, a5⟩ := each a ha
          exact ⟨fun _ => Nat.lt_of_lt_of_le (a1 d) mv, a2, same_home su a3,
            by rw [a4, su.address a3], a5.snoc _⟩
        · obtain ⟨-, a1, a2, a3, a4, full, e, he, me⟩ := each' a ha
          exact ⟨fun _ => a1, a2, a3, a4, f, _, _, E, B, due, ok, r, d, e, .last _ _, full, he, me⟩
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {p : Preset} {c : Config} {K : SignatureChecks}

/-- An unslashed validator may withdraw once the withdrawal delay after its exit is over. -/
private theorem opened {g x : ForkedBeaconState p} (run : Run c K g x) (genesis : Genesis c K g)
    (l : x.fork < .pq) {i : ℕ} {v : Validator} (h : x.state.validators.data[i]? = some v)
    (clean : v.slashed = false)
    (d : v.exitEpoch.toNat + c.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      (getCurrentEpoch x.state).toNat) : v.withdrawableEpoch ≤ getCurrentEpoch x.state := by
  rw [UInt64.le_iff_toNat_le]
  rcases run.withdrawable_eq_exit_delay genesis l i v h clean with ⟨far, far'⟩ | eq
  · rw [far', ← far]; omega
  · rw [eq]; exact d

/-- The queue holds no consolidation out of a validator that may withdraw: it has been served. -/
private theorem unsourced {g x : ForkedBeaconState p} (run : Run c K g x) (genesis : Genesis c K g)
    (l : x.fork < .pq) (pos : 0 < c.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {i : ℕ}
    {v : Validator} (h : x.state.validators.data[i]? = some v)
    (o : v.withdrawableEpoch ≤ getCurrentEpoch x.state) : NoSrc i x.state := by
  intro e q m k
  have late := ((run.pendingConsolidationsOrdered_of_lt_pq genesis pos l).2 e).2 q m v
    (by rw [k]; exact h)
  exact absurd (UInt64.le_iff_toNat_le.mp o) (Nat.not_le_of_lt late.2)

/-- An unslashed exited validator loses balance only to withdrawals to its own address.

This holds across upgrades from Electra up to PQ once its sync seats and withdrawal delay end. -/
theorem exitedValidator_balance_le_add_withdrawals {preset : Preset} {config : Config}
    {checks : SignatureChecks}
    {g x y : ForkedBeaconState preset}
    -- A chain from genesis to `x`, then any run of slots and signed blocks to `y`.
    (genesis : Genesis config checks g) (before : Run config checks g x)
    (run : Run config checks x y)
    -- The run starts at Electra or later, and ends before PQ.
    (electra : .pectra ≤ x.fork) (early : y.fork < .pq)
    (within : y.state.RegistryWithinLimit)
    -- Index `i` is a validator index, not a builder index.
    {i : ValidatorIndex} (named : isBuilderIndex i = false) {v : Validator}
    -- At `x` the validator `v` sits at index `i`, unslashed.
    (atStart : x.state.validators.data[i.toNat]? = some v) (unslashed : v.slashed = false)
    -- Period `n` starts after the Altair fork epoch.
    {n : ℕ} (altair : config.ALTAIR_FORK_EPOCH.toNat <
      n * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
    -- The validator exited by the start of period `n`.
    (exited : v.exitEpoch.toNat ≤ n * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)
    -- One full sync committee period after period `n` has passed by `x`.
    (waited : (n + 1) * preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat ≤
      (getCurrentEpoch x.state).toNat)
    -- The withdrawal delay is positive.
    (positive : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The withdrawal delay is over at `x`.
    (delayed : v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      (getCurrentEpoch x.state).toNat) :
    -- At the end it is the validator `w`, still unslashed, with no seat in the sync committee.
    ∃ w, y.state.validators.data[i.toNat]? = some w ∧ w.slashed = false ∧
      (∀ seated : .altair ≤ y.fork ∧ y.fork < .pq,
        w.pubkey ∉ (y.state.currentSyncCommittee seated).value.pubkeys.toList) ∧
      -- There is a list of withdrawals.
      ∃ paid : List Withdrawal,
        -- The balance falls by no more than their sum.
        actualBalanceAt x i.toNat ≤
          actualBalanceAt y i.toNat + (paid.map (·.amount.toNat)).sum ∧
        -- Their indices rise, so none is listed twice.
        paid.Pairwise (fun a b => a.index < b.index) ∧
        ∀ withdrawal ∈ paid,
          -- Each names this validator, and pays the address in its credentials.
          withdrawal.validatorIndex = i ∧ hasExecutionWithdrawalCredential w = true ∧
          withdrawal.address = credentialAddress w.withdrawalCredentials ∧
          -- And some block of the run pays it.
          ∃ (fork : Fork) (a b : BeaconState preset fork) (engine : ExecutionEngine preset fork)
            (block : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, a⟩ = false)
            (ok : applySignedBlock config checks engine a block true = .ok b)
            (input : StateBeforeOperationsRun config checks engine a block.message)
            (capella : .shapella ≤ fork) (expected : ExpectedWithdrawals),
            run.Contains (.block engine block due ok) ∧
            -- From Gloas the withdrawal step runs, as the parent block has its payload.
            (∀ gloas : .glamsterdam ≤ fork, isParentBlockFull input.headed gloas = true) ∧
            -- The state at that step expects the withdrawal.
            getExpectedWithdrawals input.headed capella = .ok expected ∧
            withdrawal ∈ expected.withdrawals.toList := by
  have period : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0 := fun h => by
    rw [h] at altair
    exact absurd altair (Nat.not_lt_zero _)
  have fork_x : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps run.chainSteps) early
  have open' := opened before genesis fork_x atStart unslashed delayed
  obtain ⟨w, hw, sw, -, -, le, paid, low, rise, each⟩ := ledger before genesis run electra early
    within period named atStart unslashed open' altair exited waited
    (unsourced before genesis fork_x positive atStart open')
  refine ⟨w, hw, sw.clean, fun d => ?_, paid, low, rise, fun a m => ?_⟩
  · exact seat (before.append run) genesis d within period hw altair
      (by rw [sw.exit]; exact exited) (Nat.le_trans waited (UInt64.le_iff_toNat_le.mp le))
  · obtain ⟨-, a1, a2, a3, a4⟩ := each a m
    exact ⟨a1, a2, a3, a4⟩
end


end EthLib.Consensus
