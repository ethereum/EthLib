module

import Batteries.Data.UInt
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.PqRegistrationsLiveRun

/-!
# Proofs: queued consolidations settle on time through PQ

From genesis the queue of pending consolidations stays sound through PQ, whatever its backlog.

Unless its source is slashed, a queued consolidation stays queued until its withdrawable epoch.

Until then the withdrawals of a block leave its source the balance it will move.
-/

@[expose] public section

namespace EthLib.Consensus

set_option autoImplicit false

open Base DirectSafety

namespace ConsolidationOnTime

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The queue stays sound through PQ -/

/-- The upgrade to PQ keeps the flag of an exiting validator, and caps an unslashed one's epoch.

An exiting validator holds no PQ registration.

So an unslashed one withdraws by the fork epoch plus the unregistered delay. -/
private theorem source_lowered {s : BeaconState preset .hegota} {t : BeaconState preset .pq}
    -- The upgrade to PQ takes `s` to `t`, and each registration of `s` names a live owner.
    (ok : upgradeToPq config s = .ok t) (live : PqRegistrationsLive s) {i : ValidatorIndex}
    -- The validator at `i` is `v`.
    {v w : Validator} (found : s.validators.data[i.toNat]? = some v)
    -- The validator `v` has an exit.
    (far : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    -- After the upgrade, the validator at `i` is `w`.
    (now : t.validators.data[i.toNat]? = some w) :
    -- It keeps its flag.
    w.slashed = v.slashed ∧
      -- A slashed one keeps its withdrawable epoch.
      (v.slashed = true → w.withdrawableEpoch.toNat = v.withdrawableEpoch.toNat) ∧
      -- An unslashed one withdraws at the lesser of its epoch and the unregistered deadline.
      (v.slashed = false → w.withdrawableEpoch.toNat =
        min v.withdrawableEpoch.toNat ((getCurrentEpoch s).toNat +
          config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)) := by
  obtain ⟨w', read, made⟩ := upgradeToPq_validator ok found
  cases read.symm.trans now
  refine ⟨made.kept.1, ?_⟩
  have unnamed := live.unregistered_of_exiting (heze := ⟨by decide, by decide⟩) found far
  have missing : (validatorPqData s)[i.toNat.toUInt64]? = none := by
    refine validatorPqData_getElem?_eq_none.mpr fun r member => ?_
    rw [show i.toNat.toUInt64 = i from UInt64.ofNat_toNat]
    exact unnamed r (Array.mem_filter.mp member).1
  unfold PqMigrated at made
  rw [missing] at made
  obtain ⟨fits, rfl⟩ := made
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  have fits := fits (by simp [h])
  simp only [h, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_min, Uint64.toNat_add_of_lt fits]

/-- The upgrade to PQ keeps the queue sound, whatever its backlog.

No exiting source is registered, so the upgrade lowers each unslashed source to one deadline. -/
private theorem sound_pq {s : BeaconState preset .hegota} {t : BeaconState preset .pq}
    (ok : upgradeToPq config s = .ok t) (live : PqRegistrationsLive s)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.WithdrawalDelaysOrdered) (holds : PendingConsolidationsSound config s) :
    PendingConsolidationsSound config t := by
  obtain ⟨⟨base, order⟩, apart⟩ := holds
  have size := upgradeToPq_validators_size ok
  have electra : Fork.pectra ≤ .hegota := by decide
  obtain ⟨queue, earliest, epoch⟩ :
      (t.pendingConsolidations (by decide)).data = (s.pendingConsolidations electra).data ∧
        t.earliestConsolidationEpoch (by decide) = s.earliestConsolidationEpoch electra ∧
          getCurrentEpoch t = getCurrentEpoch s := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp ok
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨unique, sources⟩ := base electra
  obtain ⟨sorted, bounds⟩ := order electra
  unfold Config.WithdrawalDelaysOrdered at delays
  have moved : ∀ c ∈ (s.pendingConsolidations electra).data.toList, ∀ w,
      t.validators.data[c.sourceIndex.toNat]? = some w → ∃ v,
        s.validators.data[c.sourceIndex.toNat]? = some v ∧ w.slashed = v.slashed ∧
        (v.slashed = true → w.withdrawableEpoch.toNat = v.withdrawableEpoch.toNat) ∧
        (v.slashed = false → w.withdrawableEpoch.toNat =
          min v.withdrawableEpoch.toNat ((getCurrentEpoch s).toNat +
            config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)) := by
    intro c mem w now
    obtain ⟨v, found, -, -, far⟩ := sources c mem
    exact ⟨v, found, source_lowered ok live found far now⟩
  refine ⟨⟨fun witness => ?_, fun witness => ?_⟩, fun witness c mem => ?_⟩
  · rw [queue, epoch]
    refine ⟨unique, fun c mem => ?_⟩
    obtain ⟨v, read, active, lower, assigned⟩ := sources c mem
    obtain ⟨w, now, made⟩ := upgradeToPq_validator ok read
    exact ⟨w, now, by rw [made.activationEpoch]; exact active, made.withdrawalDelay delays lower,
      made.exitEpoch_ne assigned⟩
  · rw [queue, earliest, epoch]
    -- Lowering each unslashed source to the same deadline keeps the order.
    refine ⟨sorted.imp_of_mem fun memA memB held v' w' readA readB fair => ?_,
      fun c mem w now => ?_⟩
    · obtain ⟨v, foundA, flag, -, a⟩ := moved _ memA v' readA
      obtain ⟨w, foundB, -, b, b'⟩ := moved _ memB w' readB
      rw [flag] at fair
      have le := UInt64.le_iff_toNat_le.mp (held v w foundA foundB fair)
      have a := a fair
      apply UInt64.le_iff_toNat_le.mpr
      cases sl : w.slashed
      · have := b' sl
        omega
      · have := b sl
        omega
    · obtain ⟨v, found, flag, a, a'⟩ := moved c mem w now
      obtain ⟨upper, late⟩ := bounds c mem v found
      cases sl : v.slashed
      · have := a' sl
        have := upper sl
        exact ⟨fun _ => by omega, by omega⟩
      · have := a sl
        exact ⟨fun fair => absurd (flag.symm.trans fair) (by simp [sl]), by omega⟩
  · rw [queue] at mem
    rw [size]
    exact apart electra c mem

/-- The upgrades of a slot keep the queue sound, with each PQ registration live before PQ. -/
private theorem sound_upgrades {x y : ForkedBeaconState preset}
    (ok : processUpgrades config checks x = .ok y)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : .pq ≤ y.fork → config.WithdrawalDelaysOrdered)
    (live : .pq ≤ y.fork → PqRegistrationsLive x.state)
    (holds : PendingConsolidationsSound config x.state) :
    PendingConsolidationsSound config y.state := by
  by_cases late : .pq ≤ y.fork
  swap
  · exact (processUpgrades_induction (property := fun z => z.fork < .pq →
      PendingConsolidationsSound config z.state) (fun {pre post} held next early =>
        (held (Nat.lt_trans post.property early)).upgradeNext next early)
        (fun _ => holds) ok) (Nat.lt_of_not_le late)
  have delays := delays late
  refine (processUpgrades_induction (property := fun z =>
    PqRegistrationsLive z.state ∧ PendingConsolidationsSound config z.state) ?_
      ⟨live late, holds⟩ ok).2
  rintro ⟨fork, a⟩ b ⟨live, held⟩ next
  have early := fun h => held.upgradeNext next h
  cases fork <;> first
    | (simp only [upgradeNext] at next; cases next; done)
    | simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at next
  case hegota =>
    obtain ⟨_, upgraded, rfl⟩ := next
    exact ⟨.of_not_heze (by dsimp only; decide), sound_pq upgraded live delay delays held⟩
  all_goals first
    | (subst next; exact ⟨.of_not_heze (by dsimp only; decide), early (by dsimp only; decide)⟩)
    | (obtain ⟨_, upgraded, rfl⟩ := next
       refine ⟨?_, early (by dsimp only; decide)⟩
       first
        | exact pqRegistrationsLive_upgradeToHeze upgraded
        | exact .of_not_heze (by dsimp only; decide))

/-- From genesis, the queue of pending consolidations is sound at the end of a run. -/
private theorem sound_run {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (run : Run config checks g x)
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    (slots : .pq ≤ x.fork → 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    PendingConsolidationsSound config x.state := by
  induction run with
  | nil =>
    have before : ¬ Fork.pectra ≤ g.fork := by
      rw [genesis.phase0]
      decide
    exact ⟨⟨fun e => absurd e before, fun e => absurd e before⟩, fun e => absurd e before⟩
  | snoc pre step ih =>
    have up := step.chainStep.fork_le
    have held := ih (fun h => delays (Nat.le_trans h up)) fun h => slots (Nat.le_trans h up)
    cases step with
    | block engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      exact held.processBlock delay run.processedOk
    | slot ok =>
      obtain ⟨t, slotOk, upgraded⟩ := bind_ok_iff.mp ok
      have live := fun late => reachable_pqRegistrationsLive (slots late) genesis pre
      exact sound_upgrades (x := ⟨_, t⟩) upgraded delay delays
        (fun late => pqRegistrationsLive_advanceSlot (live late) slotOk)
        (held.advanceSlot slotOk)

/-! ## A queued consolidation leaves on time -/

/-- The validator at `i` has an exit, and it is slashed or it may withdraw by the epoch `E`. -/
private def Done {f : Fork} (i E : Nat) (s : BeaconState preset f) : Prop :=
  ∃ w, s.validators.data[i]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
    (w.slashed = false → w.withdrawableEpoch.toNat ≤ E)

/-- A later state that keeps each withdrawal with an exit keeps a source done. -/
private theorem Done.keep {f h : Fork} {s : BeaconState preset f} {t : BeaconState preset h}
    {i E E' : Nat} (held : Done i E s) (kept : WithdrawalKept s t) (life : RegistryLifecycle s t)
    (le : E ≤ E') : Done i E' t := by
  obtain ⟨w, hw, far, wd⟩ := held
  obtain ⟨z, hz, -, eq⟩ := kept i w hw far
  obtain ⟨z', hz', same⟩ := life.validators i w hw
  cases hz.symm.trans hz'
  exact ⟨z, hz, by rw [same.exitEpoch far]; exact far,
    fun fair => by rw [(eq fair).2]; exact Nat.le_trans (wd (eq fair).1) le⟩

/-- The pass of the pending consolidations runs at the next epoch, which fits in 64 bits. -/
private theorem next_fits {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (ok : processPendingConsolidations s electra = .ok t) :
    (getCurrentEpoch s + 1).toNat = (getCurrentEpoch s).toNat + 1 := by
  simp only [processPendingConsolidations, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at ok
  obtain ⟨_, next, -⟩ := ok
  exact Uint64.toNat_add_of_lt (Uint64.addChecked_ok_iff.mp next).1

/-- An element that `dropWhile` removes satisfies the predicate. -/
private theorem of_not_mem_dropWhile {α : Type} {p : α → Bool} {c : α} :
    ∀ {l : List α}, c ∈ l → c ∉ l.dropWhile p → p c = true
  | a :: l, member, gone => by
    by_cases first : p a = true
    · rw [List.dropWhile_cons_of_pos first] at gone
      rcases List.mem_cons.mp member with rfl | member
      · exact first
      · exact of_not_mem_dropWhile member gone
    · rw [List.dropWhile_cons_of_neg first] at gone
      exact absurd member gone

/-- One slot keeps the entry `c` with an exiting source, or its epoch step settles it. -/
private theorem slot_settles {fork : Fork} {electra : .pectra ≤ fork}
    {s : BeaconState preset fork} {c : PendingConsolidation} (run : AdvanceSlotRun config checks s)
    {v : Validator} (found : s.validators.data[c.sourceIndex.toNat]? = some v)
    (far : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (member : c ∈ (s.pendingConsolidations electra).data.toList) :
    c ∈ (run.result.pendingConsolidations electra).data.toList ∨
      Done c.sourceIndex.toNat (getCurrentEpoch run.result).toNat run.result := by
  obtain ⟨_, eq⟩ := processSlot_ok run.cachedOk
  have ep := getCurrentEpoch_toNat run.result
  change _ = run.next.toNat / _ at ep
  rw [run.next_toNat, Nat.succ_div, ← run.next_toNat, ← getCurrentEpoch_toNat] at ep
  have dv : preset.SLOTS_PER_EPOCH.toNat ∣ run.next.toNat ↔
      run.next % preset.SLOTS_PER_EPOCH = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod, Nat.dvd_iff_mod_eq_zero]
    rfl
  simp only [dv] at ep
  have start : c ∈ (run.cached.pendingConsolidations electra).data.toList := by
    rw [eq]
    exact member
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨z, epoch⟩ | ⟨-, same⟩
  swap
  · refine .inl ?_
    change c ∈ (run.epoched.pendingConsolidations electra).data.toList
    rw [same]
    exact start
  rw [ite_eq_left z] at ep
  obtain ⟨before, done, head, action, tail⟩ := processEpoch_cut .pendingConsolidations epoch
  have edge := EpochStage.action_cases.mp action
  simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
  have headQueue := head.fundingSources_eq (by decide)
  have tailQueue := tail.fundingSources_eq (by decide)
  simp only [fundingSources_of_electra electra] at headQueue tailQueue
  by_cases stays : c ∈ (done.pendingConsolidations electra).data.toList
  · refine .inl ?_
    change c ∈ (run.epoched.pendingConsolidations electra).data.toList
    rw [tailQueue]
    exact stays
  refine .inr ?_
  have slot : before.slot = s.slot := by
    have := head.transport (fun a b : BeaconState preset fork => b.slot = a.slot) (fun _ => rfl)
      (fun one two => two.trans one)
      (fun _ _ _ _ computed => (EpochStage.action_cases.mp computed).slot_eq)
    rw [this, eq]
  have now : getCurrentEpoch before = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  -- The pass drops `c`, so its source is slashed or may withdraw at the next epoch.
  rw [← headQueue] at start
  have dropped := of_not_mem_dropWhile start (by rwa [← processPendingConsolidations_queue edge])
  have cached : run.cached.validators.data[c.sourceIndex.toNat]? = some v := by
    rw [eq]
    exact found
  obtain ⟨kept, life⟩ := EpochTrace.withdrawalKept electra head
  obtain ⟨w, hw, -, -⟩ := kept _ v cached far
  obtain ⟨w', hw', lifecycle⟩ := life.validators _ v cached
  cases hw.symm.trans hw'
  simp only [hw, Option.any_some, Bool.or_eq_true, decide_eq_true_eq] at dropped
  have fits := next_fits edge
  have here : Done c.sourceIndex.toNat ((getCurrentEpoch s).toNat + 1) done := by
    refine ⟨w, by rw [(processPendingConsolidations_kept edge).1]; exact hw,
      by rw [lifecycle.exitEpoch far]; exact far, fun fair => ?_⟩
    rcases dropped with slashed | due
    · rw [fair] at slashed
      cases slashed
    · have := UInt64.le_iff_toNat_le.mp due
      rw [fits, now] at this
      exact this
  obtain ⟨keptTail, lifeTail⟩ := EpochTrace.withdrawalKept electra tail
  have last := here.keep keptTail lifeTail (Nat.le_refl _)
  rw [ep]
  exact last

/-- The upgrades of a slot keep a source done, although PQ moves its exit earlier. -/
private theorem done_upgrades {s t : ForkedBeaconState preset} {i E : Nat}
    (ok : processUpgrades config checks s = .ok t) (held : Done i E s.state) :
    Done i E t.state := by
  refine processUpgrades_induction (property := fun u => Done i E u.state) ?_ held ok
  intro pre post held next
  rcases upgradeNext_cases next with early | ⟨a, b, rfl, same, upgraded⟩
  · obtain ⟨kept, life⟩ := upgradeNext_withdrawalKept next early
    exact held.keep kept life (Nat.le_refl _)
  rw [same]
  obtain ⟨v, found, far, wd⟩ := held
  obtain ⟨w, hw, made⟩ := upgradeToPq_validator upgraded found
  refine ⟨w, hw, made.exitEpoch_ne far, fun fair => ?_⟩
  exact Nat.le_trans made.withdrawableEpoch_le.1
    (wd (made.kept.1.symm.trans fair))

/-- Along a run of sound queues, the entry `c` stays queued, or its source is done. -/
private theorem run_settles {x y : ForkedBeaconState preset} {c : PendingConsolidation}
    -- A run from `x` to `y`.
    (run : Run config checks x y)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The state `x` is at Electra or later.
    (electraX : .pectra ≤ x.fork)
    -- The queue is sound at the start of each step.
    (sound : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      run.Contains step → PendingConsolidationsSound config a.state)
    -- The entry `c` is queued at `x`.
    (member : c ∈ (x.state.pendingConsolidations electraX).data.toList) :
    -- At `y`, `c` is still queued, or its source is done by the current epoch.
    ∃ late : .pectra ≤ y.fork,
      c ∈ (y.state.pendingConsolidations late).data.toList ∨
        Done c.sourceIndex.toNat (getCurrentEpoch y.state).toNat y.state := by
  induction run with
  | nil => exact ⟨electraX, .inl member⟩
  | @snoc middle last pre step ih =>
    obtain ⟨electra, held⟩ := ih fun step' member => sound step' (.earlier member step)
    have holds := sound step (.last pre step)
    have grows := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    refine ⟨Nat.le_trans electra step.chainStep.fork_le, ?_⟩
    cases step with
    | block engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      rcases held with held | done
      · obtain ⟨-, appends⟩ := ConsolidationQueueRise.applySignedBlock_appends delay ok
        obtain ⟨_, queue, -⟩ := appends electra
        refine .inl ?_
        rw [queue]
        exact List.mem_append_left _ held
      · obtain ⟨kept, life⟩ := processBlock_withdrawalKept electra run.processedOk
        exact .inr (done.keep kept life grows)
    | slot ok =>
      obtain ⟨t, slotOk, upgraded⟩ := bind_ok_iff.mp ok
      obtain ⟨slot, rfl⟩ := advanceSlot_steps slotOk
      have now : getCurrentEpoch last.state = getCurrentEpoch slot.result := by
        simp only [getCurrentEpoch, processUpgrades_slot upgraded]
      rcases held with held | done
      · obtain ⟨v, found, -, -, far⟩ := (holds.1.1 electra).2 c held
        rcases slot_settles slot found far held with stays | done
        · refine .inl ?_
          have queue := processUpgrades_fundingSources upgraded
          rw [fundingSources_of_electra (Nat.le_trans electra (Step.slot ok).chainStep.fork_le),
            fundingSources_of_electra electra] at queue
          rw [queue]
          exact stays
        · refine .inr ?_
          rw [now]
          exact done_upgrades (s := ⟨middle.fork, slot.result⟩) upgraded done
      · obtain ⟨kept, life⟩ := advanceSlot_withdrawalKept electra slotOk
        exact .inr (done_upgrades (s := ⟨middle.fork, slot.result⟩) upgraded
          (done.keep kept life grows))

/-- When a block computes its withdrawals, the registry keeps each withdrawal with an exit. -/
private theorem headed_kept {fork : Fork} {s : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (run : StateBeforeOperationsRun config checks engine s block) :
    WithdrawalKept s run.headed ∧ RegistryLifecycle s run.headed ∧ run.headed.slot = s.slot := by
  obtain ⟨_, _, headed⟩ := processBlockHeader_eq run.headedOk
  have parented : WithdrawalKept s run.parented ∧ RegistryLifecycle s run.parented ∧
      run.parented.slot = s.slot := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact ⟨(processParentExecutionPayload_withdrawalKept (run.parentedOk gloas)).1,
        (processParentExecutionPayload_withdrawalKept (run.parentedOk gloas)).2,
        (frame_processParentExecutionPayload (run.parentedOk gloas)).slot⟩
    · rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact ⟨.of_data, .refl _, rfl⟩
  rw [headed]
  exact ⟨parented.1.trans .of_data parented.2.1, parented.2.1.trans (.of_data rfl), parented.2.2⟩

end ConsolidationOnTime

open ConsolidationOnTime in
/-- From genesis, the pending consolidations are sound at every fork, whatever their backlog.

From PQ it assumes the two withdrawal delays in order and at least two slots in an epoch.

An exiting source holds no PQ registration, so the upgrade lowers each unslashed source alike. -/
theorem Run.pendingConsolidationsSound {preset : Preset} {config : Config}
    {checks : SignatureChecks} {g x : ForkedBeaconState preset}
    -- A run from the genesis state `g` to `x`.
    (run : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From PQ, the unregistered withdrawal delay is at least the minimum one.
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    -- Assumption: from PQ an epoch has at least two slots, as in the mainnet and minimal presets.
    (slots : .pq ≤ x.fork → 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    -- The queue at `x` is sound.
    PendingConsolidationsSound config x.state :=
  sound_run genesis delay run delays slots

open ConsolidationOnTime in
/-- A queued consolidation leaves the queue at its source's withdrawable epoch, and keeps its stake.

Unless its source is slashed, it stays queued exactly while the current epoch is below that epoch.

While it is queued, the withdrawals of a block leave its source the capped balance it will move. -/
theorem Run.pendingConsolidation_onTime {preset : Preset} {config : Config}
    {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    -- A chain from the genesis state `g` to `x`, then any run of slots and signed blocks to `y`.
    (genesis : Genesis (config := config) (checks := checks) g) (before : Run config checks g x)
    (run : Run config checks x y)
    -- `x` is at Electra or later, and so is `y`, where the queue is read.
    (electraX : .pectra ≤ x.fork) (electraY : .pectra ≤ y.fork)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From PQ, the unregistered withdrawal delay is at least the minimum one.
    (delays : .pq ≤ y.fork → config.WithdrawalDelaysOrdered)
    -- Assumption: from PQ an epoch has at least two slots, as in the mainnet and minimal presets.
    (slots : .pq ≤ y.fork → 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {c : PendingConsolidation}
    -- From Gloas, the source index of `c` does not read as the index of a builder.
    (named : .glamsterdam ≤ y.fork → isBuilderIndex c.sourceIndex = false)
    -- The consolidation `c` is in the queue at `x`.
    (pending : c ∈ (x.state.pendingConsolidations electraX).data) :
    -- Unless its source is slashed, `c` is queued at `y` exactly while the source must wait.
    (∃ w, y.state.validators.data[c.sourceIndex.toNat]? = some w ∧
      (w.slashed = false → (c ∈ (y.state.pendingConsolidations electraY).data ↔
        getCurrentEpoch y.state < w.withdrawableEpoch))) ∧
    -- Take a block of the run that starts with `c` in the queue.
    ∀ (fork : Fork) (s t : BeaconState preset fork) (engine : ExecutionEngine preset fork)
      (block : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, s⟩ = false)
      (ok : applySignedBlock config checks engine s block true = .ok t)
      (input : StateBeforeOperationsRun config checks engine s block.message)
      (electra : .pectra ≤ fork) (capella : .shapella ≤ fork) (expected : ExpectedWithdrawals)
      (v : Validator) (balance : Gwei),
      run.Contains (.block engine block due ok) →
      c ∈ (s.pendingConsolidations electra).data →
      -- `expected` lists the withdrawals of this block, read where the block computes them.
      getExpectedWithdrawals input.headed capella = .ok expected →
      input.headed.validators.data[c.sourceIndex.toNat]? = some v →
      input.headed.balances.data[c.sourceIndex.toNat]? = some balance →
      -- They leave the source its balance, up to its largest effective balance.
      withdrawnFrom expected.withdrawals c.sourceIndex +
        min balance.toNat (maxEffectiveBalanceAtFork preset fork v).toNat ≤ balance.toNat := by
  -- The queue is sound at the start of each step.
  have sound : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      run.Contains step → PendingConsolidationsSound config a.state ∧ a.fork ≤ y.fork := by
    intro a b step member
    obtain ⟨pre, post, -⟩ := run.contains_split step member
    have up : a.fork ≤ y.fork :=
      Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps)
    exact ⟨sound_run genesis delay (before.append pre)
      (fun late => delays (Nat.le_trans late up)) fun late => slots (Nat.le_trans late up), up⟩
  obtain ⟨⟨holds, order⟩, -⟩ := sound_run genesis delay (before.append run) delays slots
  obtain ⟨-, sources⟩ := holds electraY
  obtain ⟨-, order⟩ := order electraY
  obtain ⟨_, fate⟩ := run_settles run delay electraX (fun step member => (sound step member).1)
    (Array.mem_toList_iff.mpr pending)
  refine ⟨?_, ?_⟩
  · rcases fate with stays | ⟨w, hw, -, over⟩
    · obtain ⟨w, hw, -⟩ := sources c stays
      exact ⟨w, hw, fun _ => ⟨fun _ => UInt64.lt_iff_toNat_lt.mpr (order c stays w hw).2,
        fun _ => Array.mem_toList_iff.mp stays⟩⟩
    · refine ⟨w, hw, fun fair => ⟨fun stays => ?_, fun wait => ?_⟩⟩
      · exact UInt64.lt_iff_toNat_lt.mpr (order c (Array.mem_toList_iff.mpr stays) w hw).2
      · exact absurd (over fair) (Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp wait))
  · intro fork s t engine block due ok input electra capella expected v balance inside queued
      computed found held
    obtain ⟨⟨⟨holds, order⟩, -⟩, up⟩ := sound _ inside
    obtain ⟨u, hu, -, -, far⟩ := (holds electra).2 c (Array.mem_toList_iff.mpr queued)
    have wait := ((order electra).2 c (Array.mem_toList_iff.mpr queued) u hu).2
    obtain ⟨kept, life, slot⟩ := headed_kept input
    obtain ⟨w, hw, later, -⟩ := kept _ u hu far
    obtain ⟨w', hw', lifecycle⟩ := life.validators _ u hu
    cases hw.symm.trans hw'
    cases found.symm.trans hw
    have now : getCurrentEpoch input.headed = getCurrentEpoch s := by
      simp only [getCurrentEpoch, slot]
    refine getExpectedWithdrawals_capped ?_ computed found held ?_
      (.inl (by rw [lifecycle.exitEpoch far]; exact far))
    · by_cases gloas : .glamsterdam ≤ fork
      · exact .inr (named (Nat.le_trans gloas up))
      · exact .inl (Nat.lt_of_not_le gloas)
    · rw [now]
      exact UInt64.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mpr wait) later

end EthLib.Consensus
