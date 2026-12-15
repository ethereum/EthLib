module

public import EthLib.Consensus.Proofs.AccountablePq.CrossingApriori
public import EthLib.Consensus.Proofs.AccountablePq.PqEntryUpgrade
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Contracts.FirstDrop
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Penalties
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Window
-- The proofs use the private indexed traces of the departure queues.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Sites
-- The proofs use the private window bound of a queue trace.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
-- The proofs use the private bound on the exit churn of a state.
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Frames

/-!
# The departure queues at the PQ entry state

On a supported branch from Electra, each step starts with its stake at most the last ceiling.

So the exit churn of each step is at most the exit cap at that ceiling.

The consolidation churn of each call is at most the consolidation churn at that ceiling.

The carries of both queues at the end are then at most their carries at `x` or those churns.

A partial withdrawal queued in the branch takes its amount from the exit churn.

It is due a withdrawal delay after its exit epoch, so one due in the window has an earlier exit.

So the due partial withdrawals grow by at most the exit capacity of the window.

The upgrade to PQ keeps both, so the bounds hold at the PQ entry state, with the churns of Gloas.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- At a state of a supported branch from Electra, the total is at most the last ceiling.

The run to that state is supported too, with the same flag. -/
theorem total_le_ceiling_of_prefix {gloas : Bool} {g x u y : ForkedBeaconState preset}
    (shared : Run config checks g x) (pre : Run config checks x u) (post : Run config checks u y)
    {high : Nat} (supported : Apriori.Internal.SupportedWith gloas shared (pre.append post) high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (electra : .pectra ≤ x.fork) :
    (gloas = false → u.fork < .glamsterdam) ∧ ∀ {total : Gwei},
      getTotalActiveBalance u.state = .ok total →
        total.toNat ≤ stakeCeilingAtWith config gloas x high (driftHorizon x high + 1) := by
  have head := supported.prefix
  refine ⟨head.2.2.2.2.1, fun read => ?_⟩
  obtain ⟨current, -, -⟩ := ceilingFloor_electraWith shared pre high gloas head twoSlots electra
  have unit := Apriori.Internal.ceiling_unit_of_guardWith shared head.1 head.guard.sharedKeys
    head.2.2.2.1 electra head.2.2.2.2.2.2.1
  have mono := ceilingAtWith_mono (config := config) electra gloas high
  -- The epoch of the state is at most `high + 1`, so its index is within the window.
  have index : ix x u ≤ driftHorizon x high + 1 := by
    have endEpoch := head.2.2.2.2.2.1
    unfold ix driftHorizon
    omega
  exact Apriori.Internal.total_le_of_read read (unit.trans (mono (Nat.zero_le _)))
    (current.trans (mono index))

/-- Where a step of a supported branch from Electra starts, the total is at most the last ceiling.

The run to that state is supported too, with the same flag. -/
private theorem total_le_ceiling_of_contains {gloas : Bool} {g x y u w : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (electra : .pectra ≤ x.fork)
    (step : Step config checks u w) (contained : tail.Contains step) :
    (gloas = false → u.fork < .glamsterdam) ∧ ∀ {total : Gwei},
      getTotalActiveBalance u.state = .ok total →
        total.toNat ≤ stakeCeilingAtWith config gloas x high (driftHorizon x high + 1) := by
  obtain ⟨pre, post, same⟩ := tail.contains_split step contained
  have joined : pre.append ((Run.nil.snoc step).append post) = tail := by
    rw [same, Run.append_assoc]
    rfl
  rw [← joined] at supported
  exact total_le_ceiling_of_prefix shared pre _ supported twoSlots electra

/-- On a supported branch from Electra, the churns of the branch are at most those of the ceiling.

The ceiling is the last one of the window from `x`.

The exit churn where each step starts is at most the exit cap at that ceiling.

The consolidation churn where each step starts is at most the consolidation churn at the ceiling. -/
theorem churnRates_le_of_supported {gloas : Bool} {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (supported : Apriori.Internal.SupportedWith gloas shared tail high)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (electra : .pectra ≤ x.fork) :
    (∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei, exitChurnLimitAtFork config u.state = .ok rate →
        rate.toNat ≤ exitCapFor preset config gloas
          (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1))) ∧
    ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate →
          rate.toNat ≤ consolidationChurnFor preset config gloas
            (stakeCeilingAtWith config gloas x high (driftHorizon x high + 1)) := by
  refine ⟨fun step contained rate computed => ?_, fun step contained rate computed => ?_⟩
  · obtain ⟨flag, bound⟩ :=
      total_le_ceiling_of_contains shared tail supported twoSlots electra step contained
    obtain ⟨total, read⟩ := exitChurnLimitAtFork_total_any_fork computed
    exact (exitChurnLimitAtFork_le_exitChurnFor flag read computed).trans
      ((exitChurnFor_mono gloas (bound read)).trans (exitChurnFor_le_exitCapFor gloas _))
  · obtain ⟨flag, bound⟩ :=
      total_le_ceiling_of_contains shared tail supported twoSlots electra step contained
    obtain ⟨total, read⟩ := consolidationChurnLimit_total_any_fork computed
    exact (consolidationChurnLimit_le_consolidationChurnFor flag read computed).trans
      (consolidationChurnFor_mono gloas (bound read))

/-- A branch that enters PQ by epoch `high + 1` reaches Gloas within the window from `x`. -/
theorem reachesGloas_of_enterPq {x s t : ForkedBeaconState preset}
    (tail : Run config checks x s)
    (crossing : advanceSlotAcross config checks s = .ok t) (entered : .pq ≤ t.fork) {high : Nat}
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1) :
    reachesGloas config x high = true := by
  by_cases late : .glamsterdam ≤ x.fork
  · simp [reachesGloas, late]
  -- Before Gloas, the run to `t` passes the Gloas upgrade, at the Gloas fork epoch.
  obtain ⟨first, second⟩ := epoch_lt_gloas_of_run (tail.snoc (.slot crossing))
    (Nat.lt_of_not_le late) (Nat.le_trans (by decide) entered)
  simp only [reachesGloas, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact .inr ⟨first, by omega⟩

/-- Without PQ, the branch through the slot that enters PQ is a supported branch to the Heze state.

It takes the churns of Gloas, since the window reaches Gloas.

It takes the guard of the window at `x`, and assumes at most `2^40` keys at the PQ entry state. -/
theorem heze_supported_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The slot after `s` enters PQ at `t`, through the Heze state `pre` and its upgrade `post`.
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (slot : advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩)
    (upgraded : upgradeToPq config pre = .ok post) (same : t = ⟨.pq, post⟩)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the guard of the window holds at `x` and `high`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (guard : forkGuardAt config x high) :
    SupportedWith (config := config.withoutPq) true
      (shared.withoutPq twoSlots
        (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early))
      ((tail.withoutPq twoSlots early).snoc (.slot slot)) high := by
  subst same
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  -- The window reaches Gloas, so the guard at `x` is the guard with the churns of Gloas.
  have reaches := reachesGloas_of_enterPq tail crossing entered window
  have guardTrue : aprioriGuardAtWith config.withoutPq true x high := by
    rw [← forkGuardAt_withoutPq] at guard
    unfold forkGuardAt at guard
    rwa [show reachesGloas config.withoutPq x high = true from reaches] at guard
  exact ⟨genesis.withoutPq, parameters, caps, aligned, fun off => absurd off (by decide),
    by simpa only [getCurrentEpoch, (upgradeFrame_upgradeToPq upgraded).slot] using window,
    guardTrue, fun _ => (upgradeToPq_validators_size upgraded).symm.trans_le room,
    .of_start (.of_lt_pq (show Fork.hegota < .pq by decide))
      (by
        rw [Run.legacyKeys_eq_nil _ before]
        simp [LegacyKeyCollision])
      (fun late => absurd late (Nat.not_le_of_lt before))
      (fun late => absurd late (Nat.not_le_of_lt before))⟩

/-- Without PQ, the branch to the Heze state of the slot that enters PQ meets the churn bounds.

Each step starts with 64-bit registry positions.

The exit churn where each step starts is at most the exit cap of Gloas at the last ceiling.

The consolidation churn of each site is at most the consolidation churn of Gloas there.

The withdrawal delay is at least two epochs. -/
private theorem heze_rates_of_enterPq {g x s t : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g) (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (slot : advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩)
    (upgraded : upgradeToPq config pre = .ok post) (same : t = ⟨.pq, post⟩)
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (guard : forkGuardAt config x high) :
    (∀ {u w : ForkedBeaconState preset} (step : Step config.withoutPq checks u w),
      ((tail.withoutPq twoSlots early).snoc (.slot slot)).Contains step →
        u.state.RegistryIndexable) ∧
    (∀ {u w : ForkedBeaconState preset} (step : Step config.withoutPq checks u w),
      ((tail.withoutPq twoSlots early).snoc (.slot slot)).Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config.withoutPq u.state = .ok rate →
          rate.toNat ≤ exitCapFor preset config true
            (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) ∧
    (∀ site ∈ ((tail.withoutPq twoSlots early).snoc (.slot slot)).consolidationSites,
      ∀ (_h : .pectra ≤ site.fork) (rate : Gwei),
        getConsolidationChurnLimit config.withoutPq site.state = .ok rate →
          rate.toNat ≤ consolidationChurnFor preset config true
            (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) ∧
    2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  have supported := heze_supported_of_enterPq shared tail genesis parameters caps aligned twoSlots
    crossing early entered slot upgraded same room window guard
  subst same
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  let head := shared.withoutPq twoSlots before
  let run := (tail.withoutPq twoSlots early).snoc (.slot slot)
  have guardTrue : aprioriGuardAtWith config.withoutPq true x high := supported.2.2.2.2.2.2.1
  obtain ⟨exitRates, rates⟩ := churnRates_le_of_supported head run supported twoSlots electra
  -- The ceiling and both churns read no PQ fork epoch.
  have ceiling : stakeCeilingAtWith config.withoutPq true x high (driftHorizon x high + 1) =
      stakeCeilingAtWith config true x high (driftHorizon x high + 1) :=
    stakeCeilingWith_withoutPq _ _ _ _ _ _ _ _ _ _
  rw [ceiling] at exitRates rates
  refine ⟨fun step contained => ?_, exitRates, fun site member _ rate computed => ?_,
    guardTrue.2.2.2.2.2.2.2.2.2.1⟩
  · -- Each step starts at a reachable state, whose registry positions fit 64 bits.
    obtain ⟨prefixRun, _, _⟩ := run.contains_split step contained
    exact (run_justified_separated (head.append prefixRun) genesis.withoutPq).1.registryIndexable
  · -- The churn of each consolidation site is the churn where some step starts.
    obtain ⟨_, _, step, contained, -, same⟩ := consolidationSite_rate_any_fork run site member
    exact rates step contained rate (same rate computed)

/-- From Electra, the balance carries of both queues at the PQ entry state are bounded at `x`.

Each is at most the larger of its carry at `x` and its churn bound at the last ceiling.

The churn bound is the exit cap for the exit queue, and the consolidation churn for the other.

It assumes at most `2^40` keys at the PQ entry state, under the guard of the window at `x`. -/
theorem balanceCarries_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the guard of the window holds at `x` and `high`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (guard : forkGuardAt config x high) :
    exitBalanceCarry t ≤
        max (exitBalanceCarry x) (exitCapFor preset config true
          (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) ∧
      consolidationBalanceCarry t ≤
        max (consolidationBalanceCarry x) (consolidationChurnFor preset config true
          (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) := by
  obtain ⟨pre, slot, post, upgraded, same⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  obtain ⟨indexable, exitRates, siteRates, -⟩ := heze_rates_of_enterPq shared tail genesis
    parameters caps aligned twoSlots electra crossing early entered slot upgraded same room window
    guard
  subst same
  -- Without PQ, the branch through the slot is a run to the Heze state, which keeps both queues.
  obtain ⟨exits, consolidations⟩ := queueCarry_le_of_tail
    ((tail.withoutPq twoSlots early).snoc (.slot slot)) electra
    (.of_lt_pq (show Fork.hegota < .pq by decide)) _ _ indexable exitRates siteRates
  -- The upgrade to PQ keeps both balances to consume.
  obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
  have notBefore : .pectra ≤ Fork.pq := by decide
  simp only [exitBalanceCarry, consolidationBalanceCarry, electra, notBefore,
    ↓reduceDIte] at exits consolidations ⊢
  exact ⟨exits, consolidations⟩

/-- From Electra, the queue carry at the PQ entry state is at most a bound read at `x`.

The two carries at `t`, each counted when its queue opens by `high + 1`, fit a sum over the queues.

Each queue adds the larger of its carry at `x` and its churn bound at the last ceiling.

The churn bound is the exit cap for the exit queue, and the consolidation churn for the other.

It assumes at most `2^40` keys at the PQ entry state, under the guard of the window at `x`. -/
theorem queueCarry_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the guard of the window holds at `x` and `high`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (guard : forkGuardAt config x high) :
    queueCarry t high ≤
      max (exitBalanceCarry x) (exitCapFor preset config true
        (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) +
      max (consolidationBalanceCarry x) (consolidationChurnFor preset config true
        (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) := by
  obtain ⟨exits, consolidations⟩ := balanceCarries_le_of_enterPq shared tail genesis parameters
    caps aligned twoSlots electra crossing early entered room window guard
  -- Each carry counts in the queue carry at most as it is.
  have late : .pectra ≤ t.fork := Nat.le_trans (by decide) entered
  simp only [queueCarry, exitBalanceCarry, consolidationBalanceCarry, late, electra,
    dite_true] at exits consolidations ⊢
  split <;> split <;> omega

/-- The sum of the values of the entries that pass a test is the sum over those entries. -/
private theorem sum_map_ite_eq {α : Type} (l : List α) (p : α → Prop) [DecidablePred p]
    (f : α → Nat) :
    (l.map fun a => if p a then f a else 0).sum = ((l.filter fun a => decide (p a)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih => by_cases h : p a <;> simp [h, ih]

/-- The queued entries due by `due` sum to at most the calls of the exit queue up to `cutoff`.

Each entry is due a withdrawal delay after its call.

It assumes that `due` is at most `cutoff` plus that delay. -/
private theorem entries_due_le_calls (calls : List (IndexedDepartureCall preset config))
    {due cutoff : Nat} (bound : due ≤ cutoff + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    (((calls.filterMap (·.entry)).filter fun entry =>
      decide (entry.withdrawableEpoch.toNat ≤ due)).map (·.amount.toNat)).sum ≤
      (((calls.map (·.call)).filter fun call => decide (call.epoch.toNat ≤ cutoff)).map
        fun call => call.amount.toNat).sum := by
  induction calls with
  | nil => simp
  | cons called rest ih =>
    cases entry : called.entry with
    | none =>
      simp only [List.filterMap_cons, entry, List.map_cons, List.filter_cons]
      split <;> (try simp only [List.map_cons, List.sum_cons]) <;> omega
    | some pending =>
      obtain ⟨amount, epoch⟩ := called.pushed pending entry
      simp only [List.filterMap_cons, entry, List.map_cons, List.filter_cons]
      by_cases ready : pending.withdrawableEpoch.toNat ≤ due
      · have inside : called.call.epoch.toNat ≤ cutoff := by omega
        simp only [ready, inside, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, amount]
        omega
      · simp only [ready, decide_false, Bool.false_eq_true, ↓reduceIte]
        split <;> (try simp only [List.map_cons, List.sum_cons]) <;> omega

/-- A final queue sums to at most its start queue and its added entries.

Its removed entries followed by it equal the start queue followed by the added entries.

Its entries that pass a test sum to at most those of the start queue and the added ones. -/
private theorem filter_sum_le_of_queue {removed final start added : List PendingPartialWithdrawal}
    (queue : removed ++ final = start ++ added) (p : PendingPartialWithdrawal → Bool) :
    ((final.filter p).map (·.amount.toNat)).sum ≤
      ((start.filter p).map (·.amount.toNat)).sum +
        ((added.filter p).map (·.amount.toNat)).sum := by
  have sums := congrArg (fun l => ((l.filter p).map (·.amount.toNat)).sum) queue
  simp only [List.filter_append, List.map_append, List.sum_append] at sums
  omega

/-- From Electra, the due partial withdrawals at the PQ entry state are at most a bound read at `x`.

It is those due at `x`, plus the exit carry at `x`, plus the exit cap at the last ceiling.

The cap counts once for each epoch through `high + 1`.

Those epochs start at the later of the epoch of `x` and the start of its exit queue.

Both sides count the entries due by epoch `high + 3`.

It assumes at most `2^40` keys at the PQ entry state, under the guard of the window at `x`. -/
theorem duePartialWithdrawals_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the guard of the window holds at `x` and `high`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (guard : forkGuardAt config x high) :
    duePartialWithdrawals t (driftHorizon t high) ≤
      duePartialWithdrawals x (driftHorizon x high) + exitBalanceCarry x +
        (driftHorizon x high - (exitQueueStart x - (getCurrentEpoch x.state).toNat)) *
          exitCapFor preset config true
            (stakeCeilingAtWith config true x high (driftHorizon x high + 1)) := by
  obtain ⟨pre, slot, post, upgraded, same⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  obtain ⟨indexable, exitRates, siteRates, delay⟩ := heze_rates_of_enterPq shared tail genesis
    parameters caps aligned twoSlots electra crossing early entered slot upgraded same room window
    guard
  subst same
  -- Without PQ, the branch through the slot is a run to the Heze state.
  let run := (tail.withoutPq twoSlots early).snoc (.slot slot)
  have hezeElectra : .pectra ≤ (⟨.hegota, pre⟩ : ForkedBeaconState preset).fork :=
    show Fork.pectra ≤ .hegota by decide
  obtain ⟨exits, _, firsts, -, exitTrace, -, exitCalls, -, -, -, -, queue⟩ :=
    run_indexedTrace_sites_cap run electra hezeElectra
      (.of_lt_pq (show Fork.hegota < .pq by decide)) _ _ indexable
      (fun step contained => exitRates step contained) siteRates
  -- The exit calls up to `high + 1` spend the carry at `x` and one cap per epoch after it.
  have budget := exitTrace.window_le_from (getCurrentEpoch x.state).toNat (high + 1) _
    (fun call member => by
      obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
      exact exitCalls called present)
    (fun call member => by
      obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
      have first := firsts called (List.mem_append_left _ present)
      omega)
  -- An entry added in the branch and due by `high + 3` comes from an exit call by `high + 1`.
  have entries := entries_due_le_calls (config := config.withoutPq) exits
    (due := high + 3) (cutoff := high + 1) (by
      change _ ≤ _ + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
      omega)
  have split := filter_sum_le_of_queue queue fun entry =>
    decide (entry.withdrawableEpoch.toNat ≤ high + 3)
  dsimp only at split
  -- The window of due entries ends at `high + 3` at `x` and at the Heze state.
  have epochPre : (getCurrentEpoch pre).toNat ≤ high + 1 := by
    simpa only [getCurrentEpoch, (upgradeFrame_upgradeToPq upgraded).slot] using window
  have epochX : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch pre).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  have cutX : (getCurrentEpoch x.state).toNat + driftHorizon x high + 1 = high + 3 := by
    unfold driftHorizon
    omega
  have cutT : (getCurrentEpoch pre).toNat +
      driftHorizon (⟨.pq, post⟩ : ForkedBeaconState preset) high + 1 = high + 3 := by
    unfold driftHorizon
    simp only [getCurrentEpoch, (upgradeFrame_upgradeToPq upgraded).slot] at epochPre ⊢
    omega
  -- The cap counts from the start of the exit queue at `x`, no later than its later window.
  have epochs : (high + 1 + 1 - max (getCurrentEpoch x.state).toNat
        (x.state.earliestExitEpoch electra).toNat) *
        exitCapFor preset config true
          (stakeCeilingAtWith config true x high (driftHorizon x high + 1)) ≤
      (driftHorizon x high -
          ((x.state.earliestExitEpoch electra).toNat - (getCurrentEpoch x.state).toNat)) *
        exitCapFor preset config true
          (stakeCeilingAtWith config true x high (driftHorizon x high + 1)) :=
    Nat.mul_le_mul_right _ (by unfold driftHorizon; omega)
  rw [duePartialWithdrawals_upgradeToPq upgraded]
  simp only [duePartialWithdrawals, exitBalanceCarry, exitQueueStart, electra, hezeElectra,
    ↓reduceDIte, sum_map_ite_eq, cutX, cutT]
  split at budget <;> omega

end EthLib.Consensus.DirectSafety
