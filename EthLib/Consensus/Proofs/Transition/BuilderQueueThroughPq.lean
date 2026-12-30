module

public import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
import EthLib.Consensus.Proofs.Transition.WithdrawalRun

/-!
# A bound on the builder withdrawal queue through the upgrade to PQ

Blocks on full parents drain the payments that [EIP-7732] queues, through [EIP-8530] at PQ.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#builder-payments
[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {c : Config} {checks : SignatureChecks} {f : Base.Fork}
  {g : .glamsterdam ≤ f}
  {first z : ForkedBeaconState preset}
  {x y : BeaconState preset f}
  {engine : ExecutionEngine preset f}
  {b : BeaconBlock preset f}

/-- The number of entries in the builder withdrawal queue. -/
private def builderQueueSize (x : BeaconState preset f) (g : .glamsterdam ≤ f) :=
  (x.builderPendingWithdrawals g).data.size

/-- The withdrawals of a payload remove the builder limit from the queue, or the whole queue. -/
private theorem builderQueueSize_applyExpectedWithdrawals_le {cap : .shapella ≤ f}
    {e : ExpectedWithdrawals}
    (found : getExpectedWithdrawals x cap = .ok e)
    (ok : applyExpectedWithdrawals x cap e = .ok y) :
    builderQueueSize y g ≤
      builderQueueSize x g - (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, count, first, -⟩ :=
    getExpectedWithdrawals_parts found
  have h := first g
  simp only [getBuilderWithdrawals, bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, Uint64.subChecked_ok_iff] at h
  obtain ⟨limit, ⟨-, eq⟩, _, -, loop⟩ := h
  change limit.toNat = preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1 at eq
  have lo := (getBuilderWithdrawals_loop_front _ _ _ _ loop).1
  have left := congrArg List.length (applyExpectedWithdrawals_builderQueues g ok).2
  simp only [Array.length_toList, List.length_drop, count, eq, Nat.zero_add, Array.size_empty,
    Nat.sub_zero] at left lo
  unfold builderQueueSize
  omega

/-- The settlement of the parent payment adds at most one entry. -/
private theorem builderQueueSize_settleParentPayment_le (ok : settleParentPayment x g = .ok y) :
    builderQueueSize y g ≤ builderQueueSize x g + 1 := by
  cases pos : parentPaymentPosition x <;> simp only [settleParentPayment, pos] at ok
  · split at ok <;> cases ok <;> simp [builderQueueSize]
  · obtain ⟨_, -, appended⟩ := settleBuilderPayment_spec (liftAccessor_ok.mp ok)
    have size := congrArg List.length appended
    simp only [Array.length_toList, List.length_append] at size
    split at size <;> simp [builderQueueSize, size]

/-- The parent payload is skipped on an empty parent, or adds at most one entry. -/
private theorem builderQueueSize_processParentExecutionPayload {body : BeaconBlockBody preset f}
    (ok : processParentExecutionPayload c checks x g body = .ok y) :
    ((body.signedExecutionPayloadBid g).message.parentBlockHash ≠
      (x.latestExecutionPayloadBid g).blockHash ∧ y = x) ∨
    (isParentBlockFull y g = true ∧ builderQueueSize y g ≤ builderQueueSize x g + 1) := by
  have bid := (payloadInputs_processParentExecutionPayload ok).latestExecutionPayloadBid
  rcases processParentExecutionPayload_ok ok with ⟨ne, -, rfl⟩ |
    ⟨-, _, _, _, _, _, _, _, _, _, _, pay, d, w, k, builders, exits, -, req, -, eq⟩
  · exact .inl ⟨ne, rfl⟩
  have frame := builderFrame_validatorRequests d w k
  obtain ⟨-, -, kept, -⟩ := builderRequests_paymentFields builders exits
  have tail := processParentVoluntaryExits_rel BuilderFrame BuilderFrame.refl
    (fun a b => a.trans b) builderFrame_processVoluntaryExitRequest req
  refine .inr ⟨?_, ?_⟩
  · change (y.latestBlockHash g == (y.latestExecutionPayloadBid g).blockHash) = true
    rw [beq_iff_eq, bid, eq]
  · rw [eq, builderQueueSize]
    simp only [tail.withdrawals, kept, frame.withdrawals]
    exact builderQueueSize_settleParentPayment_le pay

/-- A block on a full parent removes at least two less than the limit, net of its settlement. -/
private theorem builderQueueSize_processBlock_le (g : .glamsterdam ≤ f)
    (wide : 2 ≤ preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    (ok : processBlock c checks engine x b = .ok y) :
    builderQueueSize y g ≤ builderQueueSize x g -
      (if (b.body.signedExecutionPayloadBid g).message.parentBlockHash =
        (x.latestExecutionPayloadBid g).blockHash then preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 2
      else 0) := by
  obtain ⟨p, h, w, d, v, o, _, par, header, take, bid, vote, ops, sync, -⟩ :=
    processBlock_gloas_steps g ok
  have kept : d.builderPendingWithdrawals = w.builderPendingWithdrawals := by
    obtain ⟨-, _, record, rfl⟩ := processExecutionPayloadBid_ok bid
    unfold recordBidPayment at record
    split at record
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at record
      obtain ⟨_, _, _, _, rfl⟩ := record; rfl
    · cases record; rfl
  rw [builderQueueSize, sync.withdrawals, (PaymentCancel.processOperations ops).withdrawals,
    vote.withdrawals, kept, ← builderQueueSize]
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq header
  rcases (processWithdrawals_eq_ok_iff_of_le g).mp take with
    ⟨no, rfl⟩ | ⟨-, _, found, applied⟩
  · change isParentBlockFull p g = false at no
    obtain ⟨ne, rfl⟩ := (builderQueueSize_processParentExecutionPayload par).resolve_right
      fun h => Bool.false_ne_true (no.symm.trans h.1)
    simp [builderQueueSize, ne]
  · have le := builderQueueSize_applyExpectedWithdrawals_le (g := g) found applied
    change builderQueueSize w g ≤
      builderQueueSize p g - (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 1) at le
    rcases builderQueueSize_processParentExecutionPayload par with ⟨_, rfl⟩ | ⟨-, bound⟩ <;>
      split <;> omega

/-- A block leaves an empty payment of the previous epoch empty. -/
private theorem paymentAt_processBlock_of_empty {i : Nat} (early : i < preset.SLOTS_PER_EPOCH.toNat)
    (ok : processBlock c checks engine x b = .ok y)
    (empty : paymentAt x g i = .empty) : paymentAt y g i = .empty := by
  have preserves : ∀ {a d : BeaconState preset f}, PaymentWrites a d g →
      paymentAt a g i = .empty → paymentAt d g i = .empty := by
    intro a d writes h
    exact (writes.each i).elim (·.trans h) fun rest =>
      rest.resolve_right fun late => Nat.not_le.mpr early late.1
  obtain ⟨_, _, writes, ops, sync⟩ := processBlock_paymentWrites g ok
  exact preserves (.of_frame sync) (processOperations_of_steps (gloas := g)
    (fun a d => paymentAt a g i = .empty → paymentAt d g i = .empty)
    (fun ab bd h => bd (ab h)) (fun frame => preserves (.of_frame frame))
    (fun slash => preserves (paymentWrites_slashValidator slash))
    (fun _ _ vote => paymentAt_recordPaymentWeight_empty vote) ops (preserves writes empty))

/-- The number of marked payment positions of the previous epoch. -/
private def markedCount (preset : Preset) (mark : Nat → Bool) :=
  ((List.range preset.SLOTS_PER_EPOCH.toNat).filter mark).length

private theorem markedCount_false : markedCount preset (fun _ => false) = 0 := by
  simp [markedCount]

/-- The queue holds one epoch of payments plus the marked ones, less what `n` blocks removed.

Only the upgrade to PQ marks positions: it settles their payments early and empties them. -/
private def QueueBudget (c : Config) (first : ForkedBeaconState preset)
    (x : BeaconState preset f) (g : .glamsterdam ≤ f) (n : Nat) :=
  ∃ mark : Nat → Bool,
    (∀ i < preset.SLOTS_PER_EPOCH.toNat, mark i → paymentAt x g i = .empty) ∧
    (markedCount preset mark = 0 ∨
      first.fork < .pq ∧ .pq ≤ f ∧ getCurrentEpoch x = c.PQ_FORK_EPOCH) ∧
    builderQueueSize x g ≤
      preset.SLOTS_PER_EPOCH.toNat + markedCount preset mark -
        (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 2) * n

/-- Two filters that never both keep an element keep at most the whole list. -/
private theorem length_filter_add_length_filter_le (s : List Nat) (p q : Nat → Bool)
    (h : ∀ i ∈ s, p i → q i = false) :
    (s.filter p).length + (s.filter q).length ≤ s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have := ih fun j hj => h j (by simp [hj])
    have head := h i (by simp)
    cases hp : p i <;> cases hq : q i <;> simp [hp, hq] at head ⊢ <;> omega

/-- After enough blocks, the payments released at a boundary leave at most one epoch of them. -/
private theorem builderQueueSize_processBuilderPendingPayments_le {k n : Nat}
    (positive : preset.PaymentQuorumPositive)
    (drains : preset.SLOTS_PER_EPOCH.toNat ≤ k * (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 2))
    (budget : QueueBudget c first x g n) (enough : k ≤ n)
    (paid : processBuilderPendingPayments x g = .ok y) :
    builderQueueSize y g ≤ preset.SLOTS_PER_EPOCH.toNat := by
  obtain ⟨mark, clear, -, bound⟩ := budget
  obtain ⟨quorum, found, added, -⟩ := processBuilderPendingPayments_spec paid
  have pos := getBuilderPaymentQuorumThreshold_pos positive found
  have slots := length_filter_add_length_filter_le (List.range preset.SLOTS_PER_EPOCH.toNat) mark
    (fun i => decide (quorum ≤ (paymentAt x g i).weight))
    (fun i hi marked => by
      rw [clear i (List.mem_range.mp hi) marked]
      exact decide_eq_false (UInt64.not_le.mpr pos))
  have drained : preset.SLOTS_PER_EPOCH.toNat ≤
      (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 2) * n :=
    drains.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ enough)
  have size := congrArg List.length added
  rw [releasedPayments_eq_map] at size
  simp only [builderQueueSize, markedCount, List.length_range, Array.length_toList,
    List.length_append,
    List.length_map] at slots size bound ⊢
  omega

/-- The upgrade to PQ starts a budget that marks each payment it settles. -/
private theorem queueBudget_upgradeToPq {a : BeaconState preset .hegota}
    {d : BeaconState preset .pq}
    (before : first.fork < .pq) (epoch : getCurrentEpoch d = c.PQ_FORK_EPOCH)
    (small : builderQueueSize a (by decide) ≤ preset.SLOTS_PER_EPOCH.toNat)
    {ps : BuilderPendingPayments preset}
    (shift : a.builderPendingPayments (by decide) = shiftPayments ps)
    (ok : upgradeToPq c a = .ok d) : QueueBudget c first d (by decide) 0 := by
  obtain ⟨q, -, add⟩ := upgradeToPq_builderPendingWithdrawals ok
  let pays := settlesAtPq a ((getBuilderPqRegistrations a).map (·.builderPubkey)) q
  refine ⟨pays ∘ paymentAt a (by decide), ?_, .inr ⟨before, by decide, epoch⟩, ?_⟩
  · intro i hi settled
    have lt : i < 2 * preset.SLOTS_PER_EPOCH.toNat := by omega
    rw [Function.comp_apply, paymentAt_of_lt lt] at settled
    change pays (a.builderPendingPayments (by decide)).elements[i] = true at settled
    unfold pays settlesAtPq at settled
    obtain ⟨nonzero, eligible⟩ := Bool.and_eq_true_iff.mp settled
    rw [paymentAt_of_lt lt]
    rcases upgradeToPq_builderPendingPayments ok i lt with ⟨zero, -⟩ | ⟨-, _, got, cleared⟩
    · exact absurd zero (bne_iff_ne.mp nonzero)
    · rw [got] at eligible
      have absent := (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp eligible).1
      simpa only [absent, Bool.false_eq_true, ↓reduceIte] using! cleared
  · have list : (a.builderPendingPayments (by decide)).elements.toList =
        (List.range preset.SLOTS_PER_EPOCH.toNat).map (paymentAt a (by decide)) ++
          List.replicate preset.SLOTS_PER_EPOCH.toNat .empty := by
      rw [shift, shiftPayments_elements_toList]
      congr 1
      apply List.ext_getElem (by simp; omega)
      intro i _ inside
      simp only [List.length_map, List.length_range] at inside
      rw [List.getElem_drop, Vector.getElem_toList, List.getElem_map, List.getElem_range,
        paymentAt_of_lt (by omega), shift, getElem_shiftPayments_early _ inside]
      simp only [Nat.add_comm i]; rfl
    have size := congrArg List.length add
    have no : pays .empty = false := rfl
    dsimp only [pays] at no ⊢
    rw [list, List.filter_append, List.filter_replicate, no, List.filter_map] at size
    simp only [builderQueueSize, markedCount, Array.length_toList, List.length_append,
      List.length_map,
      Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero] at small size ⊢
    omega

/-- The queue holds one epoch of payments after a shift, or from PQ a queue budget holds. -/
private def QueueBudgetAcrossUpgrades (c : Config) (first z : ForkedBeaconState preset) :=
  ∃ g : .glamsterdam ≤ z.fork,
    (first.fork ≤ z.fork ∧ builderQueueSize z.state g ≤ preset.SLOTS_PER_EPOCH.toNat ∧
      ∃ ps, z.state.builderPendingPayments g = shiftPayments ps) ∨
    (.pq ≤ z.fork ∧ QueueBudget c first z.state g 0)

/-- The upgrades after a boundary turn a queue of one epoch of payments into a budget. -/
private theorem queueBudget_processUpgrades (le : first.fork ≤ f)
    (small : builderQueueSize x g ≤ preset.SLOTS_PER_EPOCH.toNat)
    {ps} (shift : x.builderPendingPayments g = shiftPayments ps)
    (ok : processUpgrades c checks ⟨f, x⟩ = .ok z) :
    ∃ h, QueueBudget c first z.state h 0 := by
  have fresh : QueueBudgetAcrossUpgrades c first z := by
    refine processUpgrades_induction_due (property := QueueBudgetAcrossUpgrades c first) ?_
      ⟨g, .inl ⟨le, small, ps, shift⟩⟩ ok
    rintro ⟨fork, a⟩ post due ⟨h, held⟩ step
    have same := (upgradeFrame_upgradeNext step).slot
    have epoch := upgradeNext_epoch_of_pq due step
    dsimp only at held
    cases fork <;> try (dsimp only at h; exact absurd h (by decide))
    all_goals simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
    case glamsterdam =>
      obtain ⟨_, heze, rfl⟩ := step
      obtain rfl := upgradeToHeze_ok_iff.mp heze
      dsimp only [QueueBudgetAcrossUpgrades]
      obtain ⟨early, rest⟩ := held.resolve_right (fun h => absurd h.1 (by decide))
      exact ⟨by decide, .inl ⟨Nat.le_trans early (by decide), rest⟩⟩
    case hegota =>
      have dueNow := epoch post.property
      obtain ⟨d, pq, rfl⟩ := step
      dsimp only [QueueBudgetAcrossUpgrades] at same ⊢
      obtain ⟨early, bound, _, moved⟩ := held.resolve_right (fun h => absurd h.1 (by decide))
      exact ⟨by decide, .inr ⟨by decide,
        queueBudget_upgradeToPq (Nat.lt_of_le_of_lt early (by decide))
        (by rw [getCurrentEpoch, same]; exact dueNow) bound moved pq⟩⟩
    all_goals cases step
  obtain ⟨h, ⟨-, bound, -⟩ | ⟨-, budget⟩⟩ := fresh
  · exact ⟨h, fun _ => false, by simp, .inl markedCount_false,
      by simpa [markedCount_false] using bound⟩
  · exact ⟨h, budget⟩

/-- The slot of a step that is a block on a full parent in epoch `e`. -/
private def fullParentSlotsIn (e : Epoch) {a d : ForkedBeaconState preset}
    (step : Step c checks a d) : List Slot :=
  if getCurrentEpoch a.state = e ∧ step.onFullParent then [a.state.slot] else []

/-- A run collects no such slot of a later epoch. -/
private theorem stepList_fullParentSlotsIn_of_lt (r : Run c checks first z) {e : Epoch}
    (lt : getCurrentEpoch z.state < e) :
    r.stepList (fullParentSlotsIn e) = [] := by
  induction r with
  | nil => rfl
  | snoc r step ih =>
    have earlier := UInt64.lt_of_le_of_lt step.chainStep.currentEpoch_le lt
    simp [Run.stepList, ih earlier, fullParentSlotsIn, Step.onFullParent,
      UInt64.ne_of_lt earlier]

/-- The number of blocks on a full parent in epoch `e`, plus `k` in the first epoch.

The initial empty queue needs no service, even for a partial first epoch. -/
private def epochCredit (k : Nat) (r : Run c checks first z) (e : Epoch) :=
  (r.stepList (fullParentSlotsIn e)).length + if getCurrentEpoch first.state = e then k else 0

/-- A run that serves each complete epoch keeps the budget of its current epoch. -/
private theorem queueBudget_run {k : Nat}
    -- A computed payment quorum is at least one gwei.
    (positive : preset.PaymentQuorumPositive)
    -- A block on a full parent takes at least one entry net of its own payment.
    (wide : 2 ≤ preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat)
    -- `k` such blocks drain one epoch of payments.
    (drains : preset.SLOTS_PER_EPOCH.toNat ≤ k * (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 2))
    -- A run of slot advances and signed blocks.
    (r : Run c checks first z)
    -- It starts at Gloas or later.
    (start : .glamsterdam ≤ first.fork)
    -- It starts from an empty queue.
    (empty : builderQueueSize first.state start = 0)
    -- Each complete epoch has `k` blocks on full parents.
    (service : ∀ e, getCurrentEpoch first.state < e → e < getCurrentEpoch z.state →
      k ≤ (r.stepList (fullParentSlotsIn e)).length) :
    -- The budget of the current epoch holds.
    ∃ h, QueueBudget c first z.state h (epochCredit k r (getCurrentEpoch z.state)) := by
  induction r with
  | nil => exact ⟨start, fun _ => false, by simp, .inl markedCount_false, by rw [empty]; omega⟩
  | @snoc mid last r step ih =>
    have mono := currentEpoch_le_of_chainSteps r.chainSteps
    have le := fork_le_of_chainSteps r.chainSteps
    obtain ⟨g, budget⟩ := ih fun e lo hi => by
      have n := service e lo (UInt64.lt_of_lt_of_le hi step.chainStep.currentEpoch_le)
      simpa [Run.stepList, fullParentSlotsIn, Step.onFullParent, (UInt64.ne_of_lt hi).symm] using n
    cases step with
    | @block f x y engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      have ok := run.processedOk
      have same : getCurrentEpoch run.result = getCurrentEpoch x := by
        rw [getCurrentEpoch, getCurrentEpoch, (frame_processBlock ok).slot]
      obtain ⟨mark, clear, atFork, bound⟩ := budget
      refine ⟨g, mark, fun i hi m => paymentAt_processBlock_of_empty hi ok (clear i hi m), ?_,
        ?_⟩
      · rw [same]; exact atFork
      · change builderQueueSize run.processed g ≤ _
        have drop := builderQueueSize_processBlock_le g wide ok
        simp only [epochCredit, same, Run.stepList, fullParentSlotsIn, Step.onFullParent, g,
          ↓reduceDIte,
          decide_eq_true_eq, true_and,
          List.length_append] at bound ⊢
        split <;> rename_i h <;> simp only [h, ↓reduceIte] at drop
        · rw [List.length_singleton, Nat.add_right_comm _ 1, Nat.mul_add_one]
          omega
        · rw [List.length_nil, Nat.add_zero]
          omega
    | slot ok =>
      obtain ⟨next, advanced, upgradesOk⟩ := bind_ok_iff.mp ok
      obtain ⟨slot, _, sum, -, cache, ⟨inside, rfl⟩ |
          ⟨endEpoch, p, paid, -, pre, pay, post⟩⟩ :=
        advanceSlot_builderSplit (gloas := g) advanced
      · rw [processUpgrades_of_not_due (upgradeDue_of_not_first inside)] at upgradesOk
        cases upgradesOk
        have same : computeEpochAtSlot preset slot = getCurrentEpoch mid.state := by
          rw [← UInt64.toNat_inj, getCurrentEpoch_toNat, computeEpochAtSlot, UInt64.toNat_div]
          exact nextSlot_epoch_of_inside sum inside
        refine ⟨g, ?_⟩
        simpa only [QueueBudget, builderQueueSize, paymentAt, epochCredit, Run.stepList,
          fullParentSlotsIn, Step.onFullParent,
          Bool.false_eq_true, and_false, ↓reduceIte, ite_self, List.append_nil,
          cache.payments, cache.withdrawals, getCurrentEpoch, same] using! budget
      · have crossing : getCurrentEpoch mid.state < getCurrentEpoch last.state := by
          rw [UInt64.lt_iff_toNat_lt, getCurrentEpoch_toNat, getCurrentEpoch_toNat,
            processUpgrades_slot upgradesOk, post.slot]
          exact (nextSlot_epoch_of_boundary sum endEpoch).symm ▸ Nat.lt_succ_self _
        have enough : k ≤ epochCredit k r (getCurrentEpoch mid.state) := by
          unfold epochCredit
          split
          · exact Nat.le_add_left ..
          · have := service _ (UInt64.lt_of_le_of_ne mono ‹_›) crossing
            simpa [Run.stepList, fullParentSlotsIn, Step.onFullParent] using this
        have small := builderQueueSize_processBuilderPendingPayments_le (x := p) (c := c)
          (first := first) positive drains (by
          simpa only [QueueBudget, builderQueueSize, paymentAt, pre.withdrawals, cache.withdrawals,
            pre.payments, cache.payments, getCurrentEpoch, pre.slot, cache.slot] using budget)
          enough pay
        obtain ⟨_, -, -, moved⟩ := processBuilderPendingPayments_spec pay
        simp [epochCredit, Run.stepList, fullParentSlotsIn, Step.onFullParent,
          stepList_fullParentSlotsIn_of_lt r crossing,
          UInt64.ne_of_lt (UInt64.lt_of_le_of_lt mono crossing)]
        exact queueBudget_processUpgrades (g := g) le
          (by rw [builderQueueSize, post.withdrawals]; exact small)
          (by rw [post.payments]; exact moved) upgradesOk

/-- Enough blocks on full parents per epoch keep the builder queue within one epoch of payments.

In the epoch where the run enters PQ, it can hold up to one more epoch of payments.

On mainnet three blocks suffice, since 3 × (16 - 2) ≥ 32.

The Phase 0 beacon chain specification sets 32 slots per epoch, §Presets, Time parameters.

The Capella beacon chain specification sets 16 withdrawals per payload, §Presets, Execution. -/
theorem builderPendingWithdrawals_size_le_of_fullParents {config : Config}
    {checks : SignatureChecks}
    -- A computed payment quorum is at least one gwei, as on mainnet and minimal.
    (positive : preset.PaymentQuorumPositive)
    -- The number of blocks on full parents that each complete epoch needs.
    {fullParents : Nat}
    -- That many blocks, net of the payment each one adds back, drain one epoch of payments.
    (drains :
      preset.SLOTS_PER_EPOCH.toNat ≤ fullParents * (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 2))
    -- The run records both slots and signed blocks.
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    -- Builder withdrawals exist from Gloas on.
    (start : .glamsterdam ≤ first.fork)
    -- The run starts from an empty builder withdrawal queue, as the Gloas upgrade leaves it.
    (empty : (first.state.builderPendingWithdrawals start).data.size = 0)
    -- In each complete epoch, `fullParents` distinct slots have blocks on a full parent.
    (service : ∀ e : Epoch, getCurrentEpoch first.state < e → e < getCurrentEpoch last.state →
      ∃ slots : Finset Slot, slots.card = fullParents ∧
        ∀ s ∈ slots, ∃ (fork : Base.Fork) (g : .glamsterdam ≤ fork)
          (x y : BeaconState preset fork) (engine : ExecutionEngine preset fork)
          (signed : SignedBeaconBlock preset fork)
          (due : upgradeDue config ⟨fork, x⟩ = false)
          (ok : applySignedBlock config checks engine x signed true = .ok y),
          run.Contains (.block engine signed due ok) ∧ x.slot = s ∧ getCurrentEpoch x = e ∧
          (signed.message.body.signedExecutionPayloadBid g).message.parentBlockHash =
            (x.latestExecutionPayloadBid g).blockHash) :
    -- One epoch of payments, or two in the epoch where the run enters PQ.
    (last.state.builderPendingWithdrawals
      (Nat.le_trans start (fork_le_of_chainSteps run.chainSteps))).data.size ≤
      if first.fork < .pq ∧ .pq ≤ last.fork ∧
        getCurrentEpoch last.state = config.PQ_FORK_EPOCH
      then 2 * preset.SLOTS_PER_EPOCH.toNat else preset.SLOTS_PER_EPOCH.toNat := by
  -- A positive quorum gives an epoch a slot, so the drain needs over two withdrawals per payload.
  have wide : 2 ≤ preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat := by
    have filled : 0 < preset.SLOTS_PER_EPOCH.toNat := by
      refine Nat.pos_of_ne_zero fun zero => ?_
      have quorum := positive
      simp only [Preset.PaymentQuorumPositive, zero, Nat.div_zero, Nat.zero_mul] at quorum
      exact absurd quorum (by decide)
    rcases Nat.eq_zero_or_pos (preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat - 2) with none | some
    · rw [none, Nat.mul_zero] at drains
      omega
    · omega
  obtain ⟨g, mark, -, atFork, bound⟩ :=
    queueBudget_run positive wide drains run start empty fun e lo hi => by
    obtain ⟨slots, card, each⟩ := service e lo hi
    rw [← card]
    refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
    intro s hs
    obtain ⟨_, g, _, _, _, _, _, _, member, rfl, epoch, full⟩ := each s hs
    exact List.mem_toFinset.mpr (Run.mem_stepList_of_contains (fullParentSlotsIn e) member
      (by simp [fullParentSlotsIn, Step.onFullParent, g, epoch, full]))
  have le : markedCount preset mark ≤ preset.SLOTS_PER_EPOCH.toNat := by
    simpa [markedCount] using List.length_filter_le mark (List.range preset.SLOTS_PER_EPOCH.toNat)
  unfold builderQueueSize at bound
  split
  · omega
  · rw [atFork.resolve_right ‹_›] at bound; omega

end EthLib.Consensus
