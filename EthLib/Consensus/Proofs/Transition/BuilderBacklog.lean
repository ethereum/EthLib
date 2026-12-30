module

public import EthLib.Consensus.Proofs.Transition.PaymentFactsRun

/-!
# Mainnet builder withdrawal queue backlog bound through PQ migration

Three blocks on full parents per epoch cap the mainnet builder queue at 32 entries outside PQ.

Inside the PQ migration epoch, the queue holds at most 64 entries.

The bound holds for any run starting from an empty queue at Gloas or later.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Consensus

variable {c : Config} {checks : SignatureChecks} {f : Base.Fork} {g : .glamsterdam ≤ f}
  {first z : ForkedBeaconState Preset.mainnet}
  {x y : BeaconState Preset.mainnet f}
  {engine : ExecutionEngine Preset.mainnet f}
  {b : BeaconBlock Preset.mainnet f}

private def queue (x : BeaconState Preset.mainnet f) (g : .glamsterdam ≤ f) :=
  (x.builderPendingWithdrawals g).data.size

private theorem reads {limit : UInt64} {r : WithdrawalsPart} {ws : Array Withdrawal}
    {i : WithdrawalIndex} {n : Nat} {xs : List BuilderPendingWithdrawal}
    (ok : getBuilderWithdrawals.loop #[] limit xs ws i n = .ok r) (size : ws.size = n) :
    min limit.toNat (n + xs.length) ≤ r.processedCount := by
  induction xs generalizing ws i n with
  | nil => cases ok; exact min_le_right ..
  | cons a xs ih =>
    rw [getBuilderWithdrawals.loop] at ok
    split at ok
    · rename_i full
      cases ok
      exact le_trans (min_le_left ..) (by simpa [size] using full)
    · simp only [bind_ok_iff, liftAccessor_ok, appendWithdrawal, pure, Except.pure,
        Except.ok.injEq] at ok
      obtain ⟨_, ⟨_, _, rfl⟩, more⟩ := ok
      rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
      exact ih more (by simp [size])

private theorem served {cap : .shapella ≤ f} {e : ExpectedWithdrawals}
    (found : getExpectedWithdrawals x cap = .ok e)
    (ok : applyExpectedWithdrawals x cap e = .ok y) : queue y g ≤ queue x g - 15 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, count, first, -⟩ :=
    getExpectedWithdrawals_parts found
  have h := first g
  simp only [getBuilderWithdrawals, bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff, Uint64.subChecked_ok_iff] at h
  obtain ⟨limit, ⟨-, eq⟩, _, -, loop⟩ := h
  change limit.toNat = 15 at eq
  have lo := reads loop rfl
  have left := congrArg List.length (applyExpectedWithdrawals_builderQueues g ok).2
  simp only [Array.length_toList, List.length_drop, count, eq, Nat.zero_add] at left lo
  unfold queue
  omega

private theorem settled (ok : settleParentPayment x g = .ok y) : queue y g ≤ queue x g + 1 := by
  cases pos : parentPaymentPosition x <;> simp only [settleParentPayment, pos] at ok
  · split at ok <;> cases ok <;> simp [queue]
  · obtain ⟨_, -, appended⟩ := settleBuilderPayment_spec (liftAccessor_ok.mp ok)
    have size := congrArg List.length appended
    simp only [Array.length_toList, List.length_append] at size
    split at size <;> simp [queue, size]

private theorem parent {body : BeaconBlockBody Preset.mainnet f}
    (ok : processParentExecutionPayload c checks x g body = .ok y) :
    ((body.signedExecutionPayloadBid g).message.parentBlockHash ≠
      (x.latestExecutionPayloadBid g).blockHash ∧ y = x) ∨
    (isParentBlockFull y g = true ∧ queue y g ≤ queue x g + 1) := by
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
  · rw [eq, queue]
    simp only [tail.withdrawals, kept, frame.withdrawals]
    exact settled pay

private theorem blockQueue (g : .glamsterdam ≤ f) (ok : processBlock c checks engine x b = .ok y) :
    queue y g ≤ queue x g - (if (b.body.signedExecutionPayloadBid g).message.parentBlockHash =
      (x.latestExecutionPayloadBid g).blockHash then 14 else 0) := by
  obtain ⟨p, h, w, d, v, o, _, par, header, take, bid, vote, ops, sync, -⟩ :=
    processBlock_gloas_steps g ok
  have kept : d.builderPendingWithdrawals = w.builderPendingWithdrawals := by
    obtain ⟨-, _, record, rfl⟩ := processExecutionPayloadBid_ok bid
    unfold recordBidPayment at record
    split at record
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at record
      obtain ⟨_, _, _, _, rfl⟩ := record; rfl
    · cases record; rfl
  rw [queue, sync.withdrawals, (PaymentCancel.processOperations ops).withdrawals,
    vote.withdrawals, kept, ← queue]
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq header
  rcases (processWithdrawals_eq_ok_iff_of_le g).mp take with ⟨no, rfl⟩ | ⟨-, _, found, applied⟩
  · change isParentBlockFull p g = false at no
    obtain ⟨ne, rfl⟩ := (parent par).resolve_right fun h => Bool.false_ne_true (no.symm.trans h.1)
    simp [queue, ne]
  · have le := served (g := g) found applied
    change queue w g ≤ queue p g - 15 at le
    rcases parent par with ⟨_, rfl⟩ | ⟨-, bound⟩ <;> split <;> omega

private theorem stays {i : Nat} (early : i < 32) (ok : processBlock c checks engine x b = .ok y)
    (empty : paymentAt x g i = .empty) : paymentAt y g i = .empty := by
  have preserves : ∀ {a d : BeaconState Preset.mainnet f}, PaymentWrites a d g →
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

private def count (mark : Nat → Bool) := ((List.range 32).filter mark).length

-- Only a settlement at migration can supply extra credit, one unit per cleared position.
private def Budget (c : Config) (first : ForkedBeaconState Preset.mainnet)
    (x : BeaconState Preset.mainnet f) (g : .glamsterdam ≤ f) (n : Nat) :=
  ∃ mark : Nat → Bool, (∀ i < 32, mark i → paymentAt x g i = .empty) ∧
    (count mark = 0 ∨ first.fork < .pq ∧ .pq ≤ f ∧ getCurrentEpoch x = c.PQ_FORK_EPOCH) ∧
    queue x g ≤ 32 + count mark - 14 * n

private theorem disjoint (s : List Nat) (p q : Nat → Bool)
    (h : ∀ i ∈ s, p i → q i = false) :
    (s.filter p).length + (s.filter q).length ≤ s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have := ih fun j hj => h j (by simp [hj])
    have head := h i (by simp)
    cases hp : p i <;> cases hq : q i <;> simp [hp, hq] at head ⊢ <;> omega

private theorem rotate {n : Nat} (budget : Budget c first x g n) (enough : 3 ≤ n)
    (paid : processBuilderPendingPayments x g = .ok y) : queue y g ≤ 32 := by
  obtain ⟨mark, clear, -, bound⟩ := budget
  obtain ⟨quorum, found, added, -⟩ := processBuilderPendingPayments_spec paid
  have pos := getBuilderPaymentQuorumThreshold_pos paymentQuorumPositive_presets.1 found
  have slots := disjoint (List.range 32) mark (fun i => decide (quorum ≤ (paymentAt x g i).weight))
    (fun i hi marked => by
      rw [clear i (List.mem_range.mp hi) marked]
      exact decide_eq_false (UInt64.not_le.mpr pos))
  have size := congrArg List.length added
  rw [releasedPayments_eq_map, show Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 from rfl] at size
  simp only [queue, count, List.length_range, Array.length_toList, List.length_append,
    List.length_map] at slots size bound ⊢
  omega

private theorem migrate {a : BeaconState Preset.mainnet .hegota}
    {d : BeaconState Preset.mainnet .pq}
    (before : first.fork < .pq) (epoch : getCurrentEpoch d = c.PQ_FORK_EPOCH)
    (small : queue a (by decide) ≤ 32) {ps : BuilderPendingPayments Preset.mainnet}
    (shift : a.builderPendingPayments (by decide) = shiftPayments ps)
    (ok : upgradeToPq c a = .ok d) : Budget c first d (by decide) 0 := by
  obtain ⟨q, -, add⟩ := upgradeToPq_builderPendingWithdrawals ok
  let pays := settlesAtPq a ((getBuilderPqRegistrations a).map (·.builderPubkey)) q
  refine ⟨pays ∘ paymentAt a (by decide), ?_, .inr ⟨before, by decide, epoch⟩, ?_⟩
  · intro i hi settled
    have lt : i < 2 * Preset.mainnet.SLOTS_PER_EPOCH.toNat := by change i < 64; omega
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
        (List.range 32).map (paymentAt a (by decide)) ++ List.replicate 32 .empty := by
      rw [shift, shiftPayments_elements_toList]
      congr 1
      apply List.ext_getElem (by simp; rfl)
      intro i _ inside
      simp only [List.length_map, List.length_range] at inside
      rw [List.getElem_drop, Vector.getElem_toList, List.getElem_map, List.getElem_range,
        paymentAt_of_lt (by change i < 64; omega), shift, getElem_shiftPayments_early _ inside]
      simp only [Nat.add_comm i]; rfl
    have size := congrArg List.length add
    have no : pays .empty = false := rfl
    dsimp only [pays] at no ⊢
    rw [list, List.filter_append, List.filter_replicate, no, List.filter_map] at size
    simp only [queue, count, Array.length_toList, List.length_append, List.length_map,
      Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero] at small size ⊢
    omega

private def Fresh (c : Config) (first z : ForkedBeaconState Preset.mainnet) :=
  ∃ g : .glamsterdam ≤ z.fork,
    (first.fork ≤ z.fork ∧ queue z.state g ≤ 32 ∧
      ∃ ps, z.state.builderPendingPayments g = shiftPayments ps) ∨
    (.pq ≤ z.fork ∧ Budget c first z.state g 0)

private theorem upgrades (le : first.fork ≤ f) (small : queue x g ≤ 32)
    {ps} (shift : x.builderPendingPayments g = shiftPayments ps)
    (ok : processUpgrades c checks ⟨f, x⟩ = .ok z) : ∃ h, Budget c first z.state h 0 := by
  have fresh : Fresh c first z := by
    refine processUpgrades_induction_due (property := Fresh c first) ?_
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
      dsimp only [Fresh]
      obtain ⟨early, rest⟩ := held.resolve_right (fun h => absurd h.1 (by decide))
      exact ⟨by decide, .inl ⟨Nat.le_trans early (by decide), rest⟩⟩
    case hegota =>
      have dueNow := epoch post.property
      obtain ⟨d, pq, rfl⟩ := step
      dsimp only [Fresh] at same ⊢
      obtain ⟨early, bound, _, moved⟩ := held.resolve_right (fun h => absurd h.1 (by decide))
      exact ⟨by decide, .inr ⟨by decide, migrate (Nat.lt_of_le_of_lt early (by decide))
        (by rw [getCurrentEpoch, same]; exact dueNow) bound moved pq⟩⟩
    all_goals cases step
  obtain ⟨h, ⟨-, bound, -⟩ | ⟨-, budget⟩⟩ := fresh
  · exact ⟨h, fun _ => false, by simp, .inl rfl, bound⟩
  · exact ⟨h, budget⟩

private def hits (e : Epoch) {a d : ForkedBeaconState Preset.mainnet}
    (step : Step c checks a d) : List Slot :=
  if getCurrentEpoch a.state = e then match step with
    | .slot _ => []
    | @Step.block _ _ _ f x _ _ signed _ _ =>
      if g : .glamsterdam ≤ f then
        if (signed.message.body.signedExecutionPayloadBid g).message.parentBlockHash =
          (x.latestExecutionPayloadBid g).blockHash then [x.slot] else []
      else []
  else []

private theorem future (r : Run c checks first z) {e : Epoch}
    (lt : getCurrentEpoch z.state < e) :
    r.stepList (hits e) = [] := by
  induction r with
  | nil => rfl
  | snoc r step ih =>
    have earlier := UInt64.lt_of_le_of_lt step.chainStep.currentEpoch_le lt
    simp [Run.stepList, ih earlier, hits, UInt64.ne_of_lt earlier]

-- The initial empty queue needs no service, even for a partial first epoch.
private def credit (r : Run c checks first z) (e : Epoch) :=
  (r.stepList (hits e)).length + if getCurrentEpoch first.state = e then 3 else 0

private theorem along (r : Run c checks first z) (start : .glamsterdam ≤ first.fork)
    (empty : queue first.state start = 0)
    (service : ∀ e, getCurrentEpoch first.state < e → e < getCurrentEpoch z.state →
      3 ≤ (r.stepList (hits e)).length) :
    ∃ h, Budget c first z.state h (credit r (getCurrentEpoch z.state)) := by
  induction r with
  | nil => exact ⟨start, fun _ => false, by simp, .inl rfl, by rw [empty]; omega⟩
  | @snoc mid last r step ih =>
    have mono := currentEpoch_le_of_chainSteps r.chainSteps
    have le := fork_le_of_chainSteps r.chainSteps
    obtain ⟨g, budget⟩ := ih fun e lo hi => by
      have n := service e lo (UInt64.lt_of_lt_of_le hi step.chainStep.currentEpoch_le)
      simpa [Run.stepList, hits, (UInt64.ne_of_lt hi).symm] using n
    cases step with
    | @block f x y engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      have ok := run.processedOk
      have same : getCurrentEpoch run.result = getCurrentEpoch x := by
        rw [getCurrentEpoch, getCurrentEpoch, (frame_processBlock ok).slot]
      obtain ⟨mark, clear, atFork, bound⟩ := budget
      refine ⟨g, mark, fun i hi m => stays hi ok (clear i hi m), ?_, ?_⟩
      · rw [same]; exact atFork
      · change queue run.processed g ≤ _
        have drop := blockQueue g ok
        simp only [credit, same, Run.stepList, hits, g, ↓reduceDIte, ↓reduceIte,
          List.length_append] at bound ⊢
        split <;> rename_i h <;> simp [h] at drop ⊢ <;> omega
    | slot ok =>
      obtain ⟨next, advanced, upgradesOk⟩ := bind_ok_iff.mp ok
      obtain ⟨slot, _, sum, -, cache, ⟨inside, rfl⟩ | ⟨endEpoch, p, paid, -, pre, pay, post⟩⟩ :=
        advanceSlot_builderSplit (gloas := g) advanced
      · rw [processUpgrades_of_not_due (upgradeDue_of_not_first inside)] at upgradesOk
        cases upgradesOk
        have same : computeEpochAtSlot Preset.mainnet slot = getCurrentEpoch mid.state := by
          rw [← UInt64.toNat_inj, getCurrentEpoch_toNat, computeEpochAtSlot, UInt64.toNat_div]
          exact nextSlot_epoch_of_inside sum inside
        refine ⟨g, ?_⟩
        simpa only [Budget, queue, paymentAt, credit, Run.stepList, hits, ite_self, List.append_nil,
          cache.payments, cache.withdrawals, getCurrentEpoch, same] using! budget
      · have crossing : getCurrentEpoch mid.state < getCurrentEpoch last.state := by
          rw [UInt64.lt_iff_toNat_lt, getCurrentEpoch_toNat, getCurrentEpoch_toNat,
            processUpgrades_slot upgradesOk, post.slot]
          exact (nextSlot_epoch_of_boundary sum endEpoch).symm ▸ Nat.lt_succ_self _
        have enough : 3 ≤ credit r (getCurrentEpoch mid.state) := by
          unfold credit
          split
          · exact Nat.le_add_left ..
          · have := service _ (UInt64.lt_of_le_of_ne mono ‹_›) crossing
            simpa [Run.stepList, hits] using this
        have small := rotate (x := p) (c := c) (first := first) (by
          simpa only [Budget, queue, paymentAt, pre.withdrawals, cache.withdrawals,
            pre.payments, cache.payments, getCurrentEpoch, pre.slot, cache.slot] using budget)
          enough pay
        obtain ⟨_, -, -, moved⟩ := processBuilderPendingPayments_spec pay
        simp [credit, Run.stepList, hits, future r crossing,
          UInt64.ne_of_lt (UInt64.lt_of_le_of_lt mono crossing)]
        exact upgrades (g := g) le (by rw [queue, post.withdrawals]; exact small)
          (by rw [post.payments]; exact moved) upgradesOk

/-- With three full parents per complete epoch the mainnet queue recovers at the next boundary. -/
theorem builderPendingWithdrawals_size_le_of_fullParents {config : Config}
    {checks : SignatureChecks}
    -- The run records both slots and signed blocks.
    {first last : ForkedBeaconState Preset.mainnet} (run : Run config checks first last)
    -- Builder withdrawals exist from Gloas on.
    (start : .glamsterdam ≤ first.fork)
    -- The Gloas upgrade supplies this initial queue.
    (empty : (first.state.builderPendingWithdrawals start).data.size = 0)
    -- Three distinct slots in each complete epoch have bids building on the parent payload.
    (service : ∀ e : Epoch, getCurrentEpoch first.state < e → e < getCurrentEpoch last.state →
      ∃ slots : Finset Slot, slots.card = 3 ∧
        ∀ s ∈ slots, ∃ (fork : Base.Fork) (g : .glamsterdam ≤ fork)
          (x y : BeaconState Preset.mainnet fork) (engine : ExecutionEngine Preset.mainnet fork)
          (signed : SignedBeaconBlock Preset.mainnet fork)
          (due : upgradeDue config ⟨fork, x⟩ = false)
          (ok : applySignedBlock config checks engine x signed true = .ok y),
          run.Contains (.block engine signed due ok) ∧ x.slot = s ∧ getCurrentEpoch x = e ∧
          (signed.message.body.signedExecutionPayloadBid g).message.parentBlockHash =
            (x.latestExecutionPayloadBid g).blockHash) :
    -- Only the epoch in which the run enters PQ gets a second batch.
    (last.state.builderPendingWithdrawals
      (Nat.le_trans start (fork_le_of_chainSteps run.chainSteps))).data.size ≤
      if first.fork < .pq ∧ .pq ≤ last.fork ∧ getCurrentEpoch last.state = config.PQ_FORK_EPOCH
      then 64 else 32 := by
  obtain ⟨g, mark, -, atFork, bound⟩ := along run start empty fun e lo hi => by
    obtain ⟨slots, card, each⟩ := service e lo hi
    rw [← card]
    refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
    intro s hs
    obtain ⟨_, g, _, _, _, _, _, _, member, rfl, epoch, full⟩ := each s hs
    exact List.mem_toFinset.mpr (Run.mem_stepList_of_contains (hits e) member
      (by simp [hits, g, epoch, full]))
  have le : count mark ≤ 32 := by simpa [count] using List.length_filter_le mark (List.range 32)
  unfold queue at bound
  split
  · omega
  · rw [atFork.resolve_right ‹_›] at bound; omega

end EthLib.Consensus
