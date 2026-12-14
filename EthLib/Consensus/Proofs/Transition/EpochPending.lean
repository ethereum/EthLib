module

public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Transition.EpochPending

/-!
# Proofs: the pending deposits of an epoch

A pass reads a prefix of the queue, applies some of it in order, and postpones the others.

A pass postpones exactly the deposits it reads whose validator exits and is not withdrawn:

- The validator is the first with the key of the deposit, at the start of the pass.
- It exits when its exit epoch is before the far future.
- It is withdrawn when its withdrawable epoch is before the next epoch.

The step keeps one balance for each validator.

It never raises the balances plus the amounts in the queue.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- A pass that starts within the churn available credits no more than that churn inside it. -/
theorem passPendingDeposits_processed_le {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available : Gwei} :
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits = .ok pass →
      processed ≤ available → pass.1.processed ≤ available
  | [], _, _, _, _, _, computed, within => by
    simp only [passPendingDeposits, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact within
  | deposit :: rest, state, processed, count, postponed, pass, computed, within => by
    unfold passPendingDeposits at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
      exact within
    split at computed
    · cases computed
    split at computed
    · split at computed
      · cases computed
      split at computed
      · cases computed
      cases computed
      exact passPendingDeposits_processed_le (deposits := rest) ‹_› within
    split at computed
    · split at computed
      · cases computed
      cases computed
      exact passPendingDeposits_processed_le (deposits := rest) ‹_› within
    split at computed
    · cases computed
    split at computed
    · cases computed
      exact within
    rename_i fits
    split at computed
    · cases computed
    split at computed
    · cases computed
    cases computed
    exact passPendingDeposits_processed_le (deposits := rest) ‹_›
      (UInt64.not_lt.mp fits)

/-- A deposit keeps, at each epoch and key, the two tests of the validator with that key.

They ask whether it exits and whether it is withdrawn.

A new validator neither exits nor is withdrawn, as for a key that no validator has. -/
theorem depositTargetStatus_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    depositTargetStatus after = depositTargetStatus state := by
  funext nextEpoch pubkey
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · rfl
  · simp only [depositTargetStatus, getValidator, increaseBalance_validators raised]
  · have pushed := addValidatorToRegistry_validators_eq_push added
    -- The new validator has no exit before the far future, and no epoch passes the far future.
    have far : ¬FAR_FUTURE_EPOCH < nextEpoch := by
      rw [UInt64.lt_iff_toNat_lt]
      have := nextEpoch.toNat_lt
      have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      omega
    have small := addValidatorToRegistry_size_lt added
    simp only [depositTargetStatus, getValidator, pushed, Array.findIdx?_push]
    cases found : state.validators.data.findIdx? (·.pubkey == pubkey) with
    | some position =>
      -- The validator found before keeps its position, below the new one.
      obtain ⟨below, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
      simp only [Option.some_or, bind, Except.bind]
      cases converted : liftArith (ofNatChecked position) with
      | error _ => rfl
      | ok index =>
        simp only [getElem?_toNat_eq_of_ofNatChecked (mapError_ok_iff.mp converted),
          Array.getElem?_push_lt below, Array.getElem?_eq_getElem below]
    | none =>
      simp only [Option.none_or]
      by_cases key : deposit.pubkey = pubkey
      · simp [getValidatorFromDeposit, key, far, ofNatChecked_of_lt small, liftArith,
          Except.mapError, bind, Except.bind, pure, Except.pure, Nat.mod_eq_of_lt small]
      · simp [getValidatorFromDeposit, key]

/-- The status of a deposit target never fails on an index.

The validator found with the key is the one that the read at its converted index finds. -/
theorem depositTargetStatus_ne_indexOutOfRange (state : BeaconState preset fork)
    (nextEpoch : Epoch) (pubkey : Cryptography.Bls.BLSPubkey) (index : ValidatorIndex) :
    depositTargetStatus state nextEpoch pubkey ≠ .error (.indexOutOfRange index) := by
  unfold depositTargetStatus getValidator
  split
  · rename_i position found
    obtain ⟨inside, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    cases converted : ofNatChecked position with
    | error _ => simp [liftArith, Except.mapError, bind, Except.bind]
    | ok checked =>
      simp [liftArith, Except.mapError, bind, Except.bind,
        getElem?_toNat_eq_of_ofNatChecked converted, Array.getElem?_eq_getElem inside, pure,
        Except.pure]
  · simp [pure, Except.pure]

/-- In a registry of fewer than `2^64` validators, the two tests read the first with the key.

It exits when its exit epoch is below `2^64 - 1`, the far future.

It is withdrawn when its withdrawable epoch is below the next epoch.

A key that no validator has gives two false tests. -/
theorem depositTargetStatus_eq {state : BeaconState preset fork} {nextEpoch : Epoch}
    {pubkey : Cryptography.Bls.BLSPubkey} (small : state.validators.data.size < 2 ^ 64) :
    depositTargetStatus state nextEpoch pubkey =
      .ok (match state.validators.data.find? (·.pubkey == pubkey) with
        | some validator => (decide (validator.exitEpoch.toNat < 2 ^ 64 - 1),
            decide (validator.withdrawableEpoch.toNat < nextEpoch.toNat))
        | none => (false, false)) := by
  rw [Array.find?_eq_bind_findIdx?_getElem?]
  unfold depositTargetStatus getValidator
  cases found : state.validators.data.findIdx? (·.pubkey == pubkey) with
  | none => rfl
  | some position =>
    obtain ⟨inside, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have converted := ofNatChecked_of_lt (Nat.lt_trans inside small)
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    simp only [liftArith, converted, Except.mapError, bind, Except.bind,
      getElem?_toNat_eq_of_ofNatChecked converted, Array.getElem?_eq_getElem inside,
      Option.bind_some, pure, Except.pure, UInt64.lt_iff_toNat_lt, far]

/-- A status that succeeds is the two tests on the first validator with the key.

It exits when its exit epoch is below `2^64 - 1`, the far future.

It is withdrawn when its withdrawable epoch is below the next epoch.

A key that no validator has gives two false tests. -/
theorem depositTargetStatus_of_ok {state : BeaconState preset fork} {nextEpoch : Epoch}
    {pubkey : Cryptography.Bls.BLSPubkey} {status : Bool × Bool}
    (ok : depositTargetStatus state nextEpoch pubkey = .ok status) :
    status = (match state.validators.data.find? (·.pubkey == pubkey) with
        | some validator => (decide (validator.exitEpoch.toNat < 2 ^ 64 - 1),
            decide (validator.withdrawableEpoch.toNat < nextEpoch.toNat))
        | none => (false, false)) := by
  rw [Array.find?_eq_bind_findIdx?_getElem?]
  unfold depositTargetStatus getValidator at ok
  cases found : state.validators.data.findIdx? (·.pubkey == pubkey) with
  | none =>
    rw [found] at ok
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    simp [ok]
  | some position =>
    rw [found] at ok
    obtain ⟨inside, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    by_cases small : position < 2 ^ 64
    · have converted := ofNatChecked_of_lt small
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      simp only [liftArith, converted, Except.mapError, bind, Except.bind,
        getElem?_toNat_eq_of_ofNatChecked converted, Array.getElem?_eq_getElem inside,
        Option.bind_some, pure, Except.pure, UInt64.lt_iff_toNat_lt, far,
        Except.ok.injEq] at ok ⊢
      exact ok.symm
    · exfalso
      cases converted : ofNatChecked position with
      | error _ => simp [liftArith, converted, Except.mapError, bind, Except.bind] at ok
      | ok _ => exact small (ofNatChecked_ok_iff.mp converted).1

private theorem processPendingDeposits_pass_writes {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    ∃ nextEpoch churn available finalizedSlot pass pending carried,
      -- The pass reads the next epoch and the churn available.
      liftArith (addChecked (getCurrentEpoch state) 1) = .ok nextEpoch ∧
      -- From Gloas, the churn of deposits is the churn of activations alone.
      depositChurnLimitAtFork config state = .ok churn ∧
      -- The churn available is the churn left from the last epoch and the churn of deposits.
      liftArith (addChecked (state.depositBalanceToConsume electra) churn) = .ok available ∧
      -- The pass stops at a deposit that waits for the first slot of the finalized epoch.
      liftArith (computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch) =
        .ok finalizedSlot ∧
      passPendingDeposits config checks (depositWaits state finalizedSlot) nextEpoch available
          state 0 0 #[] (state.pendingDeposits electra).data.toList = .ok pass ∧
        after = { pass.1.state with
          pendingDeposits := fun _ => pending, depositBalanceToConsume := fun _ => carried } ∧
        -- The queue holds the deposits that the pass did not reach, then those it postponed.
        pending.data = pass.1.rest.toArray ++ pass.1.postponed ∧
        -- If the pass records that it reached the churn, the churn it did not use carries over.
        --
        -- Otherwise none carries over to the next epoch.
        carried.toNat =
          if pass.1.churnReached then available.toNat - pass.1.processed.toNat else 0 := by
  unfold processPendingDeposits at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' (split at computed <;> try cases computed)
  all_goals refine ⟨_, _, _, _, _, _, _, liftAccessor_ok.mp ‹_›, liftAccessor_ok.mp ‹_›,
    liftAccessor_ok.mp ‹_›, liftAccessor_ok.mp ‹_›, ‹_›, rfl, rfl, ?_⟩
  -- With the churn reached, the step subtracts the churn used, and else it carries none.
  · rename_i reached _ _ subtracted
    rw [ite_eq_left_of_eq_true _ _ (eq_true reached)]
    exact (subChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp subtracted))).2
  · rename_i unreached
    rw [ite_eq_right_of_eq_false _ _ (eq_false unreached)]
    rfl

/-- The pending deposits of an epoch end with a pass over the queue from its front. -/
theorem processPendingDeposits_pass {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    ∃ nextEpoch churn available finalizedSlot pass,
      -- The pass reads the next epoch.
      liftArith (addChecked (getCurrentEpoch state) 1) = .ok nextEpoch ∧
      -- From Gloas, the churn of deposits is the churn of activations alone.
      depositChurnLimitAtFork config state = .ok churn ∧
      -- The churn available is the churn left from the last epoch and the churn of deposits.
      liftArith (addChecked (state.depositBalanceToConsume electra) churn) = .ok available ∧
      -- A deposit waits while its slot is after the first slot of the finalized epoch.
      liftArith (computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch) =
        .ok finalizedSlot ∧
      passPendingDeposits config checks (depositWaits state finalizedSlot) nextEpoch available
          state 0 0 #[] (state.pendingDeposits electra).data.toList = .ok pass ∧
        -- The registry and the balances are those of the pass.
        after.validators = pass.1.state.validators ∧ after.balances = pass.1.state.balances ∧
        -- The queue holds the deposits that the pass did not reach, then those it postponed.
        (after.pendingDeposits electra).data = pass.1.rest.toArray ++ pass.1.postponed ∧
        -- If the pass records that it reached the churn, the churn it did not use carries over.
        --
        -- Otherwise none carries over to the next epoch.
        (after.depositBalanceToConsume electra).toNat =
          if pass.1.churnReached then available.toNat - pass.1.processed.toNat else 0 := by
  obtain ⟨nextEpoch, churn, available, finalizedSlot, pass, _, _, next, rate, budget, finalized,
    passed, rfl, pending, carried⟩ := processPendingDeposits_pass_writes computed
  exact ⟨nextEpoch, churn, available, finalizedSlot, pass, next, rate, budget, finalized,
    passed, rfl, rfl, pending, carried⟩

/-- Within the limit, ready deposits to exiting, unwithdrawn validators are postponed. -/
private theorem passPendingDeposits_prepend_exiting
    {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available : Gwei}
    {count : Nat} {postponed : Array PendingDeposit} {lead tail : List PendingDeposit}
    {pass : PendingDepositsPass preset fork}
    (targets : ∀ d ∈ lead, stop d = false ∧
      depositTargetStatus state nextEpoch d.pubkey = .ok (true, false))
    (within : count + lead.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    (suffix : (passPendingDeposits config checks stop nextEpoch available state 0
      (count + lead.length) (postponed ++ lead.toArray) tail).toOption.map Subtype.val =
        some pass) :
    (passPendingDeposits config checks stop nextEpoch available state 0 count postponed
      (lead ++ tail)).toOption.map Subtype.val = some pass := by
  induction lead generalizing count postponed with
  | nil =>
    have emptyRight : postponed ++ ([] : List PendingDeposit).toArray = postponed :=
      Array.append_empty
    rw [emptyRight] at suffix
    simpa only [List.length_nil, Nat.add_zero, List.nil_append] using suffix
  | cons deposit lead ih =>
    obtain ⟨ready, target⟩ := targets deposit (List.mem_cons_self ..)
    have nextCount : count + (deposit :: lead).length = count + 1 + lead.length := by
      simp only [List.length_cons]
      omega
    have pushed : postponed ++ (deposit :: lead).toArray =
        postponed.push deposit ++ lead.toArray := by
      apply Array.toList_inj.mp
      simp only [Array.toList_append, Array.toList_push]
      simp
    rw [nextCount] at within
    rw [nextCount, pushed] at suffix
    have below : count < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by omega
    have continued := ih (count := count + 1) (postponed := postponed.push deposit)
      (fun d hd => targets d (List.mem_cons_of_mem deposit hd)) within suffix
    obtain ⟨_, value, agrees⟩ := Option.map_eq_some_iff.mp continued
    have readSuffix := toOption_eq_some value
    change (passPendingDeposits config checks stop nextEpoch available state 0 count postponed
      (deposit :: (lead ++ tail))).toOption.map Subtype.val = some pass
    unfold passPendingDeposits
    simp only [bind, Except.bind, pure, Except.pure]
    rw [ite_eq_right (by simp [ready, Nat.not_le.mpr below])]
    simp [liftAccessor, Except.mapError, target, readSuffix, agrees, Except.toOption]

/-- A deposit beyond the churn stops the pass after a postponed prefix shorter than the limit.

The epoch credits nothing and moves the prefix behind the rest of the queue.

It carries over all the churn available. -/
theorem processPendingDeposits_carries_available_of_exiting_prefix_below_limit
    {electra : .pectra ≤ fork} {lead tail : List PendingDeposit} {deposit : PendingDeposit}
    {finalizedSlot : Slot} {churn available : Gwei}
    (computed : processPendingDeposits config checks state electra = .ok after)
    (queue : (state.pendingDeposits electra).data.toList = lead ++ deposit :: tail)
    (below : lead.length < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The slot is the first slot of the finalized epoch.
    (start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- Each deposit of the prefix does not wait, and its validator exits and is not withdrawn.
    (exiting : ∀ d ∈ lead, depositWaits state finalizedSlot d = false ∧
      depositTargetStatus state (getCurrentEpoch state + 1) d.pubkey = .ok (true, false))
    -- The next deposit does not wait, and no validator of its key exits or is withdrawn.
    (ready : depositWaits state finalizedSlot deposit = false)
    (active : depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey =
      .ok (false, false))
    -- The churn available is the churn left from the last epoch and the churn of deposits.
    (rate : depositChurnLimitAtFork config state = .ok churn)
    (budget : addChecked (state.depositBalanceToConsume electra) churn = .ok available)
    (exceeds : available < deposit.amount) :
    ∃ pending,
      -- Only the queue and the churn carried over change.
      after = { state with
        pendingDeposits := fun _ => pending, depositBalanceToConsume := fun _ => available } ∧
      pending.data = (deposit :: tail).toArray ++ lead.toArray := by
  obtain ⟨nextEpoch, readChurn, readAvailable, readSlot, pass, pending, carried, next, readRate,
    readBudget, finalized, passed, shape, queued, carriedEq⟩ :=
    processPendingDeposits_pass_writes computed
  -- The values that the step reads are those of the hypotheses.
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at next
  obtain rfl : nextEpoch = getCurrentEpoch state + 1 :=
    UInt64.toNat_inj.mp (next.2.trans (toNat_add_of_lt next.1).symm)
  obtain rfl : finalizedSlot = readSlot :=
    Except.ok.inj (start.symm.trans (mapError_ok_iff.mp finalized))
  obtain rfl : churn = readChurn := Except.ok.inj (rate.symm.trans readRate)
  obtain rfl : available = readAvailable :=
    Except.ok.inj (budget.symm.trans (mapError_ok_iff.mp readBudget))
  have total : addChecked (0 : Gwei) deposit.amount = .ok deposit.amount :=
    addChecked_ok_iff.mpr ⟨by simpa using deposit.amount.toNat_lt, by simp⟩
  have stopped : (passPendingDeposits config checks (depositWaits state finalizedSlot)
      (getCurrentEpoch state + 1) available state 0 lead.length lead.toArray
        (deposit :: tail)).toOption.map Subtype.val =
        some ⟨state, deposit :: tail, lead.toArray, 0, true⟩ := by
    unfold passPendingDeposits
    simp only [bind, Except.bind, pure, Except.pure]
    rw [ite_eq_right (by simp [ready, Nat.not_le.mpr below])]
    simp [liftAccessor, liftArith, Except.mapError, active, total, exceeds, Except.toOption]
  have known := passPendingDeposits_prepend_exiting (config := config) (checks := checks)
    (available := available) (tail := deposit :: tail)
    (count := 0) (postponed := #[]) (pass := ⟨state, deposit :: tail, lead.toArray, 0, true⟩)
    exiting (by simpa using Nat.le_of_lt below)
    (by
      rw [show #[] ++ lead.toArray = lead.toArray from Array.empty_append, Nat.zero_add]
      exact stopped)
  have readPass := congrArg (fun e => e.toOption.map Subtype.val) passed
  have sameQueue := congrArg (fun deposits => (passPendingDeposits config checks
    (depositWaits state finalizedSlot) (getCurrentEpoch state + 1) available state 0 0 #[]
      deposits).toOption.map Subtype.val) queue
  have same := Option.some.inj (readPass.symm.trans (sameQueue.trans known))
  have all : carried = available := UInt64.toNat_inj.mp (by simpa [same] using carriedEq)
  exact ⟨pending, by rw [shape, same, all], by rw [queued, same]⟩

/-- After exactly the per-epoch limit of postponed deposits, the epoch credits nothing.

The epoch moves the prefix behind the rest of the queue and carries over no churn. -/
theorem processPendingDeposits_carries_zero_of_exiting_prefix_at_limit
    {electra : .pectra ≤ fork} {lead tail : List PendingDeposit} {finalizedSlot : Slot}
    (computed : processPendingDeposits config checks state electra = .ok after)
    (queue : (state.pendingDeposits electra).data.toList = lead ++ tail)
    (limit : lead.length = preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The slot is the first slot of the finalized epoch.
    (start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- Each deposit of the prefix does not wait, and its validator exits and is not withdrawn.
    (exiting : ∀ d ∈ lead, depositWaits state finalizedSlot d = false ∧
      depositTargetStatus state (getCurrentEpoch state + 1) d.pubkey = .ok (true, false)) :
    ∃ pending,
      -- Only the queue and the churn carried over change, and none carries over.
      after = { state with
        pendingDeposits := fun _ => pending, depositBalanceToConsume := fun _ => 0 } ∧
      pending.data = tail.toArray ++ lead.toArray := by
  obtain ⟨nextEpoch, _, available, readSlot, pass, pending, carried, next, _, _, finalized,
    passed, shape, queued, carriedEq⟩ := processPendingDeposits_pass_writes computed
  -- The values that the step reads are those of the hypotheses.
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at next
  obtain rfl : nextEpoch = getCurrentEpoch state + 1 :=
    UInt64.toNat_inj.mp (next.2.trans (toNat_add_of_lt next.1).symm)
  obtain rfl : finalizedSlot = readSlot :=
    Except.ok.inj (start.symm.trans (mapError_ok_iff.mp finalized))
  -- The pass postpones the whole prefix, then stops at the limit or at the end of the queue.
  have stopped : (passPendingDeposits config checks (depositWaits state finalizedSlot)
      (getCurrentEpoch state + 1) available state 0 lead.length lead.toArray tail).toOption.map
        Subtype.val = some ⟨state, tail, lead.toArray, 0, false⟩ := by
    cases tail with
    | nil => rfl
    | cons _ _ =>
      unfold passPendingDeposits
      simp only [bind, Except.bind, pure, Except.pure]
      rw [ite_eq_left (by simp [limit])]
      rfl
  have known := passPendingDeposits_prepend_exiting (config := config) (checks := checks)
    (available := available) (tail := tail) (count := 0) (postponed := #[])
    (pass := ⟨state, tail, lead.toArray, 0, false⟩) exiting (by omega)
    (by
      rw [show #[] ++ lead.toArray = lead.toArray from Array.empty_append, Nat.zero_add]
      exact stopped)
  have readPass := congrArg (fun e => e.toOption.map Subtype.val) passed
  have sameQueue := congrArg (fun deposits => (passPendingDeposits config checks
    (depositWaits state finalizedSlot) (getCurrentEpoch state + 1) available state 0 0 #[]
      deposits).toOption.map Subtype.val) queue
  have same := Option.some.inj (readPass.symm.trans (sameQueue.trans known))
  have none : carried = 0 := UInt64.toNat_inj.mp (by simpa [same] using carriedEq)
  exact ⟨pending, by rw [shape, same, none], by rw [queued, same]⟩

/-- The pending deposits of an epoch leave a queue at most as long as before. -/
theorem processPendingDeposits_size_le {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    (after.pendingDeposits electra).data.size ≤ (state.pendingDeposits electra).data.size := by
  obtain ⟨_, _, _, _, pass, _, _, _, _, passed, _, _, queue, _⟩ :=
    processPendingDeposits_pass computed
  have fits := pass.2
  simp only [Array.size_empty, Nat.add_zero, Array.length_toList] at fits
  rw [queue, Array.size_append, List.size_toArray]
  exact fits

/-- A found pair of tests is two false tests exactly when neither test holds. -/
private theorem some_beq_false_false {status : Bool × Bool} :
    (some status == some (false, false)) = (!status.1 && !status.2) := by
  cases status with
  | mk exited withdrawn => cases exited <;> cases withdrawn <;> rfl

/-- A found pair of tests is a true test then a false test exactly when only the first holds. -/
private theorem some_beq_true_false {status : Bool × Bool} :
    (some status == some (true, false)) = (status.1 && !status.2) := by
  cases status with
  | mk exited withdrawn => cases exited <;> cases withdrawn <;> rfl

/-- What a pass does with `read`, the deposits that it reads.

They are a prefix of its deposits, at most what the limit per epoch still allows.

It applies `applied` in order, and postpones `moved` in order, and the two make up `read`.

It reads no deposit for which `stop` is true.

The churn that it uses grows by the amount of each deposit it reads that takes churn.

`moved` holds exactly the deposits of `read` whose validator exits and is not withdrawn.

`applied` holds the others. -/
structure PassPendingDepositsFacts (config : Config) (checks : SignatureChecks)
    (stop : PendingDeposit → Bool) (nextEpoch : Epoch) (available : Gwei)
    (state : BeaconState preset fork) (processed : Gwei) (count : Nat)
    (postponed : Array PendingDeposit) (deposits : List PendingDeposit)
    (pass : PendingDepositsPass preset fork) (read applied moved : List PendingDeposit) : Prop where
  -- The deposits read are a prefix of the deposits of the pass.
  split : deposits = read ++ pass.rest
  pushed : pass.postponed.toList = postponed.toList ++ moved
  -- The deposits read are at most what the limit per epoch still allows.
  bounded : read.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat - count
  appliedSublist : applied.Sublist read
  movedSublist : moved.Sublist read
  perm : (applied ++ moved).Perm read
  applies : applied.foldlM (applyPendingDeposit config checks) state = .ok pass.state
  -- It reads no deposit for which `stop` is true.
  noneStop : ∀ deposit ∈ read, stop deposit = false
  -- If deposits remain, it stopped at one for which `stop` is true, or at the limit per epoch.
  --
  -- Otherwise that deposit takes churn, and it would take more than the churn available.
  --
  -- After the deposits it applied, no validator with its key exits or is withdrawn.
  --
  -- The pass records that it reached the churn.
  stops : ∀ deposit tail, pass.rest = deposit :: tail →
    stop deposit = true ∨ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ count + read.length ∨
      (depositTargetStatus pass.state nextEpoch deposit.pubkey = .ok (false, false) ∧
        available.toNat < pass.processed.toNat + deposit.amount.toNat ∧ pass.churnReached = true)
  -- In every other case it records that it did not reach the churn.
  reached : pass.churnReached = true →
    ∃ deposit tail, pass.rest = deposit :: tail ∧ stop deposit = false ∧
      count + read.length < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
  -- The churn that it uses grows by the amount of each deposit it reads that takes churn.
  --
  -- Those are the deposits whose validator at the start of the pass neither exits nor is withdrawn.
  --
  -- The churn grows by nothing else.
  used : pass.processed.toNat = processed.toNat + pendingAmount (read.filter fun deposit =>
      (depositTargetStatus state nextEpoch deposit.pubkey).toOption == some (false, false))
  -- `applied` holds the deposits of `read` that are not in `moved`.
  appliedFilter : applied = read.filter fun deposit =>
      (depositTargetStatus state nextEpoch deposit.pubkey).toOption != some (true, false)
  -- `moved` holds exactly the deposits of `read` whose validator exits and is not withdrawn.
  --
  -- As for the churn, the validators are those at the start of the pass.
  movedFilter : moved = read.filter fun deposit =>
      (depositTargetStatus state nextEpoch deposit.pubkey).toOption == some (true, false)
  -- The tests of a deposit that the pass reads succeed, so the filters may read them as options.
  statusOk : ∀ deposit ∈ read, ∃ status,
    depositTargetStatus state nextEpoch deposit.pubkey = .ok status

/-- A pass reads a prefix of its deposits, applies some of them and postpones the others.

It also counts its churn.

It postpones exactly those it reads whose validator exits and is not withdrawn. -/
theorem passPendingDeposits_applied {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available : Gwei} :
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits = .ok pass →
      ∃ read applied moved : List PendingDeposit,
        PassPendingDepositsFacts config checks stop nextEpoch available state processed count
          postponed deposits pass.1 read applied moved
  | [], _, _, _, _, _, computed => by
    simp only [passPendingDeposits, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨[], [], [], rfl, by simp, by simp, List.nil_sublist _, List.nil_sublist _,
      List.Perm.refl _, rfl, by simp, by simp, by simp, by simp [pendingAmount],
      rfl, rfl, by simp⟩
  | deposit :: rest, state, processed, count, postponed, pass, computed => by
    unfold passPendingDeposits at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · rename_i stopped
      cases computed
      refine ⟨[], [], [], rfl, by simp, by simp, List.nil_sublist _, List.nil_sublist _,
        List.Perm.refl _, rfl, by simp, ?_, by simp, by simp [pendingAmount],
        rfl, rfl, by simp⟩
      rintro _ _ ⟨⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at stopped
      exact stopped.imp_right Or.inl
    rename_i continues
    -- The pass reads this deposit, so `stop` is false there and the count is below the limit.
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true,
      Nat.not_le] at continues
    obtain ⟨reads, below⟩ := continues
    split at computed
    · cases computed
    rename_i status found
    -- The pass reads the two tests of the validator with the key of the deposit.
    have known : (depositTargetStatus state nextEpoch deposit.pubkey).toOption = some status := by
      simp [liftAccessor_ok.mp found, Except.toOption]
    split at computed
    · rename_i isWithdrawn
      split at computed
      · cases computed
      rename_i step
      split at computed
      · cases computed
      cases computed
      obtain ⟨read, applied, moved, facts⟩ := passPendingDeposits_applied (deposits := rest) ‹_›
      have within := facts.bounded
      -- A deposit credited outside the churn does not wait.
      have notMoved :
          (some status == some (true, false)) = false := by
        rw [some_beq_true_false]; simp [isWithdrawn]
      refine ⟨deposit :: read, deposit :: applied, moved,
        { split := congrArg (deposit :: ·) facts.split
          pushed := facts.pushed
          bounded := by simp only [List.length_cons]; omega
          appliedSublist := facts.appliedSublist.cons_cons _
          movedSublist := facts.movedSublist.cons _
          perm := facts.perm.cons deposit
          applies := ?_
          noneStop := List.forall_mem_cons.mpr ⟨reads, facts.noneStop⟩
          stops := fun _ _ head => (facts.stops _ _ head).imp_right
            (Or.imp_left (by simp only [List.length_cons]; omega))
          reached := fun flagged => (facts.reached flagged).imp fun _ =>
            .imp fun _ ⟨front, unstopped, under⟩ =>
              ⟨front, unstopped, by simp only [List.length_cons]; omega⟩
          used := ?_
          appliedFilter := ?_
          movedFilter := ?_
          statusOk := List.forall_mem_cons.mpr ⟨⟨status, liftAccessor_ok.mp found⟩, by
            rw [← depositTargetStatus_applyPendingDeposit step]
            exact facts.statusOk⟩ }⟩
      · simp only [List.foldlM_cons, bind, Except.bind, step]
        exact facts.applies
      all_goals
        -- The rest of the pass tests the state after the deposit, which keeps both tests per key.
        have kept := depositTargetStatus_applyPendingDeposit step
      · have used := facts.used
        rw [kept] at used
        -- A deposit credited outside the churn takes none of it.
        have outside :
            (some status == some (false, false)) = false := by
          rw [some_beq_false_false]; simp [isWithdrawn]
        simp only [List.filter_cons, known, outside, Bool.false_eq_true, ↓reduceIte, used]
      · have filtered := facts.appliedFilter
        rw [kept] at filtered
        simp only [List.filter_cons, known, bne, notMoved, Bool.not_false, ↓reduceIte, filtered]
      · have filtered := facts.movedFilter
        rw [kept] at filtered
        simp only [List.filter_cons, known, notMoved, Bool.false_eq_true, ↓reduceIte, filtered]
    rename_i notWithdrawn
    split at computed
    · rename_i isExited
      split at computed
      · cases computed
      cases computed
      obtain ⟨read, applied, moved, facts⟩ := passPendingDeposits_applied (deposits := rest) ‹_›
      have within := facts.bounded
      -- Its validator exits and is not withdrawn, so the deposit waits.
      have isMoved :
          (some status == some (true, false)) = true := by
        simp only [Bool.not_eq_true] at notWithdrawn
        rw [some_beq_true_false]; simp [isExited, notWithdrawn]
      refine ⟨deposit :: read, applied, deposit :: moved,
        { split := congrArg (deposit :: ·) facts.split
          pushed := ?_
          bounded := by simp only [List.length_cons]; omega
          appliedSublist := facts.appliedSublist.cons _
          movedSublist := facts.movedSublist.cons_cons _
          perm := List.perm_middle.trans (facts.perm.cons deposit)
          applies := facts.applies
          noneStop := List.forall_mem_cons.mpr ⟨reads, facts.noneStop⟩
          stops := fun _ _ head => (facts.stops _ _ head).imp_right
            (Or.imp_left (by simp only [List.length_cons]; omega))
          reached := fun flagged => (facts.reached flagged).imp fun _ =>
            .imp fun _ ⟨front, unstopped, under⟩ =>
              ⟨front, unstopped, by simp only [List.length_cons]; omega⟩
          used := ?_
          appliedFilter := ?_
          movedFilter := ?_
          statusOk := List.forall_mem_cons.mpr
            ⟨⟨status, liftAccessor_ok.mp found⟩, facts.statusOk⟩ }⟩
      · -- The deposit waits after those that earlier steps postponed.
        rw [facts.pushed, Array.toList_push, List.append_assoc]
        rfl
      · have used := facts.used
        -- A deposit postponed takes no churn.
        have outside :
            (some status == some (false, false)) = false := by
          rw [some_beq_false_false]; simp [isExited]
        simp only [List.filter_cons, known, outside, Bool.false_eq_true, ↓reduceIte, used]
      · have filtered := facts.appliedFilter
        simp only [List.filter_cons, known, bne, isMoved, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, filtered]
      · have filtered := facts.movedFilter
        simp only [List.filter_cons, known, isMoved, ↓reduceIte, filtered]
    rename_i notExited
    simp only [Bool.not_eq_true] at notWithdrawn notExited
    split at computed
    · cases computed
    rename_i total checked
    have sum := (addChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp checked))).2
    -- The deposit takes churn, since neither test of its validator held.
    have inside :
        (some status == some (false, false)) = true := by
      rw [some_beq_false_false]; simp [notExited, notWithdrawn]
    split at computed
    · rename_i over
      cases computed
      -- The deposit does not fit in the churn available.
      have beyond : available.toNat < processed.toNat + deposit.amount.toNat := by
        have := UInt64.lt_iff_toNat_lt.mp over
        omega
      refine ⟨[], [], [], rfl, by simp, by simp, List.nil_sublist _, List.nil_sublist _,
        List.Perm.refl _, rfl, by simp, ?_,
        fun _ => ⟨deposit, rest, rfl, reads, by simpa using below⟩,
        by simp [pendingAmount], rfl, rfl, by simp⟩
      rintro _ _ ⟨⟩
      exact Or.inr (Or.inr ⟨(liftAccessor_ok.mp found).trans
        (congrArg _ (Prod.ext notExited notWithdrawn)), beyond, rfl⟩)
    split at computed
    · cases computed
    rename_i step
    split at computed
    · cases computed
    cases computed
    obtain ⟨read, applied, moved, facts⟩ := passPendingDeposits_applied (deposits := rest) ‹_›
    have within := facts.bounded
    -- The deposit takes churn, so it does not wait.
    have notMoved :
        (some status == some (true, false)) = false := by
      rw [some_beq_true_false]; simp [notExited]
    refine ⟨deposit :: read, deposit :: applied, moved,
      { split := congrArg (deposit :: ·) facts.split
        pushed := facts.pushed
        bounded := by simp only [List.length_cons]; omega
        appliedSublist := facts.appliedSublist.cons_cons _
        movedSublist := facts.movedSublist.cons _
        perm := facts.perm.cons deposit
        applies := ?_
        noneStop := List.forall_mem_cons.mpr ⟨reads, facts.noneStop⟩
        stops := fun _ _ head => (facts.stops _ _ head).imp_right
          (Or.imp_left (by simp only [List.length_cons]; omega))
        reached := fun flagged => (facts.reached flagged).imp fun _ =>
          .imp fun _ ⟨front, unstopped, under⟩ =>
            ⟨front, unstopped, by simp only [List.length_cons]; omega⟩
        used := ?_
        appliedFilter := ?_
        movedFilter := ?_
        statusOk := List.forall_mem_cons.mpr ⟨⟨status, liftAccessor_ok.mp found⟩, by
          rw [← depositTargetStatus_applyPendingDeposit step]
          exact facts.statusOk⟩ }⟩
    · simp only [List.foldlM_cons, bind, Except.bind, step]
      exact facts.applies
    all_goals
      -- The rest of the pass tests the state after the deposit, which keeps both tests at each key.
      have kept := depositTargetStatus_applyPendingDeposit step
    · have used := facts.used
      rw [kept] at used
      simp only [List.filter_cons, known, inside, ↓reduceIte, pendingAmount, List.map_cons,
        List.sum_cons] at used ⊢
      omega
    · have filtered := facts.appliedFilter
      rw [kept] at filtered
      simp only [List.filter_cons, known, bne, notMoved, Bool.not_false, ↓reduceIte, filtered]
    · have filtered := facts.movedFilter
      rw [kept] at filtered
      simp only [List.filter_cons, known, notMoved, Bool.false_eq_true, ↓reduceIte, filtered]

/-- A reflexive, transitive relation holds across a pass over the pending deposits.

It must hold across each deposit that the pass applies. -/
theorem passPendingDeposits_of
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    (admit : ∀ {s t} {d : PendingDeposit},
      applyPendingDeposit config checks s d = .ok t → R s t)
    {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available : Gwei}
    {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
    {count : Nat} {postponed : Array PendingDeposit} {pass}
    (computed : passPendingDeposits config checks stop nextEpoch available state processed count
      postponed deposits = .ok pass) : R state pass.1.state := by
  obtain ⟨_, _, _, facts⟩ := passPendingDeposits_applied computed
  exact foldlM_ok_invariant (R state) (fun _ _ _ prior ok => trans prior (admit ok)) (refl _)
    facts.applies

/-- The pending-deposit step preserves a relation through the pass and its final write. -/
theorem processPendingDeposits_of
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    (admit : ∀ {s t} {d : PendingDeposit},
      applyPendingDeposit config checks s d = .ok t → R s t)
    (finish : ∀ s pending carried,
      R s { s with pendingDeposits := pending, depositBalanceToConsume := carried })
    {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    R state after := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, passed, rfl, _, _⟩ :=
    processPendingDeposits_pass_writes computed
  exact trans (passPendingDeposits_of R refl trans admit passed) (finish _ _ _)

/-- A pass over the pending deposits keeps one balance for each validator. -/
theorem balancesMatch_passPendingDeposits {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available : Gwei} :
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits = .ok pass →
      BalancesMatch state → BalancesMatch pass.1.state :=
  fun computed => passPendingDeposits_of (fun s t => BalancesMatch s → BalancesMatch t)
    (fun _ holds => holds) (fun one two holds => two (one holds))
    (fun ok => (applyPendingDeposit_kept ok).1) computed

/-- The pending deposits of an epoch keep one balance for each validator. -/
theorem balancesMatch_processPendingDeposits {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after)
    (holds : BalancesMatch state) : BalancesMatch after :=
  processPendingDeposits_of (fun s t => BalancesMatch s → BalancesMatch t)
    (fun _ holds => holds) (fun one two holds => two (one holds))
    (fun ok => (applyPendingDeposit_kept ok).1) (fun _ _ _ holds => holds) computed holds

/-- What the pending deposits of an epoch read, apply and postpone, with the facts on them. -/
structure PendingDepositsRun (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (electra : .pectra ≤ fork) where
  /-- The prefix of the queue that the epoch reads. -/
  read : List PendingDeposit
  /-- The rest of the queue. -/
  rest : List PendingDeposit
  /-- The deposits of the prefix that are applied. -/
  applied : List PendingDeposit
  /-- The deposits of the prefix that move to the end of the queue. -/
  postponed : List PendingDeposit
  /-- The state after the applied deposits. -/
  next : BeaconState preset fork
  /-- The new queue. -/
  pending : PendingDeposits preset fork
  /-- The new churn left over. -/
  carried : Gwei
  /-- The queue is the prefix, then the rest. -/
  split : (state.pendingDeposits electra).data.toList = read ++ rest
  /-- The new queue is the rest, then the postponed deposits. -/
  pushed : pending.data.toList = rest ++ postponed
  /-- The prefix holds at most the limit per epoch. -/
  bounded : read.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
  /-- The applied deposits keep their order in the prefix. -/
  appliedSublist : applied.Sublist read
  /-- The postponed deposits keep their order in the prefix. -/
  postponedSublist : postponed.Sublist read
  /-- The applied and the postponed deposits together are the prefix, up to order. -/
  perm : (applied ++ postponed).Perm read
  /-- The applied deposits, in order, give the state after them. -/
  applies : applied.foldlM (applyPendingDeposit config checks) state = .ok next

/-- The state after the applied deposits, with the new queue and the churn left over. -/
abbrev PendingDepositsRun.result {state : BeaconState preset fork} {electra : .pectra ≤ fork}
    (run : PendingDepositsRun config checks state electra) : BeaconState preset fork :=
  { run.next with
    pendingDeposits := fun _ => run.pending
    depositBalanceToConsume := fun _ => run.carried }

/-- The pending deposits of an epoch read a prefix of the queue, at most the limit per epoch.

They apply some of those in order, and move the others to the end of the queue in order.

The state after is the state of those applied, with a new queue and a new churn left over. -/
theorem processPendingDeposits_applied {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    ∃ run : PendingDepositsRun config checks state electra, after = run.result := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, passed, rfl, pending, _⟩ :=
    processPendingDeposits_pass_writes computed
  obtain ⟨read, applied, postponed, facts⟩ := passPendingDeposits_applied passed
  exact ⟨⟨read, _, applied, postponed, _, _, _, facts.split,
    by simpa [pending] using facts.pushed, by simpa using facts.bounded, facts.appliedSublist,
    facts.movedSublist, facts.perm, facts.applies⟩, rfl⟩

/-- A pending deposit pass retains every existing validator at its index. -/
theorem processPendingDeposits_getElem? {fork : Fork} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} (ok : processPendingDeposits config checks s electra = .ok t)
    (i : Nat) (v : Validator) (found : s.validators.data[i]? = some v) :
    t.validators.data[i]? = some v := by
  refine processPendingDeposits_of
    (fun a b => a.validators.data[i]? = some v → b.validators.data[i]? = some v)
    (fun _ => id) (fun one two => two ∘ one) ?_ (fun _ _ _ => id) ok found
  -- A top-up keeps the registry, and a new validator goes after every existing index.
  intro _ _ _ step previous
  rcases applyPendingDeposit_cases step with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact previous
  · rw [increaseBalance_validators raised]
    exact previous
  · have inside := (Array.getElem?_eq_some_iff.mp previous).1
    rw [addValidatorToRegistry_validators_eq_push added, Array.getElem?_push]
    simp only [Nat.ne_of_lt inside, ↓reduceIte]
    exact previous

/-- A new validator keeps the pending consolidations. -/
theorem addValidatorToRegistry_pendingConsolidations {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey credentials amount = .ok after) :
    after.pendingConsolidations = state.pendingConsolidations := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  rfl

/-- A pending deposit keeps the pending consolidations. -/
theorem applyPendingDeposit_pendingConsolidations {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    after.pendingConsolidations = state.pendingConsolidations := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · rfl
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    rfl
  · exact addValidatorToRegistry_pendingConsolidations added

/-- The pending deposits of an epoch keep the pending consolidations. -/
theorem processPendingDeposits_pendingConsolidations {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    after.pendingConsolidations = state.pendingConsolidations :=
  processPendingDeposits_of (fun a b => b.pendingConsolidations = a.pendingConsolidations)
    (fun _ => rfl) (fun one two => two.trans one)
    (fun ok => applyPendingDeposit_pendingConsolidations ok) (fun _ _ _ => rfl) computed

/-- A new validator keeps the slashed balances and the historical roots.

It also keeps the historical summaries. -/
theorem addValidatorToRegistry_history {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey credentials amount = .ok after) :
    after.slashings = state.slashings ∧ after.historicalRoots = state.historicalRoots ∧
      after.historicalSummaries = state.historicalSummaries := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  exact ⟨rfl, rfl, rfl⟩

/-- A pending deposit keeps the slashed balances and the historical roots.

It also keeps the historical summaries. -/
theorem applyPendingDeposit_history {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    after.slashings = state.slashings ∧ after.historicalRoots = state.historicalRoots ∧
      after.historicalSummaries = state.historicalSummaries := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact ⟨rfl, rfl, rfl⟩
  · exact addValidatorToRegistry_history added

/-- The pending deposits of an epoch keep the slashed balances and the historical roots.

They also keep the historical summaries. -/
theorem processPendingDeposits_history {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    after.slashings = state.slashings ∧ after.historicalRoots = state.historicalRoots ∧
      after.historicalSummaries = state.historicalSummaries :=
  processPendingDeposits_of (fun a b => b.slashings = a.slashings ∧
      b.historicalRoots = a.historicalRoots ∧ b.historicalSummaries = a.historicalSummaries)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩)
    (fun ok => applyPendingDeposit_history ok) (fun _ _ _ => ⟨rfl, rfl, rfl⟩) computed

/-- The pending deposits of an epoch read a prefix of the queue, at most the limit per epoch.

They postpone those whose validator, in the state before, exits and is not withdrawn. -/
theorem processPendingDeposits_postponed {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    ∃ (read rest : List PendingDeposit) (next : BeaconState preset fork)
        (pending : PendingDeposits preset fork) (carried : Gwei),
      (state.pendingDeposits electra).data.toList = read ++ rest ∧
        -- The postponed ones move to the end of the queue in order.
        --
        -- Withdrawn means withdrawable before the next epoch.
        pending.data.toList = rest ++ read.filter (fun deposit =>
          (depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey).toOption ==
            some (true, false)) ∧
        read.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        -- The two tests of each deposit read succeed.
        (∀ deposit ∈ read, ∃ status,
          depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey = .ok status) ∧
        -- They apply the others in order.
        (read.filter fun deposit =>
            (depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey).toOption !=
              some (true, false)).foldlM (applyPendingDeposit config checks) state = .ok next ∧
        -- The state after is the state of those applied, with a new queue and new churn left over.
        after = { next with
          pendingDeposits := fun _ => pending
          depositBalanceToConsume := fun _ => carried } := by
  obtain ⟨nextEpoch, _, _, _, pass, pending, carried, added, _, _, _, passed, result,
    queue, _⟩ := processPendingDeposits_pass_writes computed
  -- The next epoch that the step computes is the wrapping sum, since the step succeeds.
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at added
  obtain rfl : nextEpoch = getCurrentEpoch state + 1 :=
    UInt64.toNat_inj.mp (added.2.trans (toNat_add_of_lt added.1).symm)
  obtain ⟨read, _, _, facts⟩ := passPendingDeposits_applied passed
  have applies := facts.applies
  rw [facts.appliedFilter] at applies
  refine ⟨read, pass.1.rest, pass.1.state, pending, carried, facts.split, ?_,
    by simpa using facts.bounded, facts.statusOk, applies, result⟩
  rw [queue, ← facts.movedFilter]
  simp [facts.pushed]

/-- An epoch postpones exactly the deposits read whose validator exits and is not withdrawn.

The validator and its epochs are those of the state before. -/
theorem processPendingDeposits_postponed_epochs {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    ∃ (read rest : List PendingDeposit) (next : BeaconState preset fork)
        (pending : PendingDeposits preset fork) (carried : Gwei),
      -- The epoch reads a prefix of the queue.
      (state.pendingDeposits electra).data.toList = read ++ rest ∧
        -- It moves the postponed ones to the end of the queue in order.
        --
        -- Their validator is the first with the key of the deposit.
        --
        -- Its exit epoch is below `2^64 - 1`, the far future.
        --
        -- Its withdrawable epoch is above the current epoch.
        pending.data.toList = rest ++ read.filter (fun deposit =>
          (state.validators.data.find? (·.pubkey == deposit.pubkey)).any fun validator =>
            validator.exitEpoch.toNat < 2 ^ 64 - 1 &&
              (getCurrentEpoch state).toNat < validator.withdrawableEpoch.toNat) ∧
        -- It reads at most the limit per epoch.
        read.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        -- It applies the others in order.
        (read.filter fun deposit =>
            !(state.validators.data.find? (·.pubkey == deposit.pubkey)).any fun validator =>
              validator.exitEpoch.toNat < 2 ^ 64 - 1 &&
                (getCurrentEpoch state).toNat < validator.withdrawableEpoch.toNat).foldlM
          (applyPendingDeposit config checks) state = .ok next ∧
        -- The state after is the state of those applied, with a new queue and new churn left over.
        after = { next with
          pendingDeposits := fun _ => pending
          depositBalanceToConsume := fun _ => carried } := by
  -- The next epoch that the step computes is the current epoch plus one, with no overflow.
  obtain ⟨_, _, _, _, _, added, _⟩ := processPendingDeposits_pass computed
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at added
  have plusOne : (getCurrentEpoch state + 1).toNat = (getCurrentEpoch state).toNat + 1 :=
    toNat_add_of_lt added.1
  obtain ⟨read, rest, next, pending, carried, split, queue, bounded, statusOk, applies, record⟩ :=
    processPendingDeposits_postponed computed
  -- Each filter reads the two tests of a deposit read, which succeed and give them in epochs.
  have tests : ∀ deposit ∈ read,
      ((depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey).toOption ==
        some (true, false)) =
      ((state.validators.data.find? (·.pubkey == deposit.pubkey)).any fun validator =>
        validator.exitEpoch.toNat < 2 ^ 64 - 1 &&
          (getCurrentEpoch state).toNat < validator.withdrawableEpoch.toNat) := by
    intro deposit member
    obtain ⟨status, ok⟩ := statusOk deposit member
    rw [ok, depositTargetStatus_of_ok ok, plusOne]
    cases state.validators.data.find? (·.pubkey == deposit.pubkey) with
    | none => rfl
    | some validator =>
      rw [Bool.eq_iff_iff]
      simp only [Except.toOption, Option.any_some, beq_iff_eq, Option.some.injEq,
        Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true]
      omega
  refine ⟨read, rest, next, pending, carried, split, ?_, bounded, ?_, record⟩
  · rw [queue]
    congr 1
    exact List.filter_congr fun deposit member => tests deposit member
  · rw [← applies]
    congr 1
    exact List.filter_congr fun deposit member => by rw [bne, tests deposit member]

/-- The queue before splits into the deposits added, the deposits dropped, and the queue after.

The sum of the balances rises by the amounts added.

Each dropped deposit is droppable at the state before.

That needs one balance for each validator. -/
theorem processPendingDeposits_partition {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after)
    (holds : BalancesMatch state) :
    ∃ added dropped : List PendingDeposit,
      (added ++ dropped ++ (after.pendingDeposits electra).data.toList).Perm
          (state.pendingDeposits electra).data.toList ∧
        (∀ deposit ∈ dropped, DepositDroppable config checks state deposit) ∧
        balanceSum after = balanceSum state + pendingAmount added := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  obtain ⟨added, dropped, split, all, sum⟩ :=
    foldlM_applyPendingDeposit_partition run.applies holds
  refine ⟨added, dropped, ?_, all, sum⟩
  change (added ++ dropped ++ run.pending.data.toList).Perm _
  rw [run.split, run.pushed]
  -- The queue before is `read ++ rest`, and `read` holds `applied` and `postponed` together.
  refine (split.append_right _).trans ((List.perm_append_comm.append_left run.applied).trans ?_)
  rw [← List.append_assoc]
  exact run.perm.append_right run.rest

/-- The pending deposits of an epoch never raise the balances plus the amounts in the queue. -/
theorem processPendingDeposits_total_le {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after) :
    balanceSum after + pendingAmount (after.pendingDeposits electra).data.toList ≤
      balanceSum state + pendingAmount (state.pendingDeposits electra).data.toList := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  have raised := foldlM_applyPendingDeposit_le run.applies
  have amounts := (run.perm.map (·.amount.toNat)).sum_nat
  change balanceSum run.next + pendingAmount run.pending.data.toList ≤ _
  rw [run.split, run.pushed]
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts raised ⊢
  omega

/-- A deposit waits when its slot is after `finalizedSlot`.

It also waits when `bridgeDepositsPending` holds and its slot is after the genesis slot.

It waits in no other case. -/
theorem depositWaits_eq_false_iff {finalizedSlot : Slot} {deposit : PendingDeposit} :
    depositWaits state finalizedSlot deposit = false ↔
      deposit.slot ≤ finalizedSlot ∧
        (bridgeDepositsPending state = true → deposit.slot ≤ GENESIS_SLOT) := by
  simp only [depositWaits, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, UInt64.not_lt]
  cases bridgeDepositsPending state <;> simp [and_comm]

/-- A deposit leaves the queue of an epoch only if its slot is at most `finalizedSlot`.

That slot is the first slot of the finalized epoch.

In Electra, while deposits of the old mechanism remain, no request leaves it.

A deposit leaves when the queue after holds fewer copies of it than the queue before. -/
theorem processPendingDeposits_finalized {electra : .pectra ≤ fork} {finalizedSlot : Slot}
    {deposit : PendingDeposit}
    (computed : processPendingDeposits config checks state electra = .ok after)
    (start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot)
    (fewer : (after.pendingDeposits electra).data.toList.count deposit <
      (state.pendingDeposits electra).data.toList.count deposit) :
    deposit.slot ≤ finalizedSlot ∧
      (bridgeDepositsPending state = true → deposit.slot ≤ GENESIS_SLOT) := by
  obtain ⟨_, _, _, waitSlot, pass, _, _, _, waitSlotOk, passed, _, _, queue, _⟩ :=
    processPendingDeposits_pass computed
  -- The pass waits for the first slot of the finalized epoch.
  obtain rfl : waitSlot = finalizedSlot :=
    Except.ok.inj ((mapError_ok_iff.mp waitSlotOk).symm.trans start)
  obtain ⟨read, _, moved, facts⟩ := passPendingDeposits_applied passed
  -- The queue after holds the deposits not reached, then some of those read.
  have kept : (after.pendingDeposits electra).data.toList = pass.1.rest ++ moved := by
    rw [queue]
    simpa using facts.pushed
  have before := congrArg (List.count deposit) facts.split
  rw [kept] at fewer
  simp only [List.count_append] at fewer before
  have bound := facts.movedSublist.count_le deposit
  exact depositWaits_eq_false_iff.mp (facts.noneStop deposit (List.count_pos_iff.mp (by omega)))

private theorem write_pendingDeposits_eq_of_data_eq (t : BeaconState preset fork)
    (electra : .pectra ≤ fork) (P : PendingDeposits preset fork) (x : Gwei)
    (same : P.data = (t.pendingDeposits electra).data) :
    ({ t with pendingDeposits := fun _ => P, depositBalanceToConsume := fun _ => x } :
        BeaconState preset fork) = { t with depositBalanceToConsume := fun _ => x } := by
  have queue : (fun _ => P : Since .pectra fork (PendingDeposits preset fork)) =
      t.pendingDeposits := by
    funext e
    obtain ⟨data, bound⟩ := P
    change (⟨data, bound⟩ : PendingDeposits preset fork) = t.pendingDeposits electra
    cases found : t.pendingDeposits electra with
    | mk data' bound' =>
      simp only [found] at same
      change data = data' at same
      cases same
      rfl
  rw [← queue]

private theorem write_carried_eq_self (t : BeaconState preset fork) (electra : .pectra ≤ fork) :
    ({ t with depositBalanceToConsume := fun _ => t.depositBalanceToConsume electra } :
        BeaconState preset fork) = t := by
  cases t
  rfl

private theorem addChecked_zero_pendingAmount (d : PendingDeposit) :
    addChecked 0 d.amount = .ok d.amount :=
  addChecked_ok_iff.mpr ⟨(by simpa using d.amount.toNat_lt), (by simp)⟩

private theorem passPendingDeposits_stop_of_churn_lt {stop : PendingDeposit → Bool}
    {nextEpoch : Epoch} {available : Gwei}
    {t : BeaconState preset fork} {d : PendingDeposit} {rest deposits : List PendingDeposit}
    (ready : stop d = false) (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    (status : depositTargetStatus t nextEpoch d.pubkey = .ok (false, false))
    (short : available < d.amount) (head : deposits = d :: rest) :
    passPendingDeposits config checks stop nextEpoch available t 0 0 #[] deposits =
      .ok ⟨⟨t, d :: rest, #[], 0, true⟩, (by simp [head])⟩ := by
  subst deposits
  have room' : ¬ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ 0 := by omega
  rw [passPendingDeposits]
  simp only [ready, room', decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    liftAccessor, liftArith, status, addChecked_zero_pendingAmount, Except.mapError, bind,
    Except.bind, short, pure, Except.pure]

private theorem passPendingDeposits_apply_head_of_fits {stop : PendingDeposit → Bool}
    {nextEpoch : Epoch} {available : Gwei}
    {t : BeaconState preset fork} {d : PendingDeposit} {rest deposits : List PendingDeposit} {p}
    (ready : stop d = false) (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    (status : depositTargetStatus t nextEpoch d.pubkey = .ok (false, false))
    (fits : ¬ available < d.amount) (head : deposits = d :: rest)
    (passed : passPendingDeposits config checks stop nextEpoch available t 0 0 #[] deposits =
      .ok p) :
    ∃ v p', applyPendingDeposit config checks t d = .ok v ∧
      passPendingDeposits config checks stop nextEpoch available v d.amount 1 #[] rest = .ok p' ∧
      p.1 = p'.1 := by
  have room' : ¬ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ 0 := by omega
  subst deposits
  rw [passPendingDeposits] at passed
  cases applied : applyPendingDeposit config checks t d with
  | error =>
    simp only [ready, room', decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      liftAccessor, liftArith, status, addChecked_zero_pendingAmount, Except.mapError, bind,
      Except.bind, fits, applied, reduceCtorEq] at passed
  | ok v =>
    cases later :
        passPendingDeposits config checks stop nextEpoch available v d.amount 1 #[] rest with
    | error =>
      simp only [ready, room', decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        liftAccessor, liftArith, status, addChecked_zero_pendingAmount, Except.mapError, bind,
        Except.bind, fits, applied, Nat.zero_add, later, reduceCtorEq] at passed
    | ok p' =>
      simp only [ready, room', decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        liftAccessor, liftArith, status, addChecked_zero_pendingAmount, Except.mapError, bind,
        Except.bind, fits, applied, Nat.zero_add, later, pure, Except.pure, Except.ok.injEq]
        at passed
      exact ⟨v, p', rfl, later, congrArg Subtype.val passed.symm⟩

private theorem passPendingDeposits_single_of_fits {stop : PendingDeposit → Bool}
    {nextEpoch : Epoch} {available : Gwei}
    {t v : BeaconState preset fork} {d : PendingDeposit} {deposits : List PendingDeposit}
    (ready : stop d = false) (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    (status : depositTargetStatus t nextEpoch d.pubkey = .ok (false, false))
    (fits : ¬ available < d.amount) (applied : applyPendingDeposit config checks t d = .ok v)
    (alone : deposits = [d]) :
    passPendingDeposits config checks stop nextEpoch available t 0 0 #[] deposits =
      .ok ⟨⟨v, [], #[], d.amount, false⟩, (by simp [alone])⟩ := by
  have room' : ¬ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ 0 := by omega
  subst deposits
  rw [passPendingDeposits]
  simp only [ready, room', decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    liftAccessor, liftArith, status, addChecked_zero_pendingAmount, Except.mapError, bind,
    Except.bind, fits, pure, Except.pure, applied, passPendingDeposits]

private theorem processPendingDeposits_ok_of_pass {electra : .pectra ≤ fork}
    {t : BeaconState preset fork}
    {nextEpoch : Epoch} {C a x : Gwei} {fs : Slot} {pass}
    (next : addChecked (getCurrentEpoch t) 1 = .ok nextEpoch)
    (churn : depositChurnLimit config t = .ok C)
    (avail : addChecked (t.depositBalanceToConsume electra) C = .ok a)
    (fin : computeStartSlotAtEpoch preset t.finalizedCheckpoint.epoch = .ok fs)
    (passed : passPendingDeposits config checks (depositWaits t fs) nextEpoch a t 0 0 #[]
      (t.pendingDeposits electra).data.toList = .ok pass)
    (carried : (if pass.1.churnReached then subChecked a pass.1.processed else .ok 0) = .ok x) :
    ∃ P : PendingDeposits preset fork, P.data = pass.1.rest.toArray ++ pass.1.postponed ∧
      processPendingDeposits config checks t electra =
        .ok { pass.1.state with
          pendingDeposits := fun _ => P, depositBalanceToConsume := fun _ => x } := by
  by_cases reached : pass.1.churnReached
  · simp only [reached, ↓reduceIte] at carried
    unfold processPendingDeposits
    simp only [liftAccessor, liftArith, next, churn, avail, fin, Except.mapError, bind, Except.bind,
      passed, reached, ↓reduceIte, carried]
    exact ⟨_, rfl, rfl⟩
  · simp only [reached, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at carried
    subst carried
    unfold processPendingDeposits
    simp only [liftAccessor, liftArith, next, churn, avail, fin, Except.mapError, bind, Except.bind,
      passed, reached, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
    exact ⟨_, rfl, rfl⟩

private theorem processPendingDeposits_carry_of_churn_lt {electra : .pectra ≤ fork}
    {t : BeaconState preset fork} {d : PendingDeposit}
    {rest : List PendingDeposit} {nextEpoch : Epoch} {C : Gwei} {fs : Slot}
    (next : addChecked (getCurrentEpoch t) 1 = .ok nextEpoch)
    (churn : depositChurnLimit config t = .ok C)
    (fin : computeStartSlotAtEpoch preset t.finalizedCheckpoint.epoch = .ok fs)
    (queue : (t.pendingDeposits electra).data.toList = d :: rest)
    (ready : depositWaits t fs d = false)
    (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    (status : depositTargetStatus t nextEpoch d.pubkey = .ok (false, false))
    (short : (t.depositBalanceToConsume electra).toNat + C.toNat < d.amount.toNat) :
    processPendingDeposits config checks t electra =
      .ok { t with depositBalanceToConsume := fun _ => t.depositBalanceToConsume electra + C } := by
  have sum : (t.depositBalanceToConsume electra).toNat + C.toNat < 2 ^ 64 := by
    have := d.amount.toNat_lt
    omega
  have below : t.depositBalanceToConsume electra + C < d.amount := by
    rw [UInt64.lt_iff_toNat_lt, toNat_add_of_lt sum]
    exact short
  have passed := passPendingDeposits_stop_of_churn_lt (config := config) (checks := checks)
    ready room status below queue
  have nothing : subChecked (t.depositBalanceToConsume electra + C) 0 =
      .ok (t.depositBalanceToConsume electra + C) := by
    simp [subChecked]
  obtain ⟨P, data, computed⟩ :=
    processPendingDeposits_ok_of_pass next churn (addChecked_of_lt sum) fin passed nothing
  have same : P.data = (t.pendingDeposits electra).data := by
    apply Array.toList_inj.mp
    simp [data, queue]
  rw [computed, write_pendingDeposits_eq_of_data_eq t electra P _ same]

private theorem processPendingDeposits_error_of_churn_overflow {electra : .pectra ≤ fork}
    {t : BeaconState preset fork} {nextEpoch : Epoch} {C : Gwei}
    (next : addChecked (getCurrentEpoch t) 1 = .ok nextEpoch)
    (churn : depositChurnLimit config t = .ok C)
    (big : 2 ^ 64 ≤ (t.depositBalanceToConsume electra).toNat + C.toNat) :
    processPendingDeposits config checks t electra = .error (.accessor (.arith .overflow)) := by
  have over : addChecked (t.depositBalanceToConsume electra) C = .error .overflow := by
    unfold addChecked
    split
    · omega
    · rfl
  unfold processPendingDeposits
  simp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, next, churn, over]

private theorem processPendingDeposits_count_lt_of_head_fits {electra : .pectra ≤ fork}
    {t u : BeaconState preset fork} {d : PendingDeposit}
    {rest : List PendingDeposit} {nextEpoch : Epoch} {C : Gwei} {fs : Slot}
    (next : addChecked (getCurrentEpoch t) 1 = .ok nextEpoch)
    (churn : depositChurnLimit config t = .ok C)
    (fin : computeStartSlotAtEpoch preset t.finalizedCheckpoint.epoch = .ok fs)
    (queue : (t.pendingDeposits electra).data.toList = d :: rest)
    (ready : depositWaits t fs d = false)
    (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    (status : depositTargetStatus t nextEpoch d.pubkey = .ok (false, false))
    (fits : d.amount.toNat ≤ (t.depositBalanceToConsume electra).toNat + C.toNat)
    (computed : processPendingDeposits config checks t electra = .ok u) :
    (∃ v, applyPendingDeposit config checks t d = .ok v) ∧
      (u.pendingDeposits electra).data.toList.count d <
        (t.pendingDeposits electra).data.toList.count d := by
  obtain ⟨nextEpoch', churn', available, fs', pass, next', churn'', avail, fin', passed,
    -, -, queue', -⟩ := processPendingDeposits_pass computed
  obtain rfl : nextEpoch' = nextEpoch :=
    Except.ok.inj ((mapError_ok_iff.mp next').symm.trans next)
  obtain rfl : churn' = C := Except.ok.inj (churn''.symm.trans churn)
  obtain rfl : fs' = fs :=
    Except.ok.inj ((mapError_ok_iff.mp fin').symm.trans fin)
  have added := (addChecked_ok_iff.mp (mapError_ok_iff.mp avail)).2
  have fitsU : ¬ available < d.amount := by
    rw [UInt64.lt_iff_toNat_lt]
    omega
  obtain ⟨v, p', applied, later, same⟩ :=
    passPendingDeposits_apply_head_of_fits ready room status fitsU queue passed
  refine ⟨⟨v, applied⟩, ?_⟩
  obtain ⟨read, _, moved, facts⟩ := passPendingDeposits_applied later
  have pushed := facts.pushed
  have bound := facts.movedSublist.count_le d
  have split := congrArg (List.count d) facts.split
  rw [queue', same]
  rw [queue]
  simp only [Array.toList_append, pushed, List.nil_append, List.count_append, List.count_cons_self]
    at split ⊢
  omega

private theorem processPendingDeposits_single_of_fits {electra : .pectra ≤ fork}
    {t : BeaconState preset fork} {d : PendingDeposit}
    {nextEpoch : Epoch} {C : Gwei} {fs : Slot}
    (next : addChecked (getCurrentEpoch t) 1 = .ok nextEpoch)
    (churn : depositChurnLimit config t = .ok C)
    (fin : computeStartSlotAtEpoch preset t.finalizedCheckpoint.epoch = .ok fs)
    (queue : (t.pendingDeposits electra).data.toList = [d])
    (ready : depositWaits t fs d = false)
    (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    (status : depositTargetStatus t nextEpoch d.pubkey = .ok (false, false))
    (fits : d.amount.toNat ≤ (t.depositBalanceToConsume electra).toNat + C.toNat)
    (sum : (t.depositBalanceToConsume electra).toNat + C.toNat < 2 ^ 64) :
    ((∃ u, processPendingDeposits config checks t electra = .ok u) ↔
        ∃ v, applyPendingDeposit config checks t d = .ok v) ∧
      ∀ u v, processPendingDeposits config checks t electra = .ok u →
        applyPendingDeposit config checks t d = .ok v →
        u.validators = v.validators ∧ u.balances = v.balances ∧
          (u.pendingDeposits electra).data = #[] ∧ u.depositBalanceToConsume electra = 0 := by
  have fitsU : ¬ t.depositBalanceToConsume electra + C < d.amount := by
    rw [UInt64.lt_iff_toNat_lt, toNat_add_of_lt sum]
    omega
  have forward : ∀ v, applyPendingDeposit config checks t d = .ok v →
      ∃ P : PendingDeposits preset fork, P.data = #[] ∧
        processPendingDeposits config checks t electra =
          .ok { v with pendingDeposits := fun _ => P, depositBalanceToConsume := fun _ => 0 } := by
    intro v applied
    have passed :=
      passPendingDeposits_single_of_fits ready room status fitsU applied queue
    obtain ⟨P, data, computed⟩ :=
      processPendingDeposits_ok_of_pass next churn (addChecked_of_lt sum) fin passed rfl
    exact ⟨P, (by simpa using data), computed⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨u, computed⟩
    exact (processPendingDeposits_count_lt_of_head_fits next churn fin queue ready room status
      fits computed).1
  · rintro ⟨v, applied⟩
    obtain ⟨P, -, computed⟩ := forward v applied
    exact ⟨_, computed⟩
  · intro u v computed applied
    obtain ⟨P, data, computed'⟩ := forward v applied
    rw [computed] at computed'
    obtain rfl := Except.ok.inj computed'
    exact ⟨rfl, rfl, data, rfl⟩

private theorem foldlM_processPendingDeposits_succ (electra : .pectra ≤ fork) :
    ∀ (j : Nat) (s : BeaconState preset fork), (List.replicate (j + 1) ()).foldlM
        (fun t (_ : Unit) => processPendingDeposits config checks t electra) s =
      (List.replicate j ()).foldlM
        (fun t (_ : Unit) => processPendingDeposits config checks t electra) s >>=
        fun t => processPendingDeposits config checks t electra
  | 0, s => by
    show (processPendingDeposits config checks s electra >>= fun t => pure t) =
      processPendingDeposits config checks s electra
    cases processPendingDeposits config checks s electra <;> rfl
  | j + 1, s => by
    rw [List.replicate_succ, List.foldlM_cons]
    conv => rhs; rw [List.replicate_succ, List.foldlM_cons]
    cases processPendingDeposits config checks s electra with
    | error e => rfl
    | ok t => exact foldlM_processPendingDeposits_succ electra j t

private theorem foldlM_processPendingDeposits_carry_of_churn_lt {electra : .pectra ≤ fork}
    {s : BeaconState preset fork} {d : PendingDeposit}
    {rest : List PendingDeposit} {nextEpoch : Epoch} {C : Gwei} {fs : Slot}
    (next : addChecked (getCurrentEpoch s) 1 = .ok nextEpoch)
    (churn : depositChurnLimit config s = .ok C)
    (fin : computeStartSlotAtEpoch preset s.finalizedCheckpoint.epoch = .ok fs)
    (queue : (s.pendingDeposits electra).data.toList = d :: rest)
    (ready : depositWaits s fs d = false)
    (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    (status : depositTargetStatus s nextEpoch d.pubkey = .ok (false, false)) :
    ∀ (j : Nat) (x : Gwei), x.toNat + j * C.toNat < d.amount.toNat →
      ∃ v : Gwei, v.toNat = x.toNat + j * C.toNat ∧
        (List.replicate j ()).foldlM
          (fun t (_ : Unit) => processPendingDeposits config checks t electra)
          { s with depositBalanceToConsume := fun _ => x } =
            .ok { s with depositBalanceToConsume := fun _ => v }
  | 0, x, _ => ⟨x, (by simp), rfl⟩
  | j + 1, x, short => by
    rw [Nat.succ_mul] at short
    have sum : x.toNat + C.toNat < 2 ^ 64 := by
      have := d.amount.toNat_lt
      omega
    have step := processPendingDeposits_carry_of_churn_lt (config := config) (checks := checks)
      (t := { s with depositBalanceToConsume := fun _ => x }) next churn fin queue ready room
      status (by change x.toNat + C.toNat < d.amount.toNat; omega)
    obtain ⟨v, value, ran⟩ :=
      foldlM_processPendingDeposits_carry_of_churn_lt next churn fin queue ready room status j
        (x + C) (by rw [toNat_add_of_lt sum]; omega)
    refine ⟨v, ?_, ?_⟩
    · rw [value, toNat_add_of_lt sum, Nat.succ_mul]
      omega
    · simpa only [List.replicate_succ, List.foldlM_cons, step, bind, Except.bind] using ran

private theorem pendingDeposit_first_covering_index {A c C : Nat} (pos : 0 < C) :
    ((A - c - 1) / C + 1 = 1 ∨ c + ((A - c - 1) / C + 1 - 1) * C < A) ∧
      A ≤ c + ((A - c - 1) / C + 1) * C := by
  have below := Nat.div_mul_le_self (A - c - 1) C
  have above := Nat.lt_div_mul_add (a := A - c - 1) pos
  generalize (A - c - 1) / C = q at below above ⊢
  rw [Nat.add_sub_cancel, Nat.succ_mul]
  refine ⟨?_, (by omega)⟩
  by_cases zero : q = 0
  · left
    omega
  · right
    have := Nat.mul_le_mul_right C (show 1 ≤ q by omega)
    omega

/-- Repeated passes accumulate churn while a ready head deposit exceeds the amount available.

With positive deposit churn, the first covering pass can apply the deposit or overflow. -/
theorem processPendingDeposits_first_covering_pass (electra : .pectra ≤ fork)
    {s : BeaconState preset fork} {d : PendingDeposit} {rest : List PendingDeposit}
    {nextEpoch : Epoch} {C : Gwei} {fs : Slot}
    (next : addChecked (getCurrentEpoch s) 1 = .ok nextEpoch)
    (churn : depositChurnLimit config s = .ok C)
    (fin : computeStartSlotAtEpoch preset s.finalizedCheckpoint.epoch = .ok fs)
    (queue : (s.pendingDeposits electra).data.toList = d :: rest)
    (ready : depositWaits s fs d = false)
    (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    (status : depositTargetStatus s nextEpoch d.pubkey = .ok (false, false)) :
    let c := (s.depositBalanceToConsume electra).toNat
    let A := d.amount.toNat
    let run := fun j : Nat => (List.replicate j ()).foldlM
      (fun t (_ : Unit) => processPendingDeposits config checks t electra) s
    let k := (A - c - 1) / C.toNat + 1
    (∀ j, c + j * C.toNat < A →
      ∃ v : Gwei, v.toNat = c + j * C.toNat ∧
        run j = .ok { s with depositBalanceToConsume := fun _ => v }) ∧
    (0 < C.toNat → (k = 1 ∨ c + (k - 1) * C.toNat < A) ∧ A ≤ c + k * C.toNat) ∧
    (0 < C.toNat → 2 ^ 64 ≤ c + k * C.toNat →
      run k = .error (.accessor (.arith .overflow))) ∧
    (0 < C.toNat → ∀ t u, run (k - 1) = .ok t → run k = .ok u →
      (∃ v, applyPendingDeposit config checks t d = .ok v) ∧
        (u.pendingDeposits electra).data.toList.count d <
          (s.pendingDeposits electra).data.toList.count d) ∧
    (rest = [] → 0 < C.toNat → c + k * C.toNat < 2 ^ 64 → ∀ t, run (k - 1) = .ok t →
      ((∃ u, run k = .ok u) ↔ ∃ v, applyPendingDeposit config checks t d = .ok v) ∧
      ∀ u v, run k = .ok u → applyPendingDeposit config checks t d = .ok v →
        u.validators = v.validators ∧ u.balances = v.balances ∧
          (u.pendingDeposits electra).data = #[] ∧ u.depositBalanceToConsume electra = 0) := by
  intro c A run k
  have waiting : ∀ j, c + j * C.toNat < A →
      ∃ v : Gwei, v.toNat = c + j * C.toNat ∧
        run j = .ok { s with depositBalanceToConsume := fun _ => v } := by
    intro j short
    have ran := foldlM_processPendingDeposits_carry_of_churn_lt (config := config)
      (checks := checks) next churn fin queue ready room status j
      (s.depositBalanceToConsume electra) short
    rwa [write_carried_eq_self] at ran
  have cover (pos : 0 < C.toNat) :
      (k = 1 ∨ c + (k - 1) * C.toNat < A) ∧ A ≤ c + k * C.toNat :=
    pendingDeposit_first_covering_index pos
  have succ : k - 1 + 1 = k :=
    Nat.sub_add_cancel (Nat.succ_le_succ (Nat.zero_le _))
  have split : k * C.toNat = (k - 1) * C.toNat + C.toNat := by
    rw [← Nat.succ_mul]
    exact congrArg (· * C.toNat) succ.symm
  have before : 0 < C.toNat → ∃ w : Gwei,
      w.toNat + C.toNat = c + k * C.toNat ∧
      run (k - 1) = .ok { s with depositBalanceToConsume := fun _ => w } := by
    intro pos
    rcases (cover pos).1 with one | short
    · refine ⟨s.depositBalanceToConsume electra, ?_, ?_⟩
      · change c + C.toNat = c + k * C.toNat
        rw [one, Nat.one_mul]
      · rw [one, write_carried_eq_self] <;> rfl
    · obtain ⟨w, value, ran⟩ := waiting (k - 1) short
      exact ⟨w, (by omega), ran⟩
  have last {t} (ran : run (k - 1) = .ok t) :
      run k = processPendingDeposits config checks t electra := by
    calc
      run k = run (k - 1 + 1) := congrArg run succ.symm
      _ = run (k - 1) >>= fun u => processPendingDeposits config checks u electra :=
        foldlM_processPendingDeposits_succ electra (k - 1) s
      _ = processPendingDeposits config checks t electra := by
        simp only [ran, bind, Except.bind]
  refine ⟨waiting, cover, ?_, ?_, ?_⟩
  · intro pos big
    obtain ⟨w, value, ran⟩ := before pos
    rw [last ran]
    exact processPendingDeposits_error_of_churn_overflow
      (t := { s with depositBalanceToConsume := fun _ => w }) next churn
      (by change 2 ^ 64 ≤ w.toNat + C.toNat; omega)
  · intro pos t u ran computed
    obtain ⟨w, value, ran'⟩ := before pos
    obtain rfl := Except.ok.inj (ran.symm.trans ran')
    rw [last ran'] at computed
    have fits : d.amount.toNat ≤ w.toNat + C.toNat := by
      have := (cover pos).2
      omega
    exact processPendingDeposits_count_lt_of_head_fits next churn fin queue ready room status
      fits computed
  · intro alone pos small t ran
    obtain ⟨w, value, ran'⟩ := before pos
    obtain rfl := Except.ok.inj (ran.symm.trans ran')
    rw [last ran']
    have one : (s.pendingDeposits electra).data.toList = [d] := by rw [queue, alone]
    have fits : d.amount.toNat ≤ w.toNat + C.toNat := by
      have := (cover pos).2
      omega
    exact processPendingDeposits_single_of_fits
      (t := { s with depositBalanceToConsume := fun _ => w }) next churn fin one ready room status
      fits (by rwa [value])

end EthLib.Consensus
