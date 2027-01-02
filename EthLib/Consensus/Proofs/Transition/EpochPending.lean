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
theorem depositTargetStatus_applyPendingDeposit {deposit : PendingDeposit} (early : fork < .pq)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    depositTargetStatus after = depositTargetStatus state := by
  funext nextEpoch pubkey
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨-, added⟩
  · rfl
  · simp only [depositTargetStatus, getValidator, increaseBalance_validators raised]
  rw [depositExtras_of_lt_pq early] at added
  have pushed := addValidatorToRegistry_validators_eq_push added
  -- The new validator has no exit before the far future, and no epoch passes the far future.
  have far : ¬FAR_FUTURE_EPOCH < nextEpoch := UInt64.not_lt.mpr (le_farFuture nextEpoch)
  have small := addValidatorToRegistry_size_lt added
  simp only [depositTargetStatus, getValidator, pushed, Array.findIdx?_push,
    depositRegistryKey_of_lt_pq early]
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
    · simp [validatorOfDeposit, validatorOfRounded, depositRegistryKey_of_lt_pq early,
        DepositExtras.none, key, far, ofNatChecked_of_lt small, liftArith, Except.mapError, bind,
        Except.bind, pure, Except.pure, Nat.mod_eq_of_lt small]
    · simp [validatorOfDeposit, validatorOfRounded, depositRegistryKey_of_lt_pq early, key]

/-- At every fork, a deposit keeps the two tests at a key that a validator had before.

The key is read in the form of the registry.

It also keeps them at a key whose registry form differs from that of the deposit. -/
theorem depositTargetStatus_applyPendingDeposit_of_ne_or_held {deposit : PendingDeposit}
    {nextEpoch : Epoch} {pubkey : Cryptography.Bls.BLSPubkey}
    (other : depositRegistryKey fork pubkey ≠ depositRegistryKey fork deposit.pubkey ∨
      ∃ v ∈ state.validators.data, v.pubkey = depositRegistryKey fork pubkey)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    depositTargetStatus after nextEpoch pubkey = depositTargetStatus state nextEpoch pubkey := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨⟨absent, -⟩, added⟩
  · rfl
  · simp only [depositTargetStatus, getValidator, increaseBalance_validators raised]
  have pushed := addValidatorToRegistry_validators_eq_push added
  -- The new validator has the key of the deposit, which no validator had, so not the key asked.
  have differ : depositRegistryKey fork pubkey ≠ depositRegistryKey fork deposit.pubkey := by
    rcases other with differ | ⟨v, member, key⟩
    · exact differ
    · intro same
      exact absent (same ▸ List.mem_map.mpr ⟨v, Array.mem_toList_iff.mpr member, key⟩)
  simp only [depositTargetStatus, getValidator, pushed, Array.findIdx?_push]
  cases found : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork pubkey) with
  | some position =>
    -- The validator found before keeps its position, below the new one.
    obtain ⟨below, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    simp only [Option.some_or, bind, Except.bind]
    cases converted : liftArith (ofNatChecked position) with
    | error _ => rfl
    | ok index =>
      simp only [getElem?_toNat_eq_of_ofNatChecked (mapError_ok_iff.mp converted),
        Array.getElem?_push_lt below, Array.getElem?_eq_getElem below]
  | none => simp [validatorOfDeposit, validatorOfRounded, Ne.symm differ]

/-- At every fork, the tests at a key succeed before a deposit when they succeed after it.

They give the same result, or both tests are negative before it. -/
theorem depositTargetStatus_ok_of_applyPendingDeposit {deposit : PendingDeposit}
    {nextEpoch : Epoch} {pubkey : Cryptography.Bls.BLSPubkey} {status : Bool × Bool}
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    (ok : depositTargetStatus after nextEpoch pubkey = .ok status) :
    depositTargetStatus state nextEpoch pubkey = .ok status ∨
      depositTargetStatus state nextEpoch pubkey = .ok (false, false) := by
  by_cases held : ∃ v ∈ state.validators.data, v.pubkey = depositRegistryKey fork pubkey
  · -- A key that a validator had keeps its tests.
    exact .inl (depositTargetStatus_applyPendingDeposit_of_ne_or_held (.inr held) computed ▸ ok)
  · -- A key that no validator had passes both tests negatively.
    have absent : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork pubkey) =
        none := by
      simp only [Array.findIdx?_eq_none_iff, beq_eq_false_iff_ne]
      exact fun v member same => held ⟨v, member, same⟩
    exact .inr (by simp [depositTargetStatus, absent, pure, Except.pure])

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

A key that no validator has gives two false tests.

The Phase 0 beacon chain specification sets the far future epoch, §Constants, Misc. -/
theorem depositTargetStatus_eq {state : BeaconState preset fork} {nextEpoch : Epoch}
    {pubkey : Cryptography.Bls.BLSPubkey} (small : state.validators.data.size < 2 ^ 64) :
    depositTargetStatus state nextEpoch pubkey =
      .ok (match state.validators.data.find? (·.pubkey == depositRegistryKey fork pubkey) with
        | some validator => (decide (validator.exitEpoch.toNat < 2 ^ 64 - 1),
            decide (validator.withdrawableEpoch.toNat < nextEpoch.toNat))
        | none => (false, false)) := by
  rw [Array.find?_eq_bind_findIdx?_getElem?]
  unfold depositTargetStatus getValidator
  cases found : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork pubkey) with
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

A key that no validator has gives two false tests.

The Phase 0 beacon chain specification sets the far future epoch, §Constants, Misc. -/
theorem depositTargetStatus_of_ok {state : BeaconState preset fork} {nextEpoch : Epoch}
    {pubkey : Cryptography.Bls.BLSPubkey} {status : Bool × Bool}
    (ok : depositTargetStatus state nextEpoch pubkey = .ok status) :
    status = (match state.validators.data.find? (·.pubkey == depositRegistryKey fork pubkey) with
        | some validator => (decide (validator.exitEpoch.toNat < 2 ^ 64 - 1),
            decide (validator.withdrawableEpoch.toNat < nextEpoch.toNat))
        | none => (false, false)) := by
  rw [Array.find?_eq_bind_findIdx?_getElem?]
  unfold depositTargetStatus getValidator at ok
  cases found : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork pubkey) with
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

private theorem processPendingDeposits_pass_writes
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after) :
    -- Some values, a pass, a new queue and the churn carried witness the step.
    ∃ nextEpoch churn available finalizedSlot pass pending carried,
      -- The pass reads the next epoch and the churn available.
      liftArith (addChecked (getCurrentEpoch state) 1) = .ok nextEpoch ∧
      -- The churn of deposits is `churn`, which from Gloas is the churn of activations alone.
      depositChurnLimitAtFork config state = .ok churn ∧
      -- The churn available is the churn left from the last epoch and the churn of deposits.
      liftArith (addChecked (state.depositBalanceToConsume electra) churn) = .ok available ∧
      -- The pass stops at a deposit that waits for the first slot of the finalized epoch.
      liftArith (computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch) =
        .ok finalizedSlot ∧
      -- The pass over the whole queue, with nothing processed yet, gives `pass`.
      passPendingDeposits config checks (depositWaits state finalizedSlot) nextEpoch available
          state 0 0 #[] (state.pendingDeposits electra).data.toList = .ok pass ∧
        -- The state `after` is that of the pass, with the queue `pending` and the churn `carried`.
        after = { pass.1.state with
          pendingDeposits := fun _ => pending, depositBalanceToConsume := fun _ => carried } ∧
        -- The queue holds the deposits that the pass did not reach, then those it postponed.
        pending.data = pass.1.rest.toArray ++ pass.1.postponed ∧
        -- The churn `carried` goes to the next epoch.
        carried.toNat =
          -- If the pass records that it reached the churn, the churn it did not use carries over.
          if pass.1.churnReached then available.toNat - pass.1.processed.toNat
          -- Otherwise none carries over to the next epoch.
          else 0 := by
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
theorem processPendingDeposits_pass
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after) :
    -- Some values and a pass witness the step.
    ∃ nextEpoch churn available finalizedSlot pass,
      -- The pass reads the next epoch.
      liftArith (addChecked (getCurrentEpoch state) 1) = .ok nextEpoch ∧
      -- The churn of deposits is `churn`, which from Gloas is the churn of activations alone.
      depositChurnLimitAtFork config state = .ok churn ∧
      -- The churn available is the churn left from the last epoch and the churn of deposits.
      liftArith (addChecked (state.depositBalanceToConsume electra) churn) = .ok available ∧
      -- A deposit waits while its slot is after the first slot of the finalized epoch.
      liftArith (computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch) =
        .ok finalizedSlot ∧
      -- The pass over the whole queue, with nothing processed yet, gives `pass`.
      passPendingDeposits config checks (depositWaits state finalizedSlot) nextEpoch available
          state 0 0 #[] (state.pendingDeposits electra).data.toList = .ok pass ∧
        -- The registry and the balances are those of the pass.
        after.validators = pass.1.state.validators ∧ after.balances = pass.1.state.balances ∧
        -- The queue holds the deposits that the pass did not reach, then those it postponed.
        (after.pendingDeposits electra).data = pass.1.rest.toArray ++ pass.1.postponed ∧
        -- The balance left to consume of `after` goes to the next epoch.
        (after.depositBalanceToConsume electra).toNat =
          -- If the pass records that it reached the churn, the churn it did not use carries over.
          if pass.1.churnReached then available.toNat - pass.1.processed.toNat
          -- Otherwise none carries over to the next epoch.
          else 0 := by
  obtain ⟨nextEpoch, churn, available, finalizedSlot, pass, _, _, next, rate, budget, finalized,
    passed, rfl, pending, carried⟩ := processPendingDeposits_pass_writes computed
  exact ⟨nextEpoch, churn, available, finalizedSlot, pass, next, rate, budget, finalized,
    passed, rfl, rfl, pending, carried⟩

/-- Within the limit, ready deposits to exiting, unwithdrawn validators are postponed. -/
private theorem passPendingDeposits_prepend_exiting
    -- The stop test `stop`, the next epoch `nextEpoch` and the churn `available` of the pass.
    {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available : Gwei}
    -- The count `count`, the postponed deposits `postponed`, and the deposits `lead` then `tail`.
    {count : Nat} {postponed : Array PendingDeposit} {lead tail : List PendingDeposit}
    {pass : PendingDepositsPass preset fork}
    -- The stop test is false for each deposit of `lead`.
    (targets : ∀ d ∈ lead, stop d = false ∧
      -- The key of each deposit of `lead` belongs to a validator that exits and is not withdrawn.
      depositTargetStatus state nextEpoch d.pubkey = .ok (true, false))
    -- The count plus the length of `lead` is within the limit of pending deposits per epoch.
    (within : count + lead.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The pass over `tail`, with `lead` postponed and counted, gives `pass`.
    (suffix : (passPendingDeposits config checks stop nextEpoch available state 0
      (count + lead.length) (postponed ++ lead.toArray) tail).toOption.map Subtype.val =
        some pass) :
    -- The pass over `lead` then `tail` gives `pass` too.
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

/-- A deposit beyond the churn stops the pass after a postponed prefix shorter than the limit. -/
theorem processPendingDeposits_carries_available_of_exiting_prefix_below_limit
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork} {lead tail : List PendingDeposit} {deposit : PendingDeposit}
    {finalizedSlot : Slot} {churn available : Gwei}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after)
    -- The queue is the prefix `lead`, then `deposit`, then `tail`.
    (queue : (state.pendingDeposits electra).data.toList = lead ++ deposit :: tail)
    -- The prefix is shorter than the limit of pending deposits per epoch.
    (below : lead.length < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The slot is the first slot of the finalized epoch.
    (start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- Each deposit of the prefix does not wait, and its validator exits and is not withdrawn.
    (exiting : ∀ d ∈ lead, depositWaits state finalizedSlot d = false ∧
      depositTargetStatus state (getCurrentEpoch state + 1) d.pubkey = .ok (true, false))
    -- The next deposit does not wait.
    (ready : depositWaits state finalizedSlot deposit = false)
    -- No validator has the key of `deposit`, or the first with it neither exits nor is withdrawn.
    (active : depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey =
      .ok (false, false))
    -- The churn of deposits is `churn`.
    (rate : depositChurnLimitAtFork config state = .ok churn)
    -- The churn available is the churn left from the last epoch plus `churn`.
    (budget : addChecked (state.depositBalanceToConsume electra) churn = .ok available)
    -- The churn available is less than the amount of `deposit`.
    (exceeds : available < deposit.amount) :
    -- Some queue `pending` is the queue after the epoch.
    ∃ pending,
      -- The epoch credits nothing: only the queue and the churn carried over change.
      after = { state with
        -- The queue becomes `pending`, and all the churn available carries over.
        pendingDeposits := fun _ => pending, depositBalanceToConsume := fun _ => available } ∧
      -- The epoch moves the prefix behind the rest of the queue.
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
  have stopped : (passPendingDeposits config checks (depositWaits state finalizedSlot)
      (getCurrentEpoch state + 1) available state 0 lead.length lead.toArray
        (deposit :: tail)).toOption.map Subtype.val =
        some ⟨state, deposit :: tail, lead.toArray, 0, true⟩ := by
    unfold passPendingDeposits
    simp only [bind, Except.bind, pure, Except.pure]
    rw [ite_eq_right (by simp [ready, Nat.not_le.mpr below])]
    simp [liftAccessor, liftArith, Except.mapError, active, addChecked_zero_left, exceeds,
      Except.toOption]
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

/-- After exactly the per-epoch limit of postponed deposits, the epoch credits nothing. -/
theorem processPendingDeposits_carries_zero_of_exiting_prefix_at_limit
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork} {lead tail : List PendingDeposit} {finalizedSlot : Slot}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after)
    -- The queue is the prefix `lead`, then `tail`.
    (queue : (state.pendingDeposits electra).data.toList = lead ++ tail)
    -- The prefix holds exactly the limit of pending deposits per epoch.
    (limit : lead.length = preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The slot is the first slot of the finalized epoch.
    (start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- Each deposit of the prefix does not wait, and its validator exits and is not withdrawn.
    (exiting : ∀ d ∈ lead, depositWaits state finalizedSlot d = false ∧
      depositTargetStatus state (getCurrentEpoch state + 1) d.pubkey = .ok (true, false)) :
    -- Some queue `pending` is the queue after the epoch.
    ∃ pending,
      -- The epoch credits nothing: only the queue and the churn carried over change.
      after = { state with
        -- The queue becomes `pending`, and no churn carries over.
        pendingDeposits := fun _ => pending, depositBalanceToConsume := fun _ => 0 } ∧
      -- The epoch moves the prefix behind the rest of the queue.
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
  --
  -- Before PQ: from PQ a legacy deposit may make its validator exit within the pass.
  used : fork < .pq → pass.processed.toNat = processed.toNat + pendingAmount (read.filter
      fun deposit =>
        (depositTargetStatus state nextEpoch deposit.pubkey).toOption == some (false, false))
  -- `applied` holds the deposits of `read` that are not in `moved`.
  appliedFilter : fork < .pq → applied = read.filter fun deposit =>
      (depositTargetStatus state nextEpoch deposit.pubkey).toOption != some (true, false)
  -- `moved` holds exactly the deposits of `read` whose validator exits and is not withdrawn.
  --
  -- As for the churn, the validators are those at the start of the pass.
  movedFilter : fork < .pq → moved = read.filter fun deposit =>
      (depositTargetStatus state nextEpoch deposit.pubkey).toOption == some (true, false)
  -- The tests of a deposit that the pass reads succeed, so the filters may read them as options.
  --
  -- They succeed at the start of the pass, at every fork.
  statusOk : ∀ deposit ∈ read, ∃ status,
    depositTargetStatus state nextEpoch deposit.pubkey = .ok status

/-- A pass reads a prefix of its deposits, applies some of them and postpones the others. -/
theorem passPendingDeposits_applied {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available : Gwei} :
    -- The deposits, the state, the churn used, the count, the postponed deposits and the result.
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass},
      -- The pass over `deposits` gives `pass`.
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits = .ok pass →
      -- Some lists `read`, `applied` and `moved` witness the pass.
      ∃ read applied moved : List PendingDeposit,
        -- The pass reads `read`, applies `applied`, postpones `moved` and counts its churn.
        PassPendingDepositsFacts config checks stop nextEpoch available state processed count
          -- It postpones exactly the deposits of `read` whose validator exits and is not withdrawn.
          postponed deposits pass.1 read applied moved
  | [], _, _, _, _, _, computed => by
    simp only [passPendingDeposits, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨[], [], [], rfl, by simp, by simp, List.nil_sublist _, List.nil_sublist _,
      List.Perm.refl _, rfl, by simp, by simp, by simp, fun _ => by simp [pendingAmount],
      fun _ => rfl, fun _ => rfl, by simp⟩
  | deposit :: rest, state, processed, count, postponed, pass, computed => by
    unfold passPendingDeposits at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · rename_i stopped
      cases computed
      refine ⟨[], [], [], rfl, by simp, by simp, List.nil_sublist _, List.nil_sublist _,
        List.Perm.refl _, rfl, by simp, ?_, by simp, fun _ => by simp [pendingAmount],
        fun _ => rfl, fun _ => rfl, by simp⟩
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
          statusOk := List.forall_mem_cons.mpr ⟨⟨status, liftAccessor_ok.mp found⟩,
            fun _ member => have ⟨_, ok⟩ := facts.statusOk _ member
              (depositTargetStatus_ok_of_applyPendingDeposit step ok).elim (⟨_, ·⟩) (⟨_, ·⟩)⟩ }⟩
      · simp only [List.foldlM_cons, bind, Except.bind, step]
        exact facts.applies
      all_goals
        -- The rest of the pass tests the state after the deposit, which keeps both tests per key.
        intro early
        have kept := depositTargetStatus_applyPendingDeposit early step
      · have used := facts.used early
        rw [kept] at used
        -- A deposit credited outside the churn takes none of it.
        have outside :
            (some status == some (false, false)) = false := by
          rw [some_beq_false_false]; simp [isWithdrawn]
        simp only [List.filter_cons, known, outside, Bool.false_eq_true, ↓reduceIte, used]
      · have filtered := facts.appliedFilter early
        rw [kept] at filtered
        simp only [List.filter_cons, known, bne, notMoved, Bool.not_false, ↓reduceIte, filtered]
      · have filtered := facts.movedFilter early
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
      · intro early
        have used := facts.used early
        -- A deposit postponed takes no churn.
        have outside :
            (some status == some (false, false)) = false := by
          rw [some_beq_false_false]; simp [isExited]
        simp only [List.filter_cons, known, outside, Bool.false_eq_true, ↓reduceIte, used]
      · intro early
        have filtered := facts.appliedFilter early
        simp only [List.filter_cons, known, bne, isMoved, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, filtered]
      · intro early
        have filtered := facts.movedFilter early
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
        fun _ => by simp [pendingAmount], fun _ => rfl, fun _ => rfl,
        by simp⟩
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
        statusOk := List.forall_mem_cons.mpr ⟨⟨status, liftAccessor_ok.mp found⟩,
          fun _ member => have ⟨_, ok⟩ := facts.statusOk _ member
            (depositTargetStatus_ok_of_applyPendingDeposit step ok).elim (⟨_, ·⟩) (⟨_, ·⟩)⟩ }⟩
    · simp only [List.foldlM_cons, bind, Except.bind, step]
      exact facts.applies
    all_goals
      -- The rest of the pass tests the state after the deposit, which keeps both tests at each key.
      intro early
      have kept := depositTargetStatus_applyPendingDeposit early step
    · have used := facts.used early
      rw [kept] at used
      simp only [List.filter_cons, known, inside, ↓reduceIte, pendingAmount, List.map_cons,
        List.sum_cons] at used ⊢
      omega
    · have filtered := facts.appliedFilter early
      rw [kept] at filtered
      simp only [List.filter_cons, known, bne, notMoved, Bool.not_false, ↓reduceIte, filtered]
    · have filtered := facts.movedFilter early
      rw [kept] at filtered
      simp only [List.filter_cons, known, notMoved, Bool.false_eq_true, ↓reduceIte, filtered]

/-- A reflexive, transitive relation holds across a pass over the pending deposits. -/
theorem passPendingDeposits_of
    -- A relation `R` between states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- It is reflexive.
    (refl : ∀ s, R s s)
    -- It is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It holds across the application of each deposit.
    (admit : ∀ {s t} {d : PendingDeposit},
      applyPendingDeposit config checks s d = .ok t → R s t)
    -- The stop test `stop`, the next epoch `nextEpoch` and the churn `available` of a pass.
    {stop : PendingDeposit → Bool} {nextEpoch : Epoch} {available : Gwei}
    -- The deposits `deposits`, the state `state` and the churn used `processed`.
    {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
    -- The count `count`, the postponed deposits `postponed`, and the result `pass`.
    {count : Nat} {postponed : Array PendingDeposit} {pass}
    -- The pass over `deposits` gives `pass`.
    (computed : passPendingDeposits config checks stop nextEpoch available state processed count
      postponed deposits = .ok pass) :
    -- The relation holds from `state` to the state of the pass.
    R state pass.1.state := by
  obtain ⟨_, _, _, facts⟩ := passPendingDeposits_applied computed
  exact foldlM_ok_invariant (R state) (fun _ _ _ prior ok => trans prior (admit ok)) (refl _)
    facts.applies

/-- The pending-deposit step preserves a relation through the pass and its final write. -/
theorem processPendingDeposits_of
    -- A relation `R` between states.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- It is reflexive.
    (refl : ∀ s, R s s)
    -- It is transitive.
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It holds across the application of each deposit.
    (admit : ∀ {s t} {d : PendingDeposit},
      applyPendingDeposit config checks s d = .ok t → R s t)
    -- It holds across a write of the queue and of the balance left to consume.
    (finish : ∀ s pending carried,
      R s { s with pendingDeposits := pending, depositBalanceToConsume := carried })
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after) :
    -- The relation holds from `state` to `after`.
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
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey credentials amount extras = .ok after) :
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
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey credentials amount extras = .ok after) :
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

/-- The pending deposits of an epoch read a prefix of the queue, at most the limit per epoch. -/
theorem processPendingDeposits_postponed
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork} (early : fork < .pq)
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after) :
    -- Some prefix, rest, applied state, new queue and churn carried witness the step.
    ∃ (read rest : List PendingDeposit) (next : BeaconState preset fork)
        (pending : PendingDeposits preset fork) (carried : Gwei),
      -- The epoch reads the prefix `read` of the queue, before `rest`.
      (state.pendingDeposits electra).data.toList = read ++ rest ∧
        -- The postponed ones move to the end of the queue in order.
        -- Withdrawn means withdrawable before the next epoch.
        pending.data.toList = rest ++ read.filter (fun deposit =>
          -- A deposit is postponed if its validator in the state before exits and is not withdrawn.
          (depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey).toOption ==
            some (true, false)) ∧
        -- The epoch reads at most the limit per epoch.
        read.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        -- The two tests of each deposit read succeed.
        (∀ deposit ∈ read, ∃ status,
          depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey = .ok status) ∧
        -- The epoch applies the other deposits read in order, from `state` to `next`.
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
  rw [facts.appliedFilter early] at applies
  refine ⟨read, pass.1.rest, pass.1.state, pending, carried, facts.split, ?_,
    by simpa using facts.bounded, facts.statusOk, applies, result⟩
  rw [queue, ← facts.movedFilter early]
  simp [facts.pushed]

/-- An epoch postpones exactly the deposits read whose validator exits and is not withdrawn. -/
theorem processPendingDeposits_postponed_epochs
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork} (early : fork < .pq)
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after) :
    -- Some prefix, rest, applied state, new queue and churn carried witness the step.
    ∃ (read rest : List PendingDeposit) (next : BeaconState preset fork)
        (pending : PendingDeposits preset fork) (carried : Gwei),
      -- The epoch reads a prefix of the queue.
      (state.pendingDeposits electra).data.toList = read ++ rest ∧
        -- It moves the postponed ones to the end of the queue in order.
        pending.data.toList = rest ++ read.filter (fun deposit =>
          -- The validator of a deposit is the first with its key in the state before.
          (state.validators.data.find? (·.pubkey == deposit.pubkey)).any fun validator =>
            -- That validator has an exit epoch below `2^64 - 1`, the far future.
            --
            -- The far future: Phase 0 beacon chain specification, §Constants, Misc.
            validator.exitEpoch.toNat < 2 ^ 64 - 1 &&
              -- That validator also has a withdrawable epoch above the current epoch.
              (getCurrentEpoch state).toNat < validator.withdrawableEpoch.toNat) ∧
        -- The epoch reads at most the limit per epoch.
        read.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        -- The epoch applies the other deposits read in order, from `state` to `next`.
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
    processPendingDeposits_postponed early computed
  -- Each filter reads the two tests of a deposit read, which succeed and give them in epochs.
  have tests : ∀ deposit ∈ read,
      ((depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey).toOption ==
        some (true, false)) =
      ((state.validators.data.find? (·.pubkey == deposit.pubkey)).any fun validator =>
        validator.exitEpoch.toNat < 2 ^ 64 - 1 &&
          (getCurrentEpoch state).toNat < validator.withdrawableEpoch.toNat) := by
    intro deposit member
    obtain ⟨status, ok⟩ := statusOk deposit member
    rw [ok, depositTargetStatus_of_ok ok, plusOne, depositRegistryKey_of_lt_pq early]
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

/-- The queue before splits into the deposits added, the deposits dropped, and the queue after. -/
theorem processPendingDeposits_partition
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after)
    -- The registry and the balances of `state` have one entry for each validator.
    (holds : BalancesMatch state) :
    -- Some deposits `added` and `dropped` witness the step.
    ∃ added dropped : List PendingDeposit,
      -- They, then the queue after, are a permutation of the queue before.
      (added ++ dropped ++ (after.pendingDeposits electra).data.toList).Perm
          (state.pendingDeposits electra).data.toList ∧
        -- Each deposit of `dropped` is droppable at `state`.
        (∀ deposit ∈ dropped, DepositDroppable config checks state deposit) ∧
        -- The sum of the balances rises by the amounts of `added`.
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

/-- A deposit leaves the queue of an epoch only if its slot is at most `finalizedSlot`. -/
theorem processPendingDeposits_finalized
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork} {finalizedSlot : Slot}
    {deposit : PendingDeposit}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after)
    -- The slot `finalizedSlot` is the first slot of the finalized epoch.
    (start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The queue after holds fewer copies of `deposit` than the queue before.
    (fewer : (after.pendingDeposits electra).data.toList.count deposit <
      (state.pendingDeposits electra).data.toList.count deposit) :
    -- The slot of `deposit` is at most `finalizedSlot`.
    deposit.slot ≤ finalizedSlot ∧
      -- While deposits of the old mechanism remain, that slot is at most the genesis slot.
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
  exact depositWaits_eq_false_iff.mp (facts.noneStop deposit (List.count_pos_iff.mp (by omega)))

/-- A ready first deposit that fits in the churn is applied, and the pass goes on with the rest. -/
private theorem passPendingDeposits_apply_head_of_fits {stop : PendingDeposit → Bool}
    {nextEpoch : Epoch} {available : Gwei}
    {t : BeaconState preset fork} {d : PendingDeposit} {rest deposits : List PendingDeposit} {p}
    -- The stop test is false for `d`.
    (ready : stop d = false)
    -- The limit of pending deposits per epoch is not zero.
    (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The key of `d` belongs to no validator that exits or is withdrawn.
    (status : depositTargetStatus t nextEpoch d.pubkey = .ok (false, false))
    -- The amount of `d` fits in the churn available.
    (fits : ¬ available < d.amount)
    -- The deposits are `d`, then `rest`.
    (head : deposits = d :: rest)
    -- The pass over the deposits, with no churn taken yet, gives `p`.
    (passed : passPendingDeposits config checks stop nextEpoch available t 0 0 #[] deposits =
      .ok p) :
    -- Applying `d` to `t` gives `v`.
    ∃ v p', applyPendingDeposit config checks t d = .ok v ∧
      -- The pass over `rest` from `v`, with the amount of `d` taken and one read, gives `p'`.
      passPendingDeposits config checks stop nextEpoch available v d.amount 1 #[] rest = .ok p' ∧
      -- The two passes end with the same result.
      p.1 = p'.1 := by
  have room' : ¬ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ 0 := by omega
  subst deposits
  rw [passPendingDeposits] at passed
  cases applied : applyPendingDeposit config checks t d with
  | error =>
    simp only [ready, room', decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      liftAccessor, liftArith, status, addChecked_zero_left, Except.mapError, bind,
      Except.bind, fits, applied, reduceCtorEq] at passed
  | ok v =>
    cases later :
        passPendingDeposits config checks stop nextEpoch available v d.amount 1 #[] rest with
    | error =>
      simp only [ready, room', decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        liftAccessor, liftArith, status, addChecked_zero_left, Except.mapError, bind,
        Except.bind, fits, applied, Nat.zero_add, later, reduceCtorEq] at passed
    | ok p' =>
      simp only [ready, room', decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        liftAccessor, liftArith, status, addChecked_zero_left, Except.mapError, bind,
        Except.bind, fits, applied, Nat.zero_add, later, pure, Except.pure, Except.ok.injEq]
        at passed
      exact ⟨v, p', rfl, later, congrArg Subtype.val passed.symm⟩

/-- A ready queue of one deposit that fits in the churn is applied, and the pass ends. -/
private theorem passPendingDeposits_single_of_fits {stop : PendingDeposit → Bool}
    {nextEpoch : Epoch} {available : Gwei}
    {t v : BeaconState preset fork} {d : PendingDeposit} {deposits : List PendingDeposit}
    -- The stop test is false for `d`.
    (ready : stop d = false)
    -- The limit of pending deposits per epoch is not zero.
    (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The key of `d` belongs to no validator that exits or is withdrawn.
    (status : depositTargetStatus t nextEpoch d.pubkey = .ok (false, false))
    -- The amount of `d` fits in the churn available.
    (fits : ¬ available < d.amount)
    -- Applying `d` to `t` gives `v`.
    (applied : applyPendingDeposit config checks t d = .ok v)
    -- The queue is `d` alone.
    (alone : deposits = [d]) :
    -- The pass, with no churn taken yet, succeeds.
    passPendingDeposits config checks stop nextEpoch available t 0 0 #[] deposits =
      -- It ends at `v` with no deposit left or postponed and `d.amount` used, short of the churn.
      .ok
        ⟨{ state := v
           rest := []
           postponed := #[]
           processed := d.amount
           churnReached := false },
          (by simp [alone])⟩ := by
  have room' : ¬ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ≤ 0 := by omega
  subst deposits
  rw [passPendingDeposits]
  simp only [ready, room', decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    liftAccessor, liftArith, status, addChecked_zero_left, Except.mapError, bind,
    Except.bind, fits, pure, Except.pure, applied, passPendingDeposits]

/-- The pending deposits overflow when the churn carried and the churn of deposits reach `2^64`. -/
theorem processPendingDeposits_eq_error_of_available_overflow {electra : .pectra ≤ fork}
    {churn : Gwei}
    (rate : depositChurnLimitAtFork config state = .ok churn)
    (overflow : 2 ^ 64 ≤ (state.depositBalanceToConsume electra).toNat + churn.toNat) :
    processPendingDeposits config checks state electra =
      .error (.accessor (.arith .overflow)) := by
  have over : addChecked (state.depositBalanceToConsume electra) churn = .error .overflow :=
    addChecked_error_iff.mpr ⟨rfl, overflow⟩
  unfold processPendingDeposits
  -- The next epoch overflows first, or it fits and the churn available overflows.
  cases next : addChecked (getCurrentEpoch state) 1 with
  | error fault =>
    obtain ⟨rfl, -⟩ := addChecked_error_iff.mp next
    simp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind]
  | ok _ => simp only [liftAccessor, liftArith, Except.mapError, bind, Except.bind, rate, over]

/-- When an epoch succeeds, a ready deposit at the front that fits in the churn leaves the queue. -/
theorem processPendingDeposits_count_lt_of_head_fits
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {deposit : PendingDeposit} {rest : List PendingDeposit} {churn : Gwei}
    {finalizedSlot : Slot}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after)
    -- The queue is `deposit` at the front, then `rest`.
    (queue : (state.pendingDeposits electra).data.toList = deposit :: rest)
    -- The epoch reads at least one deposit.
    (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The slot is the first slot of the finalized epoch.
    (start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The deposit does not wait.
    (ready : depositWaits state finalizedSlot deposit = false)
    -- No validator has its key, or the first one with it neither exits nor is withdrawn.
    (active : depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey =
      .ok (false, false))
    -- The churn of deposits is `churn`.
    (rate : depositChurnLimitAtFork config state = .ok churn)
    -- The deposit fits in the churn carried and `churn`.
    (fits : deposit.amount.toNat ≤ (state.depositBalanceToConsume electra).toNat + churn.toNat) :
    -- Applying the deposit to the state before the epoch succeeds.
    (∃ applied, applyPendingDeposit config checks state deposit = .ok applied) ∧
      -- Fewer copies of the deposit remain in the queue.
      (after.pendingDeposits electra).data.toList.count deposit <
        (state.pendingDeposits electra).data.toList.count deposit := by
  obtain ⟨nextEpoch, readChurn, available, readSlot, pass, next, readRate, budget, finalized,
    passed, -, -, queued, -⟩ := processPendingDeposits_pass computed
  -- The values that the step reads are those of the hypotheses.
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at next
  obtain rfl : nextEpoch = getCurrentEpoch state + 1 :=
    UInt64.toNat_inj.mp (next.2.trans (toNat_add_of_lt next.1).symm)
  obtain rfl : readChurn = churn := Except.ok.inj (readRate.symm.trans rate)
  obtain rfl : readSlot = finalizedSlot :=
    Except.ok.inj ((mapError_ok_iff.mp finalized).symm.trans start)
  have added := (addChecked_ok_iff.mp (mapError_ok_iff.mp budget)).2
  have within : ¬ available < deposit.amount := by
    rw [UInt64.lt_iff_toNat_lt]
    omega
  obtain ⟨applied, later, computedApplied, computedLater, same⟩ :=
    passPendingDeposits_apply_head_of_fits ready room active within queue passed
  refine ⟨⟨applied, computedApplied⟩, ?_⟩
  -- The rest of the pass moves no more copies of the deposit than the rest of the queue holds.
  obtain ⟨_, _, _, facts⟩ := passPendingDeposits_applied computedLater
  have bound := facts.movedSublist.count_le deposit
  have split := congrArg (List.count deposit) facts.split
  rw [queued, same, queue]
  simp only [Array.toList_append, facts.pushed, List.nil_append, List.count_append,
    List.count_cons_self] at split ⊢
  omega

/-- A queue of one ready deposit that fits in the churn available ends empty. -/
theorem processPendingDeposits_eq_of_single_fits
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {deposit : PendingDeposit} {churn : Gwei} {finalizedSlot : Slot}
    {applied : BeaconState preset fork}
    -- The next epoch fits in 64 bits.
    (next : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    -- The queue holds only `deposit`.
    (queue : (state.pendingDeposits electra).data.toList = [deposit])
    -- The epoch reads at least one deposit.
    (room : 0 < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    -- The slot is the first slot of the finalized epoch.
    (start : computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The deposit does not wait.
    (ready : depositWaits state finalizedSlot deposit = false)
    -- No validator has its key, or the first one with it neither exits nor is withdrawn.
    (active : depositTargetStatus state (getCurrentEpoch state + 1) deposit.pubkey =
      .ok (false, false))
    -- The churn of deposits is `churn`.
    (rate : depositChurnLimitAtFork config state = .ok churn)
    -- The deposit fits in the churn carried and `churn`.
    (fits : deposit.amount.toNat ≤ (state.depositBalanceToConsume electra).toNat + churn.toNat)
    -- The sum of the churn carried and `churn` is below `2^64`.
    (sum : (state.depositBalanceToConsume electra).toNat + churn.toNat < 2 ^ 64)
    -- Applying the deposit to `state` gives `applied`.
    (applies : applyPendingDeposit config checks state deposit = .ok applied) :
    -- Some queue `pending` is empty.
    ∃ pending : PendingDeposits preset fork, pending.data = #[] ∧
      -- The epoch is the deposit applied, with the queue `pending` and no churn carried over.
      processPendingDeposits config checks state electra =
        .ok { applied with
          pendingDeposits := fun _ => pending, depositBalanceToConsume := fun _ => 0 } := by
  have within : ¬ state.depositBalanceToConsume electra + churn < deposit.amount := by
    rw [UInt64.lt_iff_toNat_lt, toNat_add_of_lt sum]
    omega
  -- The pass applies the deposit, takes its amount of churn and reaches the end of the queue.
  have passed := passPendingDeposits_single_of_fits ready room active within applies queue
  unfold processPendingDeposits
  simp only [liftAccessor, liftArith, addChecked_of_lt (b := 1) next, rate, addChecked_of_lt sum,
    start, Except.mapError, bind, Except.bind, passed, Bool.false_eq_true, ↓reduceIte, pure,
    Except.pure]
  exact ⟨_, rfl, rfl⟩

namespace HezeDeposits

/-! ## The first deposit a Heze pass cannot read

A deposit to a new key takes churn even if [EIP-8365] rejects it.

[EIP-8365]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8365.md#deposit-processing
-/

variable {s out : BeaconState preset .hegota} {available : Gwei} {finalized : Slot}
  {read rest : List PendingDeposit}

/-- The first validator with the key exits and is not yet withdrawn. -/
def postpone (s : BeaconState preset .hegota) (d : PendingDeposit) : Bool :=
  (depositTargetStatus s (getCurrentEpoch s + 1) d.pubkey).toOption == some (true, false)

/-- Only deposits to keys that neither exit nor are withdrawn take churn. -/
def charge (s : BeaconState preset .hegota) (ds : List PendingDeposit) : Nat :=
  pendingAmount (ds.filter fun d =>
    (depositTargetStatus s (getCurrentEpoch s + 1) d.pubkey).toOption == some (false, false))

/-- All deposits in the prefix are final and together fit both limits. -/
def Fits (s : BeaconState preset .hegota) (available : Gwei) (finalized : Slot)
    (ds : List PendingDeposit) : Prop :=
  (∀ d ∈ ds, d.slot ≤ finalized) ∧ ds.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
    charge s ds ≤ available.toNat

theorem charge_append (s : BeaconState preset .hegota) (xs ys : List PendingDeposit) :
    charge s (xs ++ ys) = charge s xs + charge s ys := by
  simp [charge, pendingAmount]

private theorem Fits.prefix {xs ys : List PendingDeposit}
    (fits : Fits s available finalized ys) (pref : xs <+: ys) :
    Fits s available finalized xs := by
  refine ⟨fun d mem => fits.1 d (pref.subset mem), Nat.le_trans pref.length_le fits.2.1, ?_⟩
  obtain ⟨tail, rfl⟩ := List.prefix_iff_exists_eq_append.mp pref
  exact Nat.le_trans (by rw [charge_append]; omega) fits.2.2

private theorem prefix_iff_fits
    -- The pass can read this prefix.
    (fits : Fits s available finalized read)
    -- Extending it by the next entry would break a bound.
    (stop : ∀ d ds, rest = d :: ds → ¬Fits s available finalized (read ++ [d]))
    -- Compare any prefix of the same queue.
    {xs : List PendingDeposit} (pref : xs <+: read ++ rest) :
    -- The bounds decide whether the pass reads all of it.
    xs <+: read ↔ Fits s available finalized xs := by
  refine ⟨fits.prefix, fun ok => ?_⟩
  rcases List.prefix_or_prefix_of_prefix pref (List.prefix_append read rest) with h | h
  · exact h
  obtain ⟨ys, rfl⟩ := List.prefix_iff_exists_eq_append.mp h
  cases ys with
  | nil => simp
  | cons d ds =>
    obtain ⟨tail, eq⟩ := List.prefix_iff_exists_eq_append.mp
      ((List.prefix_append_right_inj read).mp pref)
    exact absurd (ok.prefix ((List.prefix_append_right_inj read).mpr ⟨ds, rfl⟩))
      (stop d (ds ++ tail) eq)

/-- The queue, carry and actual pass at the longest prefix that fits. -/
structure Pass (config : Config) (checks : SignatureChecks)
    (s out : BeaconState preset .hegota) (available : Gwei) (finalized : Slot)
    (read rest : List PendingDeposit) : Prop where
  split : (s.pendingDeposits (by decide)).data.toList = read ++ rest
  prefix_iff : ∀ {xs : List PendingDeposit}, xs <+: read ++ rest →
    (xs <+: read ↔ Fits s available finalized xs)
  queue : (out.pendingDeposits (by decide)).data.toList =
    rest ++ read.filter (postpone s)
  -- Only a finalized head below the count cap can stop the pass on churn.
  carried : (out.depositBalanceToConsume (by decide)).toNat =
    if read.length < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
        rest.head?.any (fun d => d.slot ≤ finalized) then
      available.toNat - charge s read
    else 0
  -- The same pass supplies the stopping position, the churn used and the fold of deposits.
  run : ∃ pass : PendingDepositsPass preset .hegota,
    (passPendingDeposits config checks (depositWaits s finalized) (getCurrentEpoch s + 1)
      available s 0 0 #[] (s.pendingDeposits (by decide)).data.toList).map Subtype.val =
        .ok pass ∧
    pass.rest = rest ∧ pass.processed.toNat = charge s read ∧
    (read.filter fun d => !postpone s d).foldlM (applyPendingDeposit config checks) s =
      .ok pass.state ∧
    out.validators = pass.state.validators ∧ out.balances = pass.state.balances

/-- A successful Heze pass reads exactly the prefixes that fit the three bounds. -/
theorem pass_of_ok
    -- All entries were queued from Heze.
    (since : ∀ d ∈ (s.pendingDeposits (by decide)).data.toList,
      config.HEZE_FORK_EPOCH ≤ computeEpochAtSlot preset d.slot)
    -- The epoch finishes the pending deposits.
    (ok : processPendingDeposits config checks s (by decide) = .ok out) :
    -- The initial state determines the bounds and the split of the queue.
    ∃ churn available finalized read rest,
      -- At Heze the deposit limit is the activation churn.
      depositChurnLimitAtFork config s = .ok churn ∧
      -- The unused churn carried into this epoch adds to the limit.
      addChecked (s.depositBalanceToConsume (by decide)) churn = .ok available ∧
      -- The first slot of the finalized epoch bounds the deposit slots.
      computeStartSlotAtEpoch preset s.finalizedCheckpoint.epoch = .ok finalized ∧
      -- Every entry read falls under the Heze rule.
      (∀ d ∈ read, config.HEZE_FORK_EPOCH ≤ computeEpochAtSlot preset d.slot) ∧
      -- The prefix and the remaining queue describe the actual pass.
      Pass config checks s out available finalized read rest := by
  obtain ⟨next, churn, budget, slot, pass, added, rate, total, start, passed, validators,
    balances, queue, carried⟩ := processPendingDeposits_pass ok
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at added
  obtain rfl : next = getCurrentEpoch s + 1 :=
    UInt64.toNat_inj.mp (added.2.trans (toNat_add_of_lt added.1).symm)
  obtain ⟨front, applied, moved, facts⟩ := passPendingDeposits_applied passed
  have early : Fork.hegota < .pq := by decide
  have used : pass.1.processed.toNat = charge s front := by
    simpa [charge] using facts.used early
  have ready (d : PendingDeposit) : depositWaits s slot d = false ↔ d.slot ≤ slot := by
    simp [depositWaits_eq_false_iff, bridgeDepositsPending, show ¬Fork.hegota < .fusaka by decide]
  have fits : Fits s budget slot front := by
    refine ⟨fun d mem => (ready d).mp (facts.noneStop d mem), by simpa using facts.bounded, ?_⟩
    rw [← used]
    exact UInt64.le_iff_toNat_le.mp (passPendingDeposits_processed_le passed (by simp))
  -- No application changes the exit or withdrawal tests before PQ, even at a newly added key.
  have same : depositTargetStatus pass.1.state = depositTargetStatus s :=
    foldlM_ok_invariant (fun t => depositTargetStatus t = depositTargetStatus s)
      (fun _ _ _ prior step => (depositTargetStatus_applyPendingDeposit early step).trans prior)
      rfl facts.applies
  have stopped (d ds) (head : pass.1.rest = d :: ds) (final : d.slot ≤ slot)
      (below : front.length < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) :
      budget.toNat < charge s (front ++ [d]) ∧ pass.1.churnReached = true := by
    have stop := facts.stops d ds head
    rw [(ready d).mpr final, Nat.zero_add] at stop
    rcases stop with h | h | ⟨status, over, reached⟩
    · contradiction
    · omega
    rw [same] at status
    rw [used] at over
    rw [charge_append]
    exact ⟨by simpa [charge, pendingAmount, status, Except.toOption] using over, reached⟩
  refine ⟨churn, budget, slot, front, pass.1.rest, rate, mapError_ok_iff.mp total,
    mapError_ok_iff.mp start, fun d mem => since d (by rw [facts.split]; simp [mem]),
    facts.split, fun pref => prefix_iff_fits fits ?_ pref, ?_, ?_, ?_⟩
  · intro d ds head longer
    have below := longer.2.1
    rw [List.length_append, List.length_singleton] at below
    exact Nat.not_lt.mpr longer.2.2
      (stopped d ds head (longer.1 d (by simp)) below).1
  · rw [queue]
    have movedEq : moved = front.filter (postpone s) := facts.movedFilter early
    simp [facts.pushed, movedEq]
  · have reached : pass.1.churnReached = true ↔
        front.length < preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
          pass.1.rest.head?.any (fun d => d.slot ≤ slot) = true := by
      constructor
      · intro hit
        obtain ⟨d, ds, head, final, below⟩ := facts.reached hit
        exact ⟨by simpa using below, by simp [head, (ready d).mp final]⟩
      · rintro ⟨below, final⟩
        cases head : pass.1.rest with
        | nil => simp [head] at final
        | cons d ds => exact (stopped d ds head (by simpa [head] using final) below).2
    simp only [carried, used, reached]
  · refine ⟨pass.1, by rw [passed]; rfl, rfl, used, ?_, validators, balances⟩
    have fold := facts.applies
    rw [facts.appliedFilter early] at fold
    exact fold

end HezeDeposits

end EthLib.Consensus
