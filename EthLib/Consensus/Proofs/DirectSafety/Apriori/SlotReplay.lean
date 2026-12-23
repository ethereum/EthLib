module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Baseline
import Batteries.Data.UInt

/-!
# The replay of a slot

A slot step of a shared run keeps the reserved replay, and so does each quiet block operation.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety.Apriori.Internal

open Base Classical

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

section

open Cryptography.Bls Uint64

/-- A change of BLS credentials to an execution address is quiet.

Neither credential is compounding, so the largest effective balance stays.

Nothing else that a registry step reads changes. -/
private theorem QuietStep.blsChange {fork : Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {signed : SignedBLSToExecutionChange}
    (ok : processBlsToExecutionChange config checks s signed = .ok t)
    (ordered : ExitsOrdered s) : QuietStep electra s t := by
  have held := processBlsToExecutionChange_slashed_exit_assigned ok
  obtain ⟨run, written⟩ := processBlsToExecutionChange_ok ok
  have found := run.validatorOk
  have bls := run.blsPrefix
  have set := run.nextOk
  -- The last line substitutes the state after again, so rewrite onto it instead of substituting.
  rw [show run.next = t from written.symm] at set
  have read : s.validators.data[signed.message.validatorIndex.toNat]? = some run.validator :=
    getValidator_eq_ok_iff.mp found
  have old :
      (run.validator.withdrawalCredentials[0] == COMPOUNDING_WITHDRAWAL_PREFIX[0]) = false := by
    rw [bls]
    decide
  have first : (eth1WithdrawalCredentials signed.message.toExecutionAddress)[0] =
      ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] := by
    simp [eth1WithdrawalCredentials]
  have new : ((eth1WithdrawalCredentials signed.message.toExecutionAddress)[0] ==
      COMPOUNDING_WITHDRAWAL_PREFIX[0]) = false := by
    rw [first]
    decide
  -- An opaque name for the new credentials keeps unification from computing them.
  generalize eth1WithdrawalCredentials signed.message.toExecutionAddress = credentials at set new
  have cap : maxEffectiveBalanceAtFork preset fork
        { run.validator with withdrawalCredentials := credentials } =
      maxEffectiveBalanceAtFork preset fork run.validator := by
    simp only [maxEffectiveBalanceAtFork, getMaxEffectiveBalance,
      hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, old, new]
  have registry := RegistryStep.set read set rfl rfl cap id ⟨fun _ => rfl, fun _ => rfl⟩
    (.inl rfl) (fun _ _ => rfl) (ordered run.validator (Array.mem_of_getElem? read)) ordered
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact ⟨registry, rfl, rfl, rfl, rfl, held⟩

/-- The BLS credential changes of a block record nothing. -/
theorem operationReplay_blsChanges (x : ForkedBeaconState preset) (high : Nat)
    (rounding : Nat → Nat) {fork : Fork} (electra : .pectra ≤ fork)
    {s t : BeaconState preset fork} (body : BeaconBlockBody preset fork)
    (ok : processBlsToExecutionChanges config checks s body = .ok t) :
    OperationReplay (config := config) (checks := checks) x high rounding electra s t [] [] := by
  -- The changes of the block run in order, and from PQ the block holds none.
  rw [processBlsToExecutionChanges, ← Array.foldlM_toList] at ok
  exact operationReplay_quiet
    (foldlM_framePath _ _ ok fun _ _ _ _ eq => .credentials eq)
    (foldlM_step (QuietStep electra) (fun _ => .refl) .trans (·.1.2.2.2.2.2.2) (·.1.2.2.2.1) _
      (fun _ _ _ step ordered _ => QuietStep.blsChange step ordered) _ ok)

/-- The run facts of one block step.

The current epoch stays.

The balance match, the order of exits and withdrawals and the lifecycle from `x` carry. -/
theorem runFacts_of_frame {x : ForkedBeaconState preset} {fork : Fork}
    {a b : BeaconState preset fork} (frame : BlockFrame a b) (life : RegistryLifecycle a b) :
    getCurrentEpoch b = getCurrentEpoch a ∧
    (BalancesMatch a → ExitsOrdered a → RegistryLifecycle x.state a →
      BalancesMatch b ∧ ExitsOrdered b ∧ RegistryLifecycle x.state b) :=
  ⟨by simp only [getCurrentEpoch, frame.slot], fun matched ordered start =>
    ⟨frame.balancesMatch matched, frame.exitsOrdered ordered, start.trans life⟩⟩

theorem runFacts_proposerSlashing {x : ForkedBeaconState preset} {fork : Fork}
    {a b : BeaconState preset fork} {slashing : ProposerSlashing _}
    (ok : processProposerSlashing config checks a slashing = .ok b) :
    getCurrentEpoch b = getCurrentEpoch a ∧
    (BalancesMatch a → ExitsOrdered a → RegistryLifecycle x.state a →
      BalancesMatch b ∧ ExitsOrdered b ∧ RegistryLifecycle x.state b) :=
  runFacts_of_frame (frame_processProposerSlashing ok)
    (registryLifecycle_processProposerSlashing ok)

theorem runFacts_attesterSlashing {x : ForkedBeaconState preset} {fork : Fork}
    {a b : BeaconState preset fork} {slashing : AttesterSlashing preset fork}
    (ok : processAttesterSlashing config checks a slashing = .ok b) :
    getCurrentEpoch b = getCurrentEpoch a ∧
    (BalancesMatch a → ExitsOrdered a → RegistryLifecycle x.state a →
      BalancesMatch b ∧ ExitsOrdered b ∧ RegistryLifecycle x.state b) :=
  runFacts_of_frame (frame_processAttesterSlashing ok)
    (registryLifecycle_processAttesterSlashing ok)

theorem runFacts_voluntaryExits {x : ForkedBeaconState preset} {fork : Fork}
    {a b : BeaconState preset fork} {exits : List SignedVoluntaryExit}
    (ok : exits.foldlM (processVoluntaryExit config checks) a = .ok b) :
    getCurrentEpoch b = getCurrentEpoch a ∧
    (BalancesMatch a → ExitsOrdered a → RegistryLifecycle x.state a →
      BalancesMatch b ∧ ExitsOrdered b ∧ RegistryLifecycle x.state b) := by
  exact runFacts_of_frame (BlockFrame.foldlM (fun _ _ _ one => frame_processVoluntaryExit one) ok)
    (RegistryLifecycle.foldlM (fun _ _ _ one => registryLifecycle_processVoluntaryExit one) ok)

theorem runFacts_withdrawalRequests {x : ForkedBeaconState preset} {fork : Fork}
    {electra : .pectra ≤ fork} {a b : BeaconState preset fork}
    {requests : List WithdrawalRequest}
    (ok : requests.foldlM (processWithdrawalRequest config · electra ·) a = .ok b) :
    getCurrentEpoch b = getCurrentEpoch a ∧
    (BalancesMatch a → ExitsOrdered a → RegistryLifecycle x.state a →
      BalancesMatch b ∧ ExitsOrdered b ∧ RegistryLifecycle x.state b) := by
  exact runFacts_of_frame
      (BlockFrame.foldlM (fun _ _ _ one => frame_processWithdrawalRequest one) ok)
    (RegistryLifecycle.foldlM (fun _ _ _ one => registryLifecycle_processWithdrawalRequest one) ok)

theorem runFacts_blsChanges {x : ForkedBeaconState preset} {fork : Fork}
    {a b : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (ok : processBlsToExecutionChanges config checks a body = .ok b) :
    getCurrentEpoch b = getCurrentEpoch a ∧
    (BalancesMatch a → ExitsOrdered a → RegistryLifecycle x.state a →
      BalancesMatch b ∧ ExitsOrdered b ∧ RegistryLifecycle x.state b) :=
  runFacts_of_frame
    (processBlsToExecutionChanges_step_of BlockFrame BlockFrame.refl
      (fun one two => one.trans two) frame_processBlsToExecutionChange ok)
    (processBlsToExecutionChanges_step_of RegistryLifecycle RegistryLifecycle.refl
      (fun one two => one.trans two) registryLifecycle_processBlsToExecutionChange ok)

theorem runFacts_consolidationRequest {x : ForkedBeaconState preset} {fork : Fork}
    {electra : .pectra ≤ fork} {a b : BeaconState preset fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config a electra request = .ok b) :
    getCurrentEpoch b = getCurrentEpoch a ∧
    (BalancesMatch a → ExitsOrdered a → RegistryLifecycle x.state a →
      BalancesMatch b ∧ ExitsOrdered b ∧ RegistryLifecycle x.state b) :=
  runFacts_of_frame (frame_processConsolidationRequest ok)
    (registryLifecycle_processConsolidationRequest ok)

end

/-- The tags of an initial queue are distinct initial positions. -/
private theorem initialTags_tags (queue : List PendingConsolidation) :
    (initialTags queue).map (·.tag) = (List.range' 0 queue.length).map QueueTag.initial := by
  have spread := List.zipIdx_map_snd 0 queue
  simp only [initialTags, List.map_map]
  rw [← spread, List.map_map]
  rfl

/-- A reserved history from `x`, paying only between distinct keys, gives the selected inputs. -/
private theorem selectedInputs_of_history
    -- A shared run from `g` to `x`, a branch from `x` to `y` read through `high`, and a Gloas flag.
    {g x y : ForkedBeaconState preset} {gloas : Bool}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    -- The branch is supported with the Gloas flag `gloas`.
    (supported : SupportedWith gloas shared tail high)
    -- The balance events of the branch through `high` are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The state `x` is from Electra.
    (electra : .pectra ≤ x.fork)
    -- The rounding, the ownerships, the queue, the tagged payments, the releases and the calls.
    {rounding : Nat → Nat} {before after : Ownership} {queue : List TaggedEntry}
    {payments : List (TaggedEntry × Payment preset)} {allocations : List OwnedRelease}
    {calls : List (IndexedDepartureCall preset config)}
    -- The reserved replay of the events runs from `x` to `y`, from the initial tags of `x`.
    (history : ReservedReplay (config := config) (checks := checks) x high rounding
      x (getCurrentEpoch x.state) y (getCurrentEpoch y.state) 0 0 0 events
      (initialTags (x.state.pendingConsolidations electra).data.toList) queue
      payments allocations calls before after)
    -- Each payment moves its amount from an unslashed, withdrawable source to its target.
    (paying : ∀ pair ∈ payments, Paying pair.2) :
    -- There are calls, final, consumed and paid tags, selected charges and their payments.
    ∃ calls : List (IndexedDepartureCall preset config),
    ∃ final consumed paidTags : List TaggedEntry,
    ∃ selected : List SelectedCharge, ∃ payments : List (Payment preset),
      -- The tag replay of the events from the initial tags ends at `final`.
      FreshPaymentCoverage (config := config) events
        (initialTags (x.state.pendingConsolidations electra).data.toList)
        -- Its fresh paid tags are `paidTags`, paid with `payments`.
        final consumed paidTags payments calls ∧
      -- The consumed and final tags are distinct, and each fresh one points at its call.
      FreshTags (config := config) (consumed ++ final) calls ∧
      -- Each selected charge reads its payment and its fresh paid tag.
      paidTags.Sublist consumed ∧ SelectedPayments selected payments paidTags ∧
      -- The payments are those of the events from sources outside the initial queue.
      ActualPaymentCoverage events payments
        (x.state.pendingConsolidations electra).data.toList := by
  obtain ⟨genesis, _, _, _, _, endEpoch, guard, _, pq⟩ := id supported
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, delayTwo, _⟩ := id guard
    omega
  obtain ⟨consumed, appended, replay, paidSub, pairs, perm, sizes, facts⟩ :=
    history.counters_original.2.2.2.2.2.2.2
  let isFresh : TaggedEntry × Payment preset → Bool := fun pair =>
    pair.1.tag.isFresh
  let fresh := payments.filter isFresh
  have freshMember : ∀ pair ∈ fresh, pair ∈ payments ∧ ∃ n, pair.1.tag = .fresh n := by
    intro pair member
    obtain ⟨inside, chosen⟩ := List.mem_filter.mp member
    refine ⟨inside, ?_⟩
    cases kind : pair.1.tag with
    | fresh n => exact ⟨n, rfl⟩
    | initial p => simp [isFresh, kind] at chosen
  refine ⟨calls, queue, consumed, fresh.map Prod.fst,
    fresh.map (fun pair => ⟨pair.2.source, pair.1.amount, pair.1.epoch, pair.2.epoch⟩),
    fresh.map Prod.snd, ⟨payments, replay, rfl, rfl⟩, ⟨?_, ?_⟩,
    ((List.filter_sublist).map _).trans paidSub, ⟨by simp, by simp, fun i => ?_⟩, ?_⟩
  · -- Initial tags are distinct initial positions; appended tags are distinct fresh positions.
    have appendedTags : appended.map (·.tag) =
        (List.range' 0 appended.length).map QueueTag.fresh := by
      apply List.ext_getElem (by simp)
      intro k inside _
      simpa using (facts k (by simpa using inside)).1
    have nodup : ((initialTags (x.state.pendingConsolidations electra).data.toList ++
        appended).map (·.tag)).Nodup := by
      rw [List.map_append, initialTags_tags, appendedTags, List.nodup_append]
      refine ⟨(List.nodup_range').map fun _ _ same => QueueTag.initial.inj same,
        (List.nodup_range').map fun _ _ same => QueueTag.fresh.inj same, ?_⟩
      intro a left b right same
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp left
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp right
      cases same
    exact (perm.map _).nodup_iff.mpr nodup
  · -- A fresh tag is an appended tag, pointing at its call.
    intro tag member n kind
    rcases List.mem_append.mp (perm.subset member) with initial | added
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp initial
      cases kind
    · obtain ⟨k, inside, rfl⟩ := List.getElem_of_mem added
      obtain ⟨tagEq, called, found, index, amount, epoch⟩ := facts k inside
      rw [kind, Nat.zero_add] at tagEq
      cases tagEq
      exact ⟨called, found, index, amount, epoch⟩
  · -- Each selected charge reads its payment and its fresh tag.
    have inside : i.val < fresh.length := by simpa using i.isLt
    obtain ⟨member, n, kind⟩ := freshMember _ (List.getElem_mem inside)
    obtain ⟨source, target⟩ := pairs _ member
    refine ⟨(fresh[i.val]).2, (fresh[i.val]).1, by simp [inside], by simp [inside],
      paying _ member, ⟨n, kind⟩, source.symm, target.symm, ?_, ?_, ?_, ?_⟩ <;> simp
  · -- The fresh payments are the payments from sources outside the initial queue.
    have lifecycle : ∀ e ∈ events, RegistryLifecycle x.state e.before.state := fun e member =>
      (replay_event_provenance_any_fork shared tail genesis pq.1 high endEpoch events
        replayed e member).1
    have notInitial := history.fresh_not_initial shared genesis electra
      (fun late => pq.2.2.1 (Nat.le_trans late (fork_le_of_chainSteps tail.chainSteps))) delay
      lifecycle
    have covered := history.actual_payment_coverage electra notInitial
    rw [show (((payments.zip allocations).filter fun pair =>
        pair.1.1.tag.isFresh).map
          fun pair => pair.1.2) = fresh.map Prod.snd from
      zip_filter_fst_map isFresh Prod.snd payments allocations
        history.paired_rounds.length_eq] at covered
    exact covered

section

open Cryptography.Bls

/-- The facts at the epoch input of a slot step, read from the run and its cache step. -/
private theorem epochInput_facts
    -- The end state `u` of the runs, and the epoch input `s` of its slot step.
    {g x u : ForkedBeaconState preset}
    {s : BeaconState preset u.fork}
    -- A shared run from `g` to `x`, then a run from `x` to `u`.
    (shared : Run config checks g x) (pre : Run config checks x u)
    -- The runs start at a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its effective-balance caps.
    (caps : CapOrder preset)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (within : PqUncrossed x.fork u.fork)
    (delays : .pq ≤ u.fork → config.WithdrawalDelaysOrdered)
    (backlog : .pq ≤ u.fork → shared.ConsolidationBacklogsBounded)
    -- The cache step takes `u` to `s`.
    (cached : processSlot u.state = .ok s) :
    -- The registry and the balances of `s` have one entry for each validator.
    BalancesMatch s ∧ ExitsOrdered s ∧
      -- The pending sources keep their invariant, exit in order and withdraw after `s`'s epoch.
      PendingConsolidationsOrdered config (getCurrentEpoch s).toNat s ∧
      -- A validator with an exit can withdraw no earlier than the withdrawal delay after it.
      (∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
        v.exitEpoch ≠ FAR_FUTURE_EPOCH →
          v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
            v.withdrawableEpoch.toNat) ∧
      -- Each effective balance is at most the largest one of its validator at the fork.
      (∀ v ∈ s.validators.data,
        v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset u.fork v) ∧
      -- From Electra, no pending consolidation has its target as its source.
      (∀ electra : .pectra ≤ u.fork, ∀ c ∈ (s.pendingConsolidations electra).data.toList,
        c.sourceIndex ≠ c.targetIndex) ∧
      -- The epoch of `s` is no earlier than the epoch of `x`.
      RegistryLifecycle x.state s ∧ getCurrentEpoch x.state ≤ getCurrentEpoch s ∧
      -- The epoch of `s` is before the far future epoch.
      getCurrentEpoch s < FAR_FUTURE_EPOCH := by
  have run := shared.append pre
  have invariant := (run_justified_separated run genesis).1
  have start := currentEpoch_le_of_chainSteps pre.chainSteps
  have bounded := getCurrentEpoch_succ_lt_farFuture twoSlots u.state
  -- The cache step writes only roots and the latest header, so each fact of `u` holds at `s`.
  obtain ⟨_, rfl⟩ := processSlot_ok cached
  -- At PQ the branch starts at PQ, so its states have a backlog that fits vacuously.
  have runBacklog : .pq ≤ u.fork → (shared.append pre).ConsolidationBacklogsBounded := by
    intro late
    rcases within with early | started
    · exact absurd late (Nat.not_le_of_lt early)
    · exact (backlog late).append started pre
  exact ⟨invariant.balancesMatch, invariant.exitsOrdered,
    (shared.append pre).pendingConsolidationsOrdered genesis delay delays runBacklog,
    run.exit_withdrawable_delay genesis delays,
    run.effectiveBalance_capped genesis caps,
    run.pendingConsolidations_apart genesis,
    (pre.registryLifecycle within).trans (.of_data rfl), start,
    UInt64.lt_iff_toNat_lt.mpr (by
      change (getCurrentEpoch u.state).toNat < FAR_FUTURE_EPOCH.toNat
      omega)⟩

/-- Fresh tags keep their source exits along a registry lifecycle, for any sublist of tags. -/
private theorem FreshExits.lifecycle {f h : Fork} {s : BeaconState preset f}
    {t : BeaconState preset h} {queue suffix : List TaggedEntry}
    (held : FreshExits s queue) (life : RegistryLifecycle s t)
    (within : ∀ tag ∈ suffix, tag ∈ queue) : FreshExits t suffix := by
  intro tag member n tagged
  obtain ⟨v, found, epochEq, assigned⟩ := held tag (within tag member) n tagged
  obtain ⟨w, located, kept⟩ := life.validators _ v found
  have same := kept.exitEpoch assigned
  exact ⟨w, located, same ▸ epochEq, same ▸ assigned⟩

end

section

open Cryptography.Bls Uint64

/-- A slot step inside an epoch records no balance event and moves only the slot and roots. -/
private theorem reservedReplay_slot_inside
    -- The window from `x` through `high`, the step from `u` to `v`, and the replay's bookkeeping.
    {x u v : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {queue : List TaggedEntry} {owned : Ownership}
    {eventPosition paymentPosition callPosition : Nat}
    -- The slot step takes `u` to `v`.
    (ok : advanceSlotAcross config checks u = .ok v)
    {events : List (BalanceEvent preset)}
    -- The balance events of the slot step are `events`.
    (replayed : (Step.slot ok).balanceEvents = .ok events)
    -- The next slot is not the first of an epoch.
    (nonlast : ∀ next, addChecked u.state.slot 1 = .ok next →
      next % preset.SLOTS_PER_EPOCH ≠ 0)
    -- The reserve cut holds at `u` for the entries of the queue.
    (reserve : ReserveCut x high u (getCurrentEpoch u.state) (queue.map (·.entry)) owned)
    -- Each fresh tag's amount plus its source's rounding covers that source's original.
    (assignment : AssignmentCut rounding queue owned)
    -- The tagged queue erases to the pending consolidations of `u`.
    (erasure : QueueErasure queue (pendingQueue u))
    -- Each retired key is a validator of `u` with an assigned activation.
    (retired : RetiredActivated u.state owned.retired)
    -- The endpoint covers an unslashed key's capped balance if it exits after `x`, not before `u`.
    (cover : EndpointCoverAll x u owned)
    -- It covers the effective balance of each unslashed validator still to activate at `u`.
    (future : FutureEffectiveCover x u owned) :
    -- The step records no balance event.
    events = [] ∧
      -- So the replay over it is one frame, with the same queue and ownership.
      ReservedReplay (config := config) (checks := checks) x high rounding
        u (getCurrentEpoch u.state) v (getCurrentEpoch v.state)
        eventPosition paymentPosition callPosition [] queue queue [] [] [] owned owned ∧
      -- The retired set carries over to `v`.
      RetiredActivated v.state owned.retired ∧
      -- Both covers carry over to `v`.
      EndpointCoverAll x v owned ∧ FutureEffectiveCover x v owned ∧
      -- No effective balance changes.
      ∀ i, effectiveAt v i = effectiveAt u i := by
  obtain ⟨fork, s⟩ := u
  obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
  have frame := reservedFrame_advanceSlot_inside (config := config) (checks := checks)
    (rounding := rounding) advanceOk nonlast reserve assignment erasure
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advanceOk
  have sum : run.next.toNat = s.slot.toNat + 1 := run.next_toNat
  have notLast := nonlast run.next run.nextOk
  -- Inside an epoch the epoch step keeps the cached state.
  have epochedEq := run.epochedOk
  rw [processEpochIfLastSlot_of_inside notLast, Except.ok.injEq] at epochedEq
  rw [AdvanceSlotRun.result, ← epochedEq] at advancedEq
  -- No upgrade is due off the first slot of an epoch.
  have notDue : upgradeDue config (⟨fork, advanced⟩ : ForkedBeaconState preset) = false := by
    simp [upgradeDue, advancedEq, notLast]
  have stays : v = ⟨fork, advanced⟩ := by
    rw [processUpgrades.eq_def] at upgrades
    simp only [notDue, Bool.false_eq_true, pure, Except.pure] at upgrades
    exact (Except.ok.inj upgrades).symm
  subst stays
  have noCrossing : upgradeBalanceReplay (config := config) (checks := checks)
      (⟨fork, advanced⟩ : ForkedBeaconState preset) = .ok [] := by
    rw [upgradeBalanceReplay.eq_def]
    simp only [notDue, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
  have nextOk := run.liftedNextOk
  simp only [Step.balanceEvents, run.cachedOk, nextOk, notLast, ↓reduceIte, advanceOk, noCrossing,
    bind, Except.bind, pure, Except.pure, List.append_nil, Except.ok.injEq] at replayed
  have sameEpoch : getCurrentEpoch advanced = getCurrentEpoch s := by
    apply UInt64.toNat_inj.mp
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, advancedEq]
    exact nextSlot_epoch_of_inside sum notLast
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  rw [cachedEq] at advancedEq
  subst advancedEq
  refine ⟨replayed.symm, .nil frame, retired.lifecycle (.of_data rfl), ?_,
    futureCover_records (u := s) rfl (UInt64.le_of_eq sameEpoch.symm) future, ?_⟩
  · simpa only [EndpointCoverAll, actualBalanceAt, sameEpoch] using cover
  · intro i
    rfl

/-- The last slot of an epoch, before any upgrade. -/
private theorem reservedReplay_slot_last
    -- The states of the slot from `s`, its recorded events, and the replay's bookkeeping.
    {g x : ForkedBeaconState preset} {fork : Fork}
    {s cached epoched middle : BeaconState preset fork} {nextSlot : Slot}
    {recorded : List (BalanceEvent preset)} {high : Nat} {rounding : Nat → Nat}
    {queue : List TaggedEntry} {owned : Ownership}
    {eventPosition paymentPosition callPosition : Nat}
    -- A shared run from `g` to `x`, then a run from `x` to `s`.
    (shared : Run config checks g x) (pre : Run config checks x ⟨fork, s⟩)
    -- The runs start at a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its effective-balance caps.
    (caps : CapOrder preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The withdrawal delay is at least two epochs.
    (delayTwo : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) (within : PqUncrossed x.fork fork)
    (delays : .pq ≤ fork → config.WithdrawalDelaysOrdered)
    (backlog : .pq ≤ fork → shared.ConsolidationBacklogsBounded)
    -- The epoch of `s` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch s).toNat ≤ high + 1)
    -- The slot runs the cache first, which takes `s` to `cached`.
    (cachedOk : processSlot s = .ok cached)
    -- Then the epoch, through its pending consolidations and suffix, gives `epoched`.
    (epochOk : processEpoch config checks cached = .ok epoched)
    -- Then the slot write sets the next slot, one past the slot of `s`.
    (sum : nextSlot.toNat = s.slot.toNat + 1)
    -- That slot is the first of an epoch.
    (last : nextSlot % preset.SLOTS_PER_EPOCH = 0)
    -- The epoch reaches `middle` before the step of the payments.
    (middleOk : epochBeforePayments config checks cached = .ok middle)
    -- The balance replay of the epoch also reaches `middle`, and records `recorded`.
    (recordOk : epochBalanceReplay (config := config) (checks := checks) cached =
      .ok (middle, recorded))
    -- The reserve cut holds at `s` for the entries of the queue.
    (reserve : ReserveCut x high ⟨fork, s⟩ (getCurrentEpoch s) (queue.map (·.entry)) owned)
    -- Each fresh tag's amount plus its source's rounding covers that source's original.
    (assignment : AssignmentCut rounding queue owned)
    -- The tagged queue erases to the pending consolidations of `s`.
    (erasure : QueueErasure queue (pendingQueue ⟨fork, s⟩))
    -- Each issued token is initial, or comes from an earlier event or payment.
    (prior : OwnershipBefore eventPosition paymentPosition owned)
    -- Each retired key is a validator of `s` with an assigned activation.
    (retired : RetiredActivated s owned.retired)
    -- The endpoint covers an unslashed key's capped balance if it exits after `x`, not before `s`.
    (cover : EndpointCoverAll x ⟨fork, s⟩ owned)
    -- It covers the effective balance of each unslashed validator still to activate at `s`.
    (future : FutureEffectiveCover x ⟨fork, s⟩ owned)
    -- Each fresh tag names a source whose exit is its tag epoch.
    (fresh : FreshExits s queue)
    -- Each queued entry was queued at `x`, or its source had no exit at `x`.
    (provenance : ∀ c ∈ queue.map (·.entry), c ∈ pendingQueue x ∨
      (x.state.validators.data[c.sourceIndex.toNat]?).all (·.exitEpoch == FAR_FUTURE_EPOCH))
    -- The source of each initial tag has an original of zero.
    (initialZero : ∀ tag ∈ queue, ∀ n, tag.tag = .initial n →
      owned.original tag.entry.sourceIndex.toNat = 0) :
    -- There are a new queue, tagged payments, releases and a new ownership.
    ∃ (queue' : List TaggedEntry) (payments : List (TaggedEntry × Payment preset))
      (allocations : List OwnedRelease) (owned' : Ownership),
      -- The reserved replay runs over the slot with the recorded events and no call.
      ReservedReplay (config := config) (checks := checks) x high rounding
        ⟨fork, s⟩ (getCurrentEpoch s) ⟨fork, { epoched with slot := nextSlot }⟩
        (getCurrentEpoch { epoched with slot := nextSlot })
        eventPosition paymentPosition callPosition recorded queue queue' payments allocations []
        owned owned' ∧
      -- The reserved frame holds at the state after, with the new queue and ownership.
      ReservedFrame (config := config) (checks := checks) x high rounding
        ⟨fork, { epoched with slot := nextSlot }⟩ ⟨fork, { epoched with slot := nextSlot }⟩
        (getCurrentEpoch { epoched with slot := nextSlot })
        (getCurrentEpoch { epoched with slot := nextSlot }) queue' owned' owned' ∧
      -- Each issued token is initial, or comes from an event or payment before the new positions.
      OwnershipBefore (eventPosition + recorded.length) (paymentPosition + payments.length)
        owned' ∧
      -- Each retired key of `owned'` is a validator after the slot with an assigned activation.
      RetiredActivated { epoched with slot := nextSlot } owned'.retired ∧
      -- The endpoint cover holds at the state after.
      EndpointCoverAll x ⟨fork, { epoched with slot := nextSlot }⟩ owned' ∧
      -- The future cover holds there too.
      FutureEffectiveCover x ⟨fork, { epoched with slot := nextSlot }⟩ owned' ∧
      -- Each tag of the new queue was in the old queue.
      (∀ tag ∈ queue', tag ∈ queue) ∧
      -- Each recorded event of the consolidations starts where their invariant holds.
      (∀ e ∈ recorded, e.source = .consolidations →
        PendingConsolidationInvariant config e.before.state) ∧
      -- Each payment is at an epoch no later than the epoch of the state after.
      (∀ pair ∈ payments,
        pair.2.epoch ≤ (getCurrentEpoch { epoched with slot := nextSlot }).toNat) ∧
      -- The source of a fresh payment can withdraw no earlier than the delay after its tag epoch.
      (∀ pair ∈ payments, ∀ n, pair.1.tag = .fresh n → ∃ w,
        pair.2.before.state.validators.data[pair.2.source]? = some w ∧
          pair.1.epoch + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
            w.withdrawableEpoch.toNat) ∧
      -- Each payment moves its amount from an unslashed, withdrawable source to its target.
      (∀ pair ∈ payments, Paying pair.2) ∧
      -- With a positive increment, take any set `down` of keys.
      (0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat → ∀ down : Nat → Prop,
        -- Each original at `s` is at most the effective balance, plus one increment on `down`.
        (∀ i, owned.original i ≤ effectiveAt ⟨fork, s⟩ i +
          (if down i then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)) →
        -- That holds after the slot, with one increment also where the effective balance fell.
        ∀ i, owned'.original i ≤ effectiveAt ⟨fork, { epoched with slot := nextSlot }⟩ i +
          (if down i ∨ effectiveAt ⟨fork, { epoched with slot := nextSlot }⟩ i <
              effectiveAt ⟨fork, s⟩ i then
            preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)) := by
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  obtain ⟨matched, exits, ordered, delayed, capped, apartAll, startLife,
    startCurrent, finite⟩ :=
    epochInput_facts (u := ⟨fork, s⟩) shared pre genesis caps delay twoSlots within delays backlog
      cachedOk
  -- The cache keeps the registry, the balances, the slot and the queue.
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  have sameEpoch : getCurrentEpoch cached = getCurrentEpoch s := by
    simp only [getCurrentEpoch, processSlot_slot cachedOk]
  have cacheFrame : ReservedFrame (config := config) (checks := checks) x high rounding
      ⟨fork, s⟩ ⟨fork, cached⟩ (getCurrentEpoch s) (getCurrentEpoch cached) queue owned owned := by
    rw [sameEpoch]
    exact reservedFrame_cache cachedOk reserve assignment erasure
  obtain ⟨_, _, _, _, _, _, cachedErasure, _, cachedReserve⟩ := id cacheFrame
  -- The stages before the payments, as the replay records them.
  obtain ⟨reset, deposited, epoch, depositsOk, consolidationsOk, recordedEq⟩ :=
    funding_epoch_site middleOk recordOk
  -- The epoch's own trace runs the same prefix, so its suffix starts at `middle`.
  have suffixTrace : EpochTrace (EpochStage.action config checks)
      (EpochStage.middleStages ++ EpochStage.tailStages) middle epoched := by
    have trace := processEpoch_trace epochOk
    change EpochTrace _ (EpochStage.prefixStages ++
      (EpochStage.middleStages ++ EpochStage.tailStages)) cached epoched at trace
    obtain ⟨other, headTrace, tailTrace⟩ := EpochTrace.append_iff.mp trace
    have same : other = middle := by
      have run := EpochTrace.run_ok_iff.mpr headTrace
      rw [← epochBeforePayments_eq_run] at run
      exact Except.ok.inj (run.symm.trans middleOk)
    exact same ▸ tailTrace
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have finiteNat := UInt64.lt_iff_toNat_lt.mp finite
  obtain ⟨next, nextOk⟩ : ∃ next, addChecked (getCurrentEpoch cached) 1 = .ok next := by
    refine ⟨getCurrentEpoch cached + 1, addChecked_ok_iff.mpr ⟨?_, ?_⟩⟩
    · simp only [UInt64.toNat_one]
      omega
    · rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have nextNat : next.toNat = (getCurrentEpoch cached).toNat + 1 := by
    simpa only [UInt64.toNat_one] using (addChecked_ok_iff.mp nextOk).2
  -- The cache keeps the registry, the balances and the slot.
  have cachedValidators : cached.validators = s.validators := by rw [cachedEq]
  have cachedBalances : cached.balances = s.balances := by rw [cachedEq]
  have cachedSlot : cached.slot = s.slot := processSlot_slot cachedOk
  have cachedRetired : RetiredActivated cached owned.retired :=
    retired.lifecycle (.of_data (congrArg (·.data) cachedValidators))
  have cachedCover : EndpointCoverAll x ⟨fork, cached⟩ owned :=
    endpointCoverAll_records cachedValidators cachedBalances cachedSlot cover
  have cachedFuture : FutureEffectiveCover x ⟨fork, cached⟩ owned :=
    futureCover_records cachedValidators (UInt64.le_of_eq sameEpoch.symm) future
  -- The queue is the actual pending queue, so it inherits the run's queue facts.
  have queueEq : queue.map (·.entry) = (cached.pendingConsolidations electra).data.toList := by
    rw [cachedErasure]
    simp only [pendingQueue, fundingSources, electra, ↓reduceDIte]
  have entryOf : ∀ tag ∈ queue, tag.entry ∈ (cached.pendingConsolidations electra).data.toList :=
    fun tag member => queueEq ▸ List.mem_map_of_mem member
  have unique : (queue.map (fun tag => tag.entry.sourceIndex)).Nodup := by
    have nodup := (ordered.1 electra).1
    rw [← queueEq, List.map_map] at nodup
    exact nodup
  have apart : ∀ tag ∈ queue, tag.entry.sourceIndex ≠ tag.entry.targetIndex :=
    fun tag member => apartAll electra _ (entryOf tag member)
  have sources : ∀ tag ∈ queue, ∃ w,
      cached.validators.data[tag.entry.sourceIndex.toNat]? = some w ∧
        w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro tag member
    obtain ⟨w, found, activated, _⟩ := (ordered.1 electra).2 _ (entryOf tag member)
    refine ⟨w, found, fun far' => ?_⟩
    rw [far'] at activated
    exact absurd (UInt64.lt_of_le_of_lt activated finite) (UInt64.lt_irrefl _)
  -- The cache keeps the registry, so it stays indexable.
  have cachedIndexable : cached.RegistryIndexable :=
    (frame_processSlot cachedOk).registryIndexable
      (run_justified_separated (shared.append pre) genesis).1.registryIndexable
  have slashedSpan := epochPrefix_slashedSpan pre caps
    cachedOk epoch.toEpochPrefix depositsOk
  have horizon : next.toNat ≤ horizonEnd x high := by
    have epochs : (getCurrentEpoch cached).toNat = (getCurrentEpoch s).toNat := by
      rw [sameEpoch]
    unfold horizonEnd driftHorizon
    omega
  obtain ⟨_, suffix, _, payments, allocations, final, pass, _, _, replayed, frameEnd, ownedEnd,
    retiredEnd, coverEnd, futureEnd, effectiveBound⟩ :=
    reservedReplay_epochNext_lowered (x := x) (high := high) (rounding := rounding)
      (eventPosition := eventPosition) (paymentPosition := paymentPosition)
      (callPosition := callPosition) electra cachedIndexable delay matched epoch depositsOk
      consolidationsOk
      suffixTrace cachedReserve assignment cachedErasure prior cachedRetired cachedCover
      cachedFuture startLife (UInt64.lt_of_le_of_lt startCurrent finite) startCurrent ordered
      exits finite delayed delayTwo nextOk twoSlots capped unique apart sources
      initialZero slashedSpan horizon
      (shared.pendingConsolidationsOrdered genesis delay
        (fun late => delays (Nat.le_trans late (fork_le_of_chainSteps pre.chainSteps)))
        (fun late => backlog (Nat.le_trans late (fork_le_of_chainSteps pre.chainSteps))))
      (fun i v found flag => run_slashed_exit_assigned shared genesis caps delay i v found flag)
      (fun electraX => Run.withdrawableEpoch_mono_epoch pre electraX within cachedOk
        (epoch.toEpochPrefix.depositTrace depositsOk))
      provenance
  -- The pass keeps a sublist of the queue, and pays from states with the pass input's registry.
  have shape := pass.pass_shape
  -- The prefix facts at the pass input: its registry lifecycle and the withdrawal delay.
  have deposits : processPendingDeposits config checks reset electra = .ok deposited := by
    simpa only [EpochStage.Edge, electra, ↓reduceDIte] using depositsOk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, depositedLife, _, depositedDelay⟩ :=
    reservedReplay_epochPrefixDeposits_facts (x := x) (high := high) (rounding := rounding)
      (eventPosition := eventPosition) (paymentPosition := paymentPosition)
      (callPosition := callPosition) electra
      cachedIndexable delay matched epoch deposits cachedReserve assignment
      cachedErasure prior cachedRetired startLife (UInt64.lt_of_le_of_lt startCurrent finite)
      ordered exits finite delayed delayTwo
  have freshDeposited : FreshExits deposited queue :=
    fresh.lifecycle ((RegistryLifecycle.of_data (congrArg (·.data) cachedValidators)).trans
      depositedLife) (fun _ member => member)
  have freshDelay : ∀ pair ∈ payments, ∀ n, pair.1.tag = .fresh n → ∃ w,
      pair.2.before.state.validators.data[pair.2.source]? = some w ∧
        pair.1.epoch + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          w.withdrawableEpoch.toNat := by
    intro pair member n tagged
    obtain ⟨inQueue, sourceEq, _, _, w, beforeEq, sameRegistry⟩ := shape.2.2.2.2.1 pair member
    obtain ⟨v, found, epochEq, assigned⟩ := freshDeposited pair.1 inQueue n tagged
    refine ⟨v, ?_, ?_⟩
    · rw [beforeEq, sourceEq]
      change w.validators.data[_]? = some v
      rw [sameRegistry]; exact found
    · have := depositedDelay _ v found assigned
      omega
  -- Only the last recorded event moves pending consolidations, from the pass input.
  have orderedDeposited : PendingConsolidationsOrdered config
      (getCurrentEpoch deposited).toNat deposited :=
    depositsOk.pendingConsolidationsOrdered
      (epochTrace_pendingConsolidationsOrdered epoch.trace ordered)
  have recordStep : ∀ (source : BalanceSource)
      (limits : BeaconState preset fork → Except TransitionError (Nat × Nat))
      (action : BeaconState preset fork → Except TransitionError (BeaconState preset fork))
      {pre post : BalanceReplay preset fork},
      recordBalance source limits action pre = .ok post → source ≠ .consolidations →
      (∀ e ∈ pre.2, e.source ≠ .consolidations) →
      ∀ e ∈ post.2, e.source ≠ .consolidations := by
    intro source limits action pre post ok notTransfer prior
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨⟨_, _⟩, _, _, _, rfl⟩ := ok
    intro e member
    rcases List.mem_append.mp member with old | added
    · exact prior e old
    · simp only [List.mem_singleton] at added
      subst added
      exact notTransfer
  have rewardSources : ∀ e ∈ epoch.recorded, e.source ≠ .consolidations :=
    replayRewards_induction (config := config)
      (fun pre : BalanceReplay preset fork => ∀ e ∈ pre.2, e.source ≠ .consolidations)
      (fun prior ok => recordStep _ _ _ ok (by simp) prior)
      (fun which prior ok => recordStep _ _ _ ok
        (by rcases which with rfl | rfl <;> simp) prior)
      (by simp) epoch.replay
  have consolidationEvents : ∀ e ∈ recorded, e.source = .consolidations →
      PendingConsolidationInvariant config e.before.state := by
    intro e member transfer
    rw [recordedEq] at member
    simp only [electra, ↓reduceDIte, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with (old | rfl) | rfl | rfl
    · exact absurd transfer (rewardSources e old)
    · cases transfer
    · cases transfer
    · exact orderedDeposited.1
  -- The stages before the payments record exactly the replay's events.
  rw [← recordedEq] at replayed
  have recordedLength : recorded.length = epoch.recorded.length + 3 := by
    simp [recordedEq, electra]
  -- The epoch keeps the slot, so the slot write lands on the first slot of the next epoch.
  obtain ⟨justifiedState, justifiedStep, epochFrame⟩ := processEpoch_frame epochOk
  have epochedSlot : epoched.slot = s.slot :=
    epochFrame.slot.trans ((processJustificationAndFinalization_slot justifiedStep).trans
      cachedSlot)
  have checked : addChecked epoched.slot 1 = .ok nextSlot := by
    rw [epochedSlot]
    have small := nextSlot.toNat_lt
    refine addChecked_ok_iff.mpr ⟨?_, ?_⟩ <;> simp only [UInt64.toNat_one] <;> omega
  have advancedEpoch : getCurrentEpoch { epoched with slot := nextSlot } = next := by
    apply UInt64.toNat_inj.mp
    rw [nextNat, sameEpoch, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_boundary sum last
  have epochedEpoch : getCurrentEpoch epoched = getCurrentEpoch s := by
    simp only [getCurrentEpoch, epochedSlot]
  have later : getCurrentEpoch epoched ≤ getCurrentEpoch { epoched with slot := nextSlot } := by
    rw [advancedEpoch, epochedEpoch, ← sameEpoch]
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  obtain ⟨_, _, _, _, endAssignment, _, endErasure, _, endReserve⟩ := frameEnd
  have slotFrame := reservedFrame_slot (config := config) (checks := checks)
    (rounding := rounding) checked endReserve endAssignment endErasure
  obtain ⟨_, _, _, _, _, _, slotErasure, _, slotReserve⟩ := id slotFrame
  have whole := ReservedReplay.append (.nil cacheFrame)
    (by simpa only [List.length_nil, Nat.add_zero] using replayed)
  have full := ReservedReplay.append whole (.nil (by simpa only [] using slotFrame))
  rw [advancedEpoch]
  have sameEffective : ∀ i, effectiveAt ⟨fork, cached⟩ i = effectiveAt ⟨fork, s⟩ i := by
    intro i
    simp only [effectiveAt, cachedValidators]
  refine ⟨suffix, payments, allocations, lowerOriginal final ⟨fork, epoched⟩, ?_,
    reservedFrame_refl slotReserve endAssignment slotErasure,
    by simpa only [recordedLength] using ownedEnd,
    retiredEnd.lifecycle (.of_data rfl), ?_, ?_, fun tag member => shape.1.1.subset member,
    consolidationEvents, fun pair member => ?_, freshDelay, shape.2.2.2.2.2 apart,
    fun increment down before i => ?_⟩
  · simpa only [List.nil_append, List.append_nil, List.length_nil, Nat.add_zero] using full
  · refine endpointCover_mono (u := ⟨fork, epoched⟩) ?_ (fun _ => Nat.le_refl _) coverEnd
    intro i w found clean notExited current
    exact ⟨w, found, clean, notExited, UInt64.le_trans later current, rfl, le_refl _⟩
  · exact futureCover_records (u := epoched) (v := { epoched with slot := nextSlot }) rfl later
      futureEnd
  · exact Nat.le_of_eq (shape.2.2.2.2.1 pair member).2.2.1
  · have bound := effectiveBound increment down
      (fun i => by rw [sameEffective i]; exact before i) i
    rw [sameEffective i] at bound
    exact bound

/-- The reserved replay of one slot step of a shared run.

Inside an epoch the step is one frame.

At the last slot of an epoch it runs the cache, the epoch and the slot write.

The fork upgrades follow, and they record nothing from Electra. -/
private theorem reservedReplay_slotStep :
    SlotStepReplay (preset := preset) (config := config) (checks := checks) := by
  intro g x u v high rounding queue owned eventPosition paymentPosition callPosition shared pre
    genesis caps twoSlots delayTwo _ electra uncrossed delays backlog endEpoch ok events replayed
    reserve assignment erasure prior retired cover future fresh provenance initialZero
  obtain ⟨fork, s⟩ := u
  -- The branch up to the step and the step itself stay on one side of PQ.
  have forward : fork ≤ v.fork := (Step.slot ok).chainStep.fork_le
  have preWithin : PqUncrossed x.fork fork := uncrossed.prefix forward
  have stepWithin : PqUncrossed fork v.fork :=
    uncrossed.suffix (fork_le_of_chainSteps pre.chainSteps)
  have life : RegistryLifecycle s v.state :=
    RegistryLifecycle.chainStep (Step.slot ok).chainStep stepWithin
  -- The slot step keeps the consolidation queue, across its epoch and its upgrades.
  have trace : ∀ target : .pectra ≤ v.fork,
      DepartureQueueTrace (s.earliestConsolidationEpoch electra)
        (s.consolidationBalanceToConsume electra) []
        (v.state.earliestConsolidationEpoch target)
        (v.state.consolidationBalanceToConsume target) := by
    intro target
    obtain ⟨epochEq, balanceEq⟩ := advanceSlotAcross_consolidationQueue (config := config)
      (checks := checks) (u := ⟨fork, s⟩) electra target stepWithin ok
    rw [epochEq, balanceEq]
    exact .nil _ _
  obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advanceOk
  have sum : run.next.toNat = s.slot.toNat + 1 := run.next_toNat
  have checked : addChecked s.slot 1 = .ok run.next := run.nextOk
  obtain ⟨last, epochedOk⟩ | ⟨last, _⟩ := processEpochIfLastSlot_cases run.epochedOk
  · obtain ⟨middle, headTrace, _⟩ := processEpoch_suffix_framePath epochedOk
    have middleOk : epochBeforePayments config checks run.cached = .ok middle :=
      (epochBeforePayments_eq_run config checks run.cached).trans
        (EpochTrace.run_ok_iff.mpr headTrace)
    obtain ⟨recorded, recordOk⟩ := epochBalanceReplay_before middleOk
    obtain ⟨crossings, crossingOk, -⟩ := upgradeBalanceReplay_bounded upgrades
    have nextOk := run.liftedNextOk
    have eventsEq := Except.ok.inj (replayed.symm.trans
      (Step.balanceEvents_epoch_slot ok run.cachedOk
        nextOk last recordOk advanceOk crossingOk))
    subst advancedEq
    obtain rfl := upgradeBalanceReplay_electra_nil (config := config) (checks := checks)
      (u := ⟨fork, run.result⟩) electra crossingOk
    rw [List.append_nil] at eventsEq
    subst eventsEq
    obtain ⟨queue', payments, allocations, owned', epochReplay, epochFrame, _,
      epochRetired, epochCover, epochFuture, within, consolidationEvents, paymentEpochs,
      freshDelay, paying, lastBound⟩ :=
      reservedReplay_slot_last (eventPosition := eventPosition)
        (paymentPosition := paymentPosition) (callPosition := callPosition) shared pre genesis
        caps twoSlots delayTwo electra preWithin
        (fun late => delays (Nat.le_trans late forward))
        (fun late => backlog (Nat.le_trans late forward)) endEpoch run.cachedOk epochedOk sum last
        middleOk
        recordOk reserve assignment erasure prior retired cover future fresh provenance
        initialZero
    obtain ⟨_, _, upgraded, upgradeReplay, _, upgradeRetired, upgradeCover, upgradeFuture⟩ :=
      reservedReplay_upgrades (eventPosition := eventPosition + events.length)
        (paymentPosition := paymentPosition + payments.length) (callPosition := callPosition)
        upgrades electra stepWithin crossingOk epochFrame epochRetired epochCover
        epochFuture
    cases upgradeReplay with
    | nil upgradeFrame =>
      obtain ⟨_, later, upgradeOwned, _, assignmentV, _, erasureV, _, reserveV⟩ := id upgradeFrame
      have full : ReservedReplay (config := config) (checks := checks) x high rounding
          ⟨fork, s⟩ (getCurrentEpoch s) v (getCurrentEpoch v.state)
          eventPosition paymentPosition callPosition events queue queue' payments allocations []
          owned upgraded := by
        simpa only [List.append_nil, List.length_nil, Nat.add_zero] using
          epochReplay.append (.nil upgradeFrame)
      refine ⟨queue', payments, allocations, upgraded, full, reserveV, assignmentV, erasureV,
        full.counters prior, upgradeRetired, upgradeCover, upgradeFuture,
        fresh.lifecycle life within, consolidationEvents, fun pair member => ?_, freshDelay,
        paying, fun increment down before i => ?_, trace⟩
      · exact Nat.le_trans (paymentEpochs pair member) (UInt64.le_iff_toNat_le.mp later)
      · -- The upgrades keep the registry and only lower the originals.
        have upgradesData := processUpgrades_validators_of_electra (config := config)
          (checks := checks) (s := ⟨fork, run.result⟩) (t := v) electra stepWithin
          upgrades
        have sameV : effectiveAt v i = effectiveAt ⟨fork, run.result⟩ i := by
          simp only [effectiveAt, upgradesData]
        have lowered := upgradeOwned.2.2.2.2.2.2 i
        have bound := lastBound increment down before i
        -- The bound names the state after the slot by its fields, which are those of the result.
        rw [← AdvanceSlotRun.result] at bound
        -- A drop at the epoch is a drop between the first two states of the step's path.
        have path : (Step.slot ok).balancePath =
            [⟨fork, s⟩, ⟨fork, run.result⟩, v] := by
          simp [Step.balancePath, advanceOk, Except.toOption]
        rw [sameV]
        by_cases d : down i ∨ effectiveAt ⟨fork, run.result⟩ i <
            effectiveAt ⟨fork, s⟩ i
        · have drop : down i ∨ StepDrop (Step.slot ok) i := by
            rcases d with d | d
            · exact .inl d
            · exact .inr ⟨0, _, _, by simp [path], by simp [path], d⟩
          rw [ite_eq_left d] at bound
          rw [ite_eq_left drop]
          omega
        · rw [ite_eq_right d] at bound
          split <;> omega
  · have nonlast : ∀ next, addChecked s.slot 1 = .ok next →
        next % preset.SLOTS_PER_EPOCH ≠ 0 := by
      intro next computed
      rw [checked] at computed
      cases computed
      exact last
    obtain ⟨rfl, insideReplay, insideRetired, insideCover, insideFuture, insideEffective⟩ :=
      reservedReplay_slot_inside (eventPosition := eventPosition)
        (paymentPosition := paymentPosition) (callPosition := callPosition)
        ok replayed nonlast reserve assignment erasure retired cover future
    cases insideReplay with
    | nil insideFrame =>
      obtain ⟨_, _, _, _, assignmentV, _, erasureV, _, reserveV⟩ := id insideFrame
      refine ⟨queue, [], [], owned, .nil insideFrame, reserveV, assignmentV, erasureV,
        by simpa only [List.length_nil, Nat.add_zero] using prior, insideRetired, insideCover,
        insideFuture, fresh.lifecycle life (fun _ member => member), by simp, by simp, by simp,
        by simp, fun _ down before i => ?_, trace⟩
      have bound := before i
      rw [insideEffective i]
      by_cases d : down i
      · rw [ite_eq_left (Or.inl d)]
        rw [ite_eq_left d] at bound
        exact bound
      · rw [ite_eq_right d] at bound
        split <;> omega

/-- A switch to compounding credentials keeps the reserve cut, with the same ownership.

Every validator keeps its fields other than its credentials.

So support, relevance and the effective balance read the same.

Balances and capped balances do not rise. -/
private theorem reserveCut_switch {x : ForkedBeaconState preset} {high : Nat} {fork : Fork}
    {u v : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {suffix : List PendingConsolidation} {o : Ownership}
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (ok : switchToCompoundingValidator u electra index = .ok v)
    (reserve : ReserveCut x high ⟨fork, u⟩ (getCurrentEpoch u) suffix o) :
    ReserveCut x high ⟨fork, v⟩ (getCurrentEpoch v) suffix o := by
  obtain ⟨epoch, effective, lookup⟩ := switchToCompoundingValidator_lookup compounding ok
  obtain ⟨valid, retiredCut, original, newReference, endpoint, pending, queued, fresh, initial,
    supported⟩ := reserve
  -- A relevant index after was relevant before.
  have relevant : ∀ i, FundingRelevant (⟨fork, v⟩ : ForkedBeaconState preset)
      (getCurrentEpoch u) suffix i → FundingRelevant ⟨fork, u⟩ (getCurrentEpoch u) suffix i := by
    intro i ⟨w, found, reason⟩
    obtain ⟨w₀, _, found₀, rfl, _⟩ := lookup i w found
    exact ⟨w₀, found₀, reason⟩
  rw [epoch]
  refine ⟨valid, ?_, original, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i member w found
    obtain ⟨w₀, _, found₀, rfl, _⟩ := lookup i w found
    exact retiredCut i member w₀ found₀
  · intro i reference notRetired relevantV
    have bound := newReference i reference notRetired (relevant i relevantV)
    obtain ⟨w, found, _⟩ := relevantV
    obtain ⟨w₀, _, found₀, rfl, _, capped⟩ := lookup i w found
    simp only [potential, found, found₀, Option.map_some, Option.getD_some] at bound ⊢
    exact (max_le_max (Nat.le_refl _) capped).trans bound
  · intro i initialV w xFound active clean notFar found supportedV
    obtain ⟨w₀, _, found₀, rfl, _, capped⟩ := lookup i w found
    rw [effective i]
    exact (max_le_max (Nat.le_refl _) capped).trans
      (endpoint i initialV w₀ xFound active clean notFar found₀ supportedV)
  · intro i initialPending notRetired relevantV w found
    obtain ⟨w₀, _, found₀, rfl, _, capped⟩ := lookup i w found
    exact capped.trans (pending i initialPending notRetired (relevant i relevantV) w₀ found₀)
  · intro c member w found due notReference
    obtain ⟨w₀, _, found₀, rfl, _, capped⟩ := lookup _ w found
    exact capped.trans (queued c member w₀ found₀ due notReference)
  · intro i w found notReference notQueued quiet reason
    obtain ⟨w₀, _, found₀, rfl, _, capped⟩ := lookup i w found
    rw [effective i]
    exact (max_le_max (Nat.le_refl _) capped).trans
      (fresh i w₀ found₀ notReference notQueued quiet reason)
  · intro i initialPending w initialV found xFound active notRetired relevantV
    obtain ⟨w₀, _, found₀, rfl, _, capped⟩ := lookup i w found
    obtain ⟨heldCapped, heldEffective⟩ := initial i initialPending w₀ initialV found₀ xFound active
      notRetired (relevant i relevantV)
    exact ⟨capped.trans heldCapped, (effective i).trans_le heldEffective⟩
  · intro i w found supportedV notPrevious
    obtain ⟨w₀, _, found₀, rfl, _⟩ := lookup i w found
    rw [effective i]
    exact supported i w₀ found₀ supportedV notPrevious

/-- Take a switch to compounding credentials, recorded as one non-transfer event. -/
theorem reservedReplay_switchToCompounding
    -- The states before and after the switch, and the index that it switches.
    {fork : Fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The switch of the validator at `index` to compounding credentials takes `s` to `t`.
    (ok : switchToCompoundingValidator s electra index = .ok t)
    -- The reserved frame holds at `s`.
    (frame : ReservedFrame (config := config) (checks := checks) x high rounding
      ⟨fork, s⟩ ⟨fork, s⟩ (getCurrentEpoch s) (getCurrentEpoch s) queue owned owned)
    -- Each retired key is a validator of `s` with an assigned activation.
    (retired : RetiredActivated s owned.retired)
    -- The endpoint covers an unslashed key's capped balance if it exits after `x`, not before `s`.
    (cover : EndpointCoverAll x ⟨fork, s⟩ owned)
    -- It covers the effective balance of each unslashed validator still to activate at `s`.
    (future : FutureEffectiveCover x ⟨fork, s⟩ owned)
    -- The least balance to activate is at most the cap of a compounding validator.
    (compounding : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- A balance event `e`.
    (e : BalanceEvent preset)
    -- It starts at `s`.
    (before : e.before = ⟨fork, s⟩)
    -- It ends at `t`.
    (after : e.after = ⟨fork, t⟩)
    -- It is no event of the consolidation payments.
    (notTransfer : e.source ≠ .consolidations) :
    -- It keeps the reserved replay with the same queue and ownership.
    ReservedReplay (config := config) (checks := checks) x high rounding
        ⟨fork, s⟩ (getCurrentEpoch s) ⟨fork, t⟩ (getCurrentEpoch t)
        eventPosition paymentPosition callPosition [e] queue queue [] [] [] owned owned ∧
      -- The frame carries to the state after the switch.
      ReservedFrame (config := config) (checks := checks) x high rounding
        ⟨fork, t⟩ ⟨fork, t⟩ (getCurrentEpoch t) (getCurrentEpoch t) queue owned owned ∧
      -- The retired set carries to it.
      RetiredActivated t owned.retired ∧
      -- Both covers carry to it.
      EndpointCoverAll x ⟨fork, t⟩ owned ∧ FutureEffectiveCover x ⟨fork, t⟩ owned := by
  obtain ⟨epoch, effective, lookup⟩ := switchToCompoundingValidator_lookup compounding ok
  obtain ⟨_, _, owning, assignment, _, erasure, _, reserve, _⟩ := id frame
  have reserveT := reserveCut_switch compounding ok reserve
  -- The pending consolidations, and so the tagged queue, are unchanged.
  have sameQueue :
      pendingQueue (⟨fork, t⟩ : ForkedBeaconState preset) = pendingQueue ⟨fork, s⟩ := by
    simp only [pendingQueue, fundingSources, electra, ↓reduceDIte,
      (switchToCompoundingValidator_consolidationQueues ok).1]
  have erasureT : QueueErasure queue (pendingQueue ⟨fork, t⟩) := by
    rw [sameQueue]
    exact erasure
  have frameT := reservedFrame_refl (config := config) (checks := checks) reserveT assignment
    erasureT
  have futureT : FutureEffectiveCover x ⟨fork, t⟩ owned := by
    apply futureCover_mono (u := ⟨fork, s⟩) ?_ (fun _ => Nat.le_refl _) future
    intro i w found later ahead clean notExited
    obtain ⟨w₀, _, found₀, rfl, _⟩ := lookup i w found
    refine ⟨w₀, found₀, ?_, ?_, clean, notExited, rfl, (effective i).le⟩
    · rw [← epoch]
      exact later
    · rw [← epoch]
      exact ahead
  refine ⟨?_, frameT, retired.lifecycle (registryLifecycle_switchToCompoundingValidator ok),
    endpointCover_switch compounding ok cover, futureT⟩
  obtain ⟨source, eventBefore, eventAfter, credit, debit⟩ := e
  dsimp only at before after notTransfer
  subst before after
  refine ReservedReplay.singleton_nonconsolidation
    (e := ⟨source, ⟨fork, s⟩, ⟨fork, t⟩, credit, debit⟩) notTransfer frame ?_ ?_
  · unfold TagEvent
    exact ⟨erasure, erasureT, .inl ⟨notTransfer, rfl, rfl, rfl, rfl⟩⟩
  · unfold ReservedEvent OwnedEvent
    refine ⟨?_, assignment, assignment, ?_⟩
    · split
      · exact absurd ‹_› notTransfer
      · exact ⟨rfl, rfl, .inr owning⟩
    · split
      · exact absurd ‹_› notTransfer
      · exact ⟨reserve, reserveT⟩

/-- The reserved replay of a tail from Electra, built step by step. -/
private theorem reservedReplay_run
    -- A shared run from `g` to `x`, a branch from `x` to `y` read through `high`, and a Gloas flag.
    {g x y : ForkedBeaconState preset} {gloas : Bool}
    (shared : Run config checks g x) (tail : Run config checks x y) (high : Nat)
    -- The branch is supported with the Gloas flag `gloas`.
    (supported : SupportedWith gloas shared tail high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The state `x` is from Electra.
    (electraX : .pectra ≤ x.fork)
    -- An allowance of rounding for each key.
    (rounding : Nat → Nat)
    -- If a step exits a reference key of `x` after a drop of it, its rounding is one increment.
    (roundingAt : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (rest : Run config checks n y),
      (pre.snoc step).append rest = tail →
      ∀ (i : Nat) (v w : Validator), m.state.validators.data[i]? = some v →
        n.state.validators.data[i]? = some w →
        v.exitEpoch = FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH →
        NewReference x i → FirstDown pre i →
        rounding i = preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- Each slot step keeps the reserved replay.
    (slotStep : SlotStepReplay (preset := preset) (config := config) (checks := checks))
    -- Each block step keeps it, through one replay of its operations over its events.
    (block : BlockReplay (preset := preset) (config := config) (checks := checks))
    -- The balance events of the branch through `high` are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- There are initial and final ownerships, a queue, tagged payments, releases and calls.
    ∃ (before after : Ownership) (queue : List TaggedEntry)
      (payments : List (TaggedEntry × Payment preset)) (allocations : List OwnedRelease)
      (calls : List (IndexedDepartureCall preset config)),
      -- The ownership `before` is the initial one of `x`, with nothing retired.
      OwnedInitial x high before ∧
      -- The reserved replay of the events runs from `x` to `y`, from the initial tags of `x`.
      ReservedReplay (config := config) (checks := checks) x high rounding
        x (getCurrentEpoch x.state) y (getCurrentEpoch y.state) 0 0 0 events
        (initialTags (x.state.pendingConsolidations electraX).data.toList) queue
        payments allocations calls before after ∧
      -- The reserve cut holds at `y` for the entries of the queue.
      ReserveCut x high y (getCurrentEpoch y.state) (queue.map (·.entry)) after ∧
      -- Each fresh tag's amount plus its source's rounding covers that source's original.
      AssignmentCut rounding queue after ∧ QueueErasure queue (pendingQueue y) ∧
      -- Each issued token is initial, or comes from one of the events or payments.
      OwnershipBefore events.length payments.length after ∧
      -- Each retired key is a validator of `y` with an assigned activation.
      RetiredActivated y.state after.retired ∧
      -- Both covers hold at `y`.
      EndpointCoverAll x y after ∧ FutureEffectiveCover x y after ∧
      -- Each fresh tag names a source whose exit is its tag epoch.
      FreshExits y.state queue ∧
      -- Each payment is at an epoch no later than the epoch of `y`.
      (∀ pair ∈ payments, pair.2.epoch ≤ (getCurrentEpoch y.state).toNat) ∧
      -- The source of a fresh payment can withdraw no earlier than the delay after its tag epoch.
      (∀ pair ∈ payments, ∀ n, pair.1.tag = .fresh n → ∃ v,
        pair.2.before.state.validators.data[pair.2.source]? = some v ∧
        pair.1.epoch + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat) ∧
      -- Each payment moves its amount from an unslashed, withdrawable source to its target.
      (∀ pair ∈ payments, Paying pair.2) ∧
      -- From Electra at `y`, the calls chain the consolidation churn of `x` to that of `y`.
      (∀ electraY : .pectra ≤ y.fork, DepartureQueueTrace
        (x.state.earliestConsolidationEpoch electraX)
        (x.state.consolidationBalanceToConsume electraX)
        (calls.map (·.call)) (y.state.earliestConsolidationEpoch electraY)
        (y.state.consolidationBalanceToConsume electraY)) ∧
      -- Each consolidation call takes its epoch and churn from a consolidation site of the branch.
      ConsolidationCallSites preset config calls tail.consolidationSites ∧
      -- Each original is at most its effective balance at `y`, plus an increment if it dropped.
      OriginalDown tail after := by
  unfold SlotStepReplay at slotStep
  obtain ⟨genesis, _, caps, _, -, endEpoch, guard, -, beforePq⟩ := supported
  have xDelays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered := fun late =>
    beforePq.2.2.1 (Nat.le_trans late (fork_le_of_chainSteps tail.chainSteps))
  have delayTwo : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, delay, _⟩ := id guard
    exact delay
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  have increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    obtain ⟨increment, _⟩ := id guard
    exact increment
  -- The replay starts at `x` with the initial ownership and its initial reserved frame.
  obtain ⟨initialOwned, initial, frame, cover, future⟩ :=
    reservedFrame_initial shared genesis beforePq.sharedKeys high electraX rounding
  -- The sources of the queue at `x` have their exits assigned there.
  have initialSources := (shared.pendingConsolidation_invariant genesis electraX delay xDelays).2
  revert beforePq endEpoch roundingAt
  -- One run-level replay walks the events from `x` to `y`, as their recursion does.
  --
  -- A slot step extends the replay by the replay of a slot step.
  --
  -- A block step extends it by the replay of a block.
  --
  -- Each step reads the queue provenance and the zero originals of initial tags from the replay.
  --
  -- It reads the run facts at its input from the shared run and the prefix.
  --
  -- The funding bound of a run cannot carry the step.
  --
  -- Its motive is a fixed number.
  --
  -- Its step bound sees neither the replay so far nor the prefix events.
  --
  -- The floor induction recurses on epochs and sees no events.
  induction tail generalizing events with
  | nil =>
    intro _ _ _
    simp only [Run.balanceEvents, pure, Except.pure, Except.ok.injEq] at replayed
    subst replayed
    obtain ⟨_, _, _, assignment, _, erasure, _, reserve, _⟩ := id frame
    refine ⟨initialOwned, initialOwned, _, [], [], [], initial, .nil frame, reserve, assignment,
      erasure, initial.counters, initial.retiredActivated, cover, future, ?_, by simp, by simp,
      by simp, fun _ => .nil _ _, by simp [ConsolidationCallSites], originalDown_initial initial⟩
    -- No initial tag is fresh.
    intro tag member n fresh
    simp only [initialTags, List.mem_map] at member
    obtain ⟨_, _, rfl⟩ := member
    cases fresh
  | @snoc middle last pre step ih =>
    intro roundingAt endEpoch beforePq
    have middlePq := beforePq.before pre (Run.nil.snoc step)
    have stepEpoch := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    have within := stepEpoch.trans endEpoch
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    simp only [within, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    obtain ⟨before, owned, queue, payments, allocations, calls, initialB, history, reserve,
      assignment, erasure, counted, retired, coverM, futureM, fresh, paidBy, delayed, paying,
      trace, sites, down⟩ := ih priorOk
        (fun p s' r split => roundingAt p s' (r.snoc step) (congrArg (Run.snoc · step) split))
        within middlePq
    have middleElectra : .pectra ≤ middle.fork :=
      Nat.le_trans electraX (fork_le_of_chainSteps pre.chainSteps)
    have whole := shared.append pre
    -- The replay so far keeps its queue provenanced.
    have provenance := run_queue_provenance_any_fork shared pre middlePq.1 genesis within
      priorOk electraX history initialB.counters
    obtain ⟨_, _, lowered, initialFrom, _⟩ := history.counters_original
    -- An initial tag names a source whose exit is assigned at `x`, so its original is zero.
    have initialZero : ∀ tag ∈ queue, ∀ n, tag.tag = .initial n →
        owned.original tag.entry.sourceIndex.toNat = 0 := by
      intro tag member n tagged
      have entryIn := List.mem_map_of_mem (f := (·.entry)) (initialFrom tag member n tagged)
      rw [initialTags_entries] at entryIn
      obtain ⟨v, found, _, _, assigned⟩ := initialSources tag.entry entryIn
      have zero : before.original tag.entry.sourceIndex.toNat = 0 := by
        rw [initialB.2.2.2.2.2]
        simp [found, assigned]
      have := lowered tag.entry.sourceIndex.toNat
      omega
    -- Payments made so far are due by the end of the prefix.
    have paidLast : ∀ pair ∈ payments, pair.2.epoch ≤ (getCurrentEpoch last.state).toNat :=
      fun pair member => (paidBy pair member).trans stepEpoch
    -- The run facts at the step input.
    have invariant := (run_justified_separated whole genesis).1
    have slashedExit : SlashedExitAssigned middle.state := fun i v found flag =>
      run_slashed_exit_assigned whole genesis caps delay
        i v found flag
    have finite : getCurrentEpoch middle.state < FAR_FUTURE_EPOCH := by
      have ne := getCurrentEpoch_ne_farFuture twoSlots middle.state
      have bound := (getCurrentEpoch middle.state).toNat_lt
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      have apart : (getCurrentEpoch middle.state).toNat ≠ FAR_FUTURE_EPOCH.toNat :=
        fun same => ne (UInt64.toNat_inj.mp same)
      rw [UInt64.lt_iff_toNat_lt]
      omega
    cases step with
    | slot ok =>
      obtain ⟨queue', stepPayments, stepAllocations, owned', replay, reserve', assignment',
        erasure', counted', retired', cover', future', fresh', _, paid', delayed', paying',
        bound, trace'⟩ :=
        @slotStep g x middle last high rounding queue owned prior.length payments.length
          calls.length shared pre genesis caps twoSlots delayTwo electraX middleElectra
          beforePq.1 beforePq.2.2.1 beforePq.2.2.2 within ok added addedOk reserve
          assignment erasure counted retired coverM futureM fresh
          provenance initialZero
      refine ⟨before, owned', queue', payments ++ stepPayments, allocations ++ stepAllocations,
        calls ++ [], initialB, history.append (by simpa only [Nat.zero_add] using replay),
        reserve', assignment', erasure', by simpa only [List.length_append] using counted',
        retired', cover', future', fresh', ?_, ?_, ?_, fun electraY => ?_, ?_,
        originalDown_slot pre (Step.slot ok) down (bound increment)⟩
      · intro pair member
        rcases List.mem_append.mp member with old | new
        · exact paidLast pair old
        · exact paid' pair new
      · intro pair member
        rcases List.mem_append.mp member with old | new
        · exact delayed pair old
        · exact delayed' pair new
      · intro pair member
        rcases List.mem_append.mp member with old | new
        · exact paying pair old
        · exact paying' pair new
      · rw [List.map_append]
        exact (trace middleElectra).append (trace' electraY)
      · intro called member
        rw [List.append_nil] at member
        obtain ⟨site, inside, read⟩ := sites called member
        exact ⟨site, List.mem_append_left _ inside, read⟩
    | block engine signed due ok =>
      obtain ⟨queue', calls', owned', replay, reserve', assignment', erasure', retired', cover',
        future', _, fresh', trace', sites'⟩ :=
        block x high rounding middleElectra delay caps.compounding engine signed due ok
          addedOk queue owned prior.length payments.length calls.length
          (blockAssigned_of_originalDown pre down reserve
            (roundingAt pre (Step.block engine signed due ok) .nil rfl))
          reserve assignment erasure counted
          retired coverM futureM invariant.balancesMatch invariant.exitsOrdered
          (pre.registryLifecycle middlePq.1)
          (currentEpoch_le_of_chainSteps pre.chainSteps) finite slashedExit fresh
      have counted' := replay.counters counted
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      refine ⟨before, owned', queue', payments ++ [], allocations ++ [], calls ++ calls', initialB,
        history.append (by simpa only [Nat.zero_add] using replay), reserve', assignment',
        erasure', by simpa only [List.length_append, List.length_nil, Nat.add_zero] using
          counted', retired', cover', future', fresh', ?_, ?_, ?_, fun electraY => ?_, ?_,
        originalDown_block pre (Step.block engine signed due ok) down
          (effectiveKept_processBlock blockRun.processedOk)
          replay.counters_original.2.2.1⟩
      · intro pair member
        rw [List.append_nil] at member
        exact paidLast pair member
      · intro pair member
        rw [List.append_nil] at member
        exact delayed pair member
      · intro pair member
        rw [List.append_nil] at member
        exact paying pair member
      · rw [List.map_append]
        exact (trace middleElectra).append trace'
      · intro called member
        rcases List.mem_append.mp member with old | new
        · obtain ⟨site, inside, read⟩ := sites called old
          exact ⟨site, List.mem_append_left _ inside, read⟩
        · obtain ⟨site, inside, read⟩ := sites' called new
          exact ⟨site, List.mem_append_right _ inside, read⟩

/-- From Electra a block deposit keeps every validator and balance, or appends one validator. -/
private theorem processDeposit_electra_shape {fork : Fork} {a b : BeaconState preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is before Heze.
    {before : fork < .hegota}
    -- Take a deposit `dep` of the block.
    {dep : Deposit}
    -- Processing the deposit `dep` takes `a` to `b`.
    (ok : processDeposit config checks before a dep = .ok b)
    -- The registry and the balances of `a` have one entry for each validator.
    (matched : BalancesMatch a) :
    -- The slot, the pending consolidations and the consolidation epoch and balance to consume stay.
    b.slot = a.slot ∧
      b.pendingConsolidations electra = a.pendingConsolidations electra ∧
      b.earliestConsolidationEpoch electra = a.earliestConsolidationEpoch electra ∧
      b.consolidationBalanceToConsume electra = a.consolidationBalanceToConsume electra ∧
      -- Either every validator and every balance is unchanged.
      ((b.validators.data = a.validators.data ∧ b.balances.data = a.balances.data) ∨
        -- Or one validator `w` is appended, with balance 0 and effective balance 0.
        ∃ w : Validator, b.validators.data = a.validators.data.push w ∧
          b.balances.data = a.balances.data.push 0 ∧ w.effectiveBalance = 0 ∧
          -- The new validator is unslashed, with no activation, exit or withdrawal epoch.
          w.slashed = false ∧ w.activationEpoch = FAR_FUTURE_EPOCH ∧
          w.exitEpoch = FAR_FUTURE_EPOCH ∧ w.withdrawableEpoch = FAR_FUTURE_EPOCH) := by
  -- The amount waits in the pending deposits, so no existing balance changes.
  obtain ⟨_, _, _, _, applied⟩ := processDeposit_ok ok
  rcases applyDeposit_cases applied with rfl | ⟨_, middle, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨early, _⟩
  -- A new key with an invalid signature: nothing but the deposit index changes.
  · exact ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  -- A known key: the deposit only joins the pending deposits.
  · exact ⟨rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  -- A new key with a valid signature: one validator is appended, with no balance.
  · obtain ⟨validators, balances⟩ := addValidatorToRegistry_push added matched
    obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok added
    refine ⟨rfl, rfl, rfl, rfl, .inr ⟨_, validators, balances, ?_, rfl, rfl, rfl, rfl⟩⟩
    -- The new validator is built from an amount of 0.
    apply UInt64.toNat_inj.mp
    simp [validatorOfDeposit, validatorOfRounded, UInt64.toNat_min]
  · exact absurd (Nat.lt_of_lt_of_le early electra) (Nat.lt_irrefl _)

/-- A block deposit from Electra replays as its recorded event, keeping the queue and ownership. -/
theorem operationReplay_deposit {x : ForkedBeaconState preset} {high : Nat}
    {rounding : Nat → Nat} {fork : Fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is before Heze.
    {before : fork < .hegota}
    -- A deposit `dep`, the states `a` and `b`, and the credit and the debit of its event.
    (dep : Deposit) (a b : BeaconState preset fork) (credit debit : Nat)
    -- The credit and the debit are 0: from Electra the amount waits in the pending deposits.
    (_limits : (pure (if fork < .pectra then dep.data.amount.toNat else 0, 0) :
      Except TransitionError (Nat × Nat)) = .ok (credit, debit))
    -- Processing the deposit `dep` takes `a` to `b`.
    (ok : processDeposit config checks before a dep = .ok b)
    -- The credits of the deposit event from `a` to `b` are at most `credit`.
    (_bounded : ({ source := .deposits
                   before := ⟨fork, a⟩
                   after := ⟨fork, b⟩
                   creditLimit := credit
                   debitLimit := debit } : BalanceEvent preset).credits ≤
      credit) :
    -- The deposit event from `a` to `b` replays the operation, with no call site.
    OperationReplay (config := config) (checks := checks) x high rounding electra a b
        [{ source := .deposits
           before := ⟨fork, a⟩
           after := ⟨fork, b⟩
           creditLimit := credit
           debitLimit := debit }] [] ∧
      -- The current epoch is unchanged.
      getCurrentEpoch b = getCurrentEpoch a ∧
      -- Assume `a` has one balance per validator, each with exit epoch at most withdrawable epoch.
      (BalancesMatch a → ExitsOrdered a →
        -- Assume the registry of `a` grew from that of `x`, keeping indices and assigned epochs.
        RegistryLifecycle x.state a →
        -- Then `b` has one balance per validator, each with exit epoch at most withdrawable epoch.
        BalancesMatch b ∧ ExitsOrdered b ∧
          -- The registry of `b` grew from that of `x`, keeping indices and assigned epochs.
          RegistryLifecycle x.state b) := by
  have step := frame_processDeposit ok
  have epoch : getCurrentEpoch b = getCurrentEpoch a := by
    simp only [getCurrentEpoch, step.slot]
  have lifeStep := registryLifecycle_processDeposit ok
  refine ⟨?_, epoch, fun matched exits life =>
    ⟨step.balancesMatch matched, step.exitsOrdered exits, life.trans lifeStep⟩⟩
  intro queue owned eventPosition paymentPosition callPosition reserve assignment erasure _
    retired cover future matched _ life _ _ slashed fresh
  -- Every existing validator and balance is unchanged.
  --
  -- A validator the deposit appends has balance 0 and effective balance 0.
  --
  -- So every reserve and cover clause holds for it with no token.
  obtain ⟨_, pending, earliest, consume, shape⟩ := processDeposit_electra_shape electra ok matched
  have sizes : a.balances.data.size = a.validators.data.size := matched
  -- Every existing index keeps its validator and its balance.
  have keptValidator : ∀ i, i < a.validators.data.size →
      b.validators.data[i]? = a.validators.data[i]? := by
    intro i inside
    rcases shape with ⟨same, _⟩ | ⟨w, pushed, _⟩
    · rw [same]
    · rw [pushed]
      simp [Array.getElem?_push, Nat.ne_of_lt inside]
  have keptBalance : ∀ i, i < a.validators.data.size →
      actualBalanceAt (⟨fork, b⟩ : ForkedBeaconState preset) i = actualBalanceAt ⟨fork, a⟩ i := by
    intro i inside
    simp only [actualBalanceAt]
    rcases shape with ⟨_, same⟩ | ⟨w, _, pushed, _⟩
    · rw [same]
    · have apart : i ≠ a.balances.data.size := by omega
      rw [pushed]
      simp [Array.getElem?_push, apart]
  -- An appended index has no balance, no effective balance and no flag.
  have appended : ∀ j w, a.validators.data.size ≤ j → b.validators.data[j]? = some w →
      w.effectiveBalance = 0 ∧ w.slashed = false ∧ w.activationEpoch = FAR_FUTURE_EPOCH ∧
        actualBalanceAt (⟨fork, b⟩ : ForkedBeaconState preset) j = 0 := by
    intro j w outside found
    rcases shape with ⟨same, _⟩ | ⟨v, pushed, balances, effective, clean, activationFar, _⟩
    · rw [same, Array.getElem?_eq_none outside] at found
      cases found
    · rw [pushed, Array.getElem?_push] at found
      split at found
      · rename_i last
        cases found
        refine ⟨effective, clean, activationFar, ?_⟩
        subst last
        simp [actualBalanceAt, balances, ← sizes]
      · rw [Array.getElem?_eq_none outside] at found
        cases found
  have registry : ∃ added : Array Validator,
      b.validators.data = a.validators.data ++ added := by
    rcases shape with ⟨same, _⟩ | ⟨w, pushed, _⟩
    · exact ⟨#[], by rw [same, Array.append_empty]⟩
    · exact ⟨#[w], by rw [pushed, Array.push_eq_append]⟩
  have balancesLe : ∀ i, actualBalanceAt (⟨fork, b⟩ : ForkedBeaconState preset) i ≤
      actualBalanceAt ⟨fork, a⟩ i + 0 := by
    intro i
    by_cases inside : i < a.validators.data.size
    · rw [keptBalance i inside]
      exact Nat.le_refl _
    · simp only [actualBalanceAt]
      rcases shape with ⟨_, same⟩ | ⟨w, _, pushed, _⟩
      · rw [same]
        exact Nat.le_refl _
      · rw [pushed, Array.getElem?_push]
        split <;> simp
  -- A validator at `x` was in the registry before the deposit.
  have appendedFresh : ∀ j w, a.validators.data.size ≤ j →
      b.validators.data[j]? = some w → x.state.validators.data[j]? = none :=
    fun j _ outside _ => Array.getElem?_eq_none (Nat.le_trans life.size_le outside)
  have reserveA := reserveCut_balance_append (x := x) (high := high) (before := owned)
    (after := owned) (growth := fun _ => 0) (u := ⟨fork, a⟩) (v := ⟨fork, b⟩) rfl registry
    balancesLe reserve.1 rfl rfl (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) appendedFresh
    (fun j w outside _ member => by
      obtain ⟨v, found, _⟩ := retired j member
      rw [Array.getElem?_eq_none outside] at found
      cases found)
    (fun j w outside found => by
      obtain ⟨effective, _, _, balance⟩ := appended j w outside found
      simp [effectiveAt, found, effective, balance])
    (fun j w outside found _ _ => by
      obtain ⟨effective, _, _, _⟩ := appended j w outside found
      simp [effectiveAt, found, effective])
    reserve
  have reserveT : ReserveCut x high ⟨fork, b⟩ (getCurrentEpoch b) (queue.map (·.entry)) owned := by
    rw [epoch]
    exact reserveA
  have queueSame : pendingQueue (⟨fork, b⟩ : ForkedBeaconState preset) =
      pendingQueue ⟨fork, a⟩ := by
    simp only [pendingQueue, fundingSources, electra, ↓reduceDIte, pending]
  have erasureT : QueueErasure queue (pendingQueue ⟨fork, b⟩) := by
    rw [queueSame]
    exact erasure
  have identity : OwnedFrame owned owned :=
    ⟨reserve.1, reserve.1, rfl, fun _ => Or.inl rfl, Finset.Subset.refl _, rfl,
      fun _ => Nat.le_refl _⟩
  have notTransfer : (⟨.deposits, ⟨fork, a⟩, ⟨fork, b⟩, credit, debit⟩ :
      BalanceEvent preset).source ≠ .consolidations := by
    intro same
    cases same
  have replay := ReservedReplay.singleton_nonconsolidation
    (e := ⟨.deposits, ⟨fork, a⟩, ⟨fork, b⟩, credit, debit⟩) (eventPosition := eventPosition)
    (paymentPosition := paymentPosition) (callPosition := callPosition) notTransfer
    (reservedFrame_refl (config := config) (checks := checks) reserve assignment erasure)
    (by
      unfold TagEvent
      exact ⟨erasure, erasureT, .inl ⟨notTransfer, rfl, rfl, rfl, rfl⟩⟩)
    (by
      unfold ReservedEvent OwnedEvent
      refine ⟨?_, assignment, assignment, ?_⟩
      · split
        · exact absurd ‹_› notTransfer
        · exact ⟨rfl, rfl, .inr identity⟩
      · split
        · exact absurd ‹_› notTransfer
        · exact ⟨reserve, reserveT⟩)
  refine ⟨queue, [], owned, replay, reserveT, assignment, erasureT,
    retired.lifecycle lifeStep, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- An existing validator reads as before; an appended one has nothing to cover.
  · intro i v found clean notExited current
    by_cases inside : i < a.validators.data.size
    · rw [keptValidator i inside] at found
      rw [keptBalance i inside]
      exact cover i v found clean notExited (by rw [← epoch]; exact current)
    · obtain ⟨_, _, _, balance⟩ := appended i v (Nat.le_of_not_lt inside) found
      rw [balance, Nat.zero_min]
      exact Nat.zero_le _
  · intro i v found later ahead clean notExited
    by_cases inside : i < a.validators.data.size
    · have effective : effectiveAt (⟨fork, b⟩ : ForkedBeaconState preset) i =
          effectiveAt ⟨fork, a⟩ i := by
        simp only [effectiveAt, keptValidator i inside]
      rw [keptValidator i inside] at found
      rw [effective]
      exact future i v found (by rw [← epoch]; exact later) (by rw [← epoch]; exact ahead) clean
        notExited
    · obtain ⟨zero, _, _, _⟩ := appended i v (Nat.le_of_not_lt inside) found
      simp [effectiveAt, found, zero]
  · intro i v found flag
    by_cases inside : i < a.validators.data.size
    · rw [keptValidator i inside] at found
      exact slashed i v found flag
    · obtain ⟨_, clean, _, _⟩ := appended i v (Nat.le_of_not_lt inside) found
      rw [clean] at flag
      cases flag
  · intro tag member n tagged
    obtain ⟨v, found, exit, assigned⟩ := fresh tag member n tagged
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    exact ⟨v, by rw [keptValidator _ inside]; exact found, exit, assigned⟩
  · rw [earliest, consume]
    exact .nil _ _
  · intro called member
    cases member

end

/-- The run's reserved history and its counters give the selected inputs. -/
private theorem selectedInputs_of_run {gloas : Bool}
    (slotStep : SlotStepReplay (preset := preset) (config := config) (checks := checks))
    (block : BlockReplay (preset := preset) (config := config) (checks := checks))
    {g x y : ForkedBeaconState preset} :
    SelectedInputsWith (config := config) (checks := checks) gloas (g := g) (x := x) (y := y) := by
  intro shared tail high supported twoSlots events replayed electra
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    obtain ⟨_, _, _, _, _, _, guard, _⟩ := id supported
    obtain ⟨_, _, _, _, _, _, _, _, _, delayTwo, _⟩ := id guard
    omega
  -- The rounding ledger of the branch marks every key whose exit follows a first drop.
  obtain ⟨ledger, -⟩ := (LedgerCuts.ofStops tail fun i => Classical.choice
    (Stop.exists tail i)).roundLedger_closed_electraWith gloas shared supported electra twoSlots
  obtain ⟨_, _, _, _, _, _, _, history, _, _, _, _, _, _, _, _, _, _, paying, _⟩ :=
    reservedReplay_run shared tail high supported twoSlots electra
      (fun i => if i ∈ ledger.sourceFalling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)
      (fun pre step rest split i v w before after unset assigned reference drop => by
        simp [ledger.sourceFalling_of_firstDown shared supported delay pre step rest split i v w
          before after unset assigned reference drop])
      slotStep block replayed
  exact selectedInputs_of_history shared tail supported replayed electra history paying

/-- The selected charges of a run fit the initial consolidation carry and the moved flow. -/
private theorem selected_capacity_of_run
    -- The Gloas flag.
    {gloas : Bool}
    -- Each block step keeps the reserved replay, through one replay of its operations.
    (block : BlockReplay (preset := preset) (config := config) (checks := checks))
    -- A shared run from `g` to `x`, then a branch from `x` to `y` read through `high`.
    {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) (high : Nat)
    -- The branch is supported with the Gloas flag `gloas`.
    (supported : SupportedWith gloas shared tail high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The balance events of the branch through `high` are `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- The state `x` is from Electra.
    (electra : .pectra ≤ x.fork)
    {selected : List SelectedCharge} {payments : List (Payment preset)} {tags : List TaggedEntry}
    -- Each selected charge reads its payment and its fresh paid tag.
    (chosen : SelectedPayments selected payments tags)
    {final consumed : List TaggedEntry} {calls : List (IndexedDepartureCall preset config)}
    -- The tag replay of the events from the initial tags pays the tags `tags` with `payments`.
    (fresh : FreshPaymentCoverage (config := config) events
      (initialTags (x.state.pendingConsolidations electra).data.toList)
      final consumed tags payments calls)
    -- The consumed and final tags are distinct, and each fresh one points at its call in `calls`.
    (unique : FreshTags (config := config) (consumed ++ final) calls) :
    -- The selected charges fit the due consolidation carry and the transfers of the flag.
    SelectedCapacityWith (config := config) gloas x high selected := by
  obtain ⟨genesis, parameters, caps, aligned, flag, endEpoch, guard, small, beforePq⟩ := id
    supported
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, delayTwo, _⟩ := id guard
    omega
  have electraY : .pectra ≤ y.fork := Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)
  obtain ⟨ledger, -⟩ := (LedgerCuts.ofStops tail fun i => Classical.choice
    (Stop.exists tail i)).roundLedger_closed_electraWith gloas shared supported electra twoSlots
  obtain ⟨_, _, _, runPayments, _, runCalls, _, history, _, _, _, _, _, _, _, _, paidBy, delayed,
      _, trace, sites, _⟩ :=
    reservedReplay_run shared tail high supported twoSlots electra
      (fun i => if i ∈ ledger.sourceFalling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)
      (fun pre step rest split i v w before after unset assigned reference drop => by
        simp [ledger.sourceFalling_of_firstDown shared supported delay pre step rest split i v w
          before after unset assigned reference drop])
      reservedReplay_slotStep block replayed
  -- The given replay is the run's replay.
  --
  -- The tag replay is unique, so `calls` are the run's own calls.
  obtain ⟨runConsumed, _, runReplay, runPaid, -⟩ := history.counters_original.2.2.2.2.2.2.2
  obtain ⟨allPaid, replay, tagsEq, paymentsEq⟩ := fresh
  obtain ⟨-, consumedEq, paidEq, callsEq⟩ := replay.unique runReplay
  rw [← callsEq] at trace sites
  rw [← consumedEq, ← paidEq] at runPaid
  rw [← paidEq] at paidBy delayed
  let isFresh : TaggedEntry × Payment preset → Bool := fun pair =>
    pair.1.tag.isFresh
  have freshPairs : ∀ pair ∈ allPaid.filter isFresh, pair ∈ allPaid ∧
      ∃ n, pair.1.tag = .fresh n := by
    intro pair member
    obtain ⟨inside, picked⟩ := List.mem_filter.mp member
    refine ⟨inside, ?_⟩
    cases kind : pair.1.tag with
    | fresh n => exact ⟨n, rfl⟩
    | initial p => simp [isFresh, kind] at picked
  -- Each call starts at or after `x` and reads a consolidation churn within the moved flow.
  have unit := ceiling_unit_of_guardWith shared genesis beforePq.sharedKeys aligned electra guard
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
  have zero : preElectraEpochs config x high = 0 := by simp [preElectraEpochs, notBefore]
  have firsts : DepartureCallsFrom (getCurrentEpoch x.state).toNat calls := by
    intro called member
    obtain ⟨site, inside, first, _⟩ := sites called member
    have later := UInt64.le_iff_toNat_le.mp
      (consolidationSite_epoch_total_any_fork tail electra beforePq.1 site inside).2.2.1
    have value := (computeActivationExitEpoch_ok_iff.mp first).2
    omega
  -- The floor holds at each state that leads to the end, where the registry has room.
  have strict : ∀ {u : ForkedBeaconState preset}, Run config checks x u →
      Run config checks u y → (gloas = false → u.fork < .glamsterdam) →
      (getCurrentEpoch u.state).toNat < (getCurrentEpoch y.state).toNat → ∀ total,
      getTotalActiveBalance u.state = .ok total →
      stakeFloorAtWith config gloas x high (ix x u) ≤ total.toNat :=
    fun head reach headFlag before total read => floor_all_runs_electraWith shared genesis
      parameters caps aligned gloas guard electra twoSlots head headFlag
      (fun later => (registryGrows_of_chainSteps reach.chainSteps).trans
        (small (Nat.le_trans later (fork_le_of_chainSteps reach.chainSteps))))
      (beforePq.before head reach)
      (by omega) total read
  have rates : ∀ called ∈ calls,
      called.call.rate.toNat ≤ consolidationFlowAtWith (config := config) gloas x high 0 := by
    intro called member
    obtain ⟨site, inside, _, computed⟩ := sites called member
    obtain ⟨u, _, step, contained, _, same⟩ := consolidationSite_rate_any_fork tail site inside
    have read := same _ computed
    -- The step starts on a prefix of the branch, at or before its end.
    obtain ⟨_, post, _⟩ := tail.contains_split step contained
    have reach := ((Run.nil.snoc step).append post).chainSteps
    have uFlag : gloas = false → u.fork < .glamsterdam := fun off =>
      Nat.lt_of_le_of_lt (fork_le_of_chainSteps reach) (flag off)
    have epochOrder := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps reach)
    obtain ⟨total, totalRead⟩ := consolidationChurnLimit_total_any_fork read
    have index : (getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat ≤
        driftHorizon x high + 1 := by
      unfold driftHorizon
      omega
    have ceiling := (stepTotal_le_ceilingOn shared genesis tail electra gloas flag high endEpoch
      guard aligned unit
      (beforePq.others genesis caps aligned electra gloas twoSlots high guard)
      strict step contained beforePq totalRead).trans (ceilingAtWith_mono electra gloas high index)
    have bound := (consolidationChurnLimit_le_consolidationChurnFor uFlag totalRead read).trans
      (consolidationChurnFor_mono gloas ceiling)
    simpa only [consolidationFlowAtWith, consolidationFlowWith, zero, Nat.lt_irrefl, ↓reduceIte]
      using bound
  -- The paid tags are consumed, so the selected charges inject into the calls.
  have paid : tags.Sublist consumed := by
    rw [tagsEq]
    exact ((List.filter_sublist).map _).trans runPaid
  have injection := selected_injection unique paid chosen
  -- Each fresh payment waited the delay and pays by the end of the branch.
  have cutoff : Cutoff (config := config) x high selected := by
    refine selected_cutoff endEpoch chosen (fun i tag v found read => ?_)
      (fun p member => ?_)
    · subst tagsEq paymentsEq
      have inside : i.val < (allPaid.filter isFresh).length := by simpa using i.isLt
      obtain ⟨member, n, kind⟩ := freshPairs _ (List.getElem_mem inside)
      change ((allPaid.filter isFresh).map Prod.fst)[i.val]? = some tag at found
      change ((allPaid.filter isFresh).map Prod.snd)[i.val].before.state.validators.data[
        ((allPaid.filter isFresh).map Prod.snd)[i.val].source]? = some v at read
      rw [List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some,
        Option.some.injEq] at found
      subst found
      obtain ⟨w, wRead, wait⟩ := delayed _ member n kind
      rw [List.getElem_map, wRead, Option.some.injEq] at read
      subst read
      exact wait
    · rw [paymentsEq] at member
      obtain ⟨pair, inside, rfl⟩ := List.mem_map.mp member
      exact paidBy _ (freshPairs _ inside).1
  exact selected_capacityWith gloas electra (trace electraY) firsts rates injection cutoff

section

open Cryptography.Bls Uint64

/-- The selected-release statement from the run's reserved replay. -/
private theorem selectedReleaseProducer_of_run {gloas : Bool} {g x y : ForkedBeaconState preset}
    -- Each block step keeps the reserved replay, through one replay of its operations.
    (block : BlockReplay (preset := preset) (config := config) (checks := checks))
    -- The deposit funding is taken as a hypothesis.
    (deposits : ∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
      SupportedWith gloas shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat → .pectra ≤ x.fork →
      ∀ events, tail.balanceEvents high = .ok events →
        (events.map funding_deposit_credit).sum + fundingCarry y ≤
          fundingCarry x +
              ((List.range (driftHorizon x high + 1)).map
                (exitFlowAtWith (config := config) gloas x high)).sum)
    -- The selected capacity is taken as a hypothesis.
    (capacity : ∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
      SupportedWith gloas shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
      ∀ events, tail.balanceEvents high = .ok events →
      ∀ electra : .pectra ≤ x.fork, ∀ selected payments tags,
      ActualPaymentCoverage events payments (x.state.pendingConsolidations electra).data.toList →
      SelectedPayments (preset := preset) selected payments tags →
      ∀ final consumed calls,
      FreshPaymentCoverage (config := config) events
        (initialTags (x.state.pendingConsolidations electra).data.toList)
        final consumed tags payments calls →
      FreshTags (config := config) (consumed ++ final) calls →
        SelectedCapacityWith (config := config) gloas x high selected) :
    -- The release of the selected payments holds on each supported branch from `x` to `y`.
    SelectedReleaseProducerWith (config := config) (checks := checks) (g := g) (x := x) (y := y)
      gloas := by
  intro shared tail high supported twoSlots events replayed electra selected payments tags actual
    chosen final consumed calls coverage freshTags ledger
  obtain ⟨genesis, _, caps, aligned, flag, endEpoch, guard, _, pq⟩ := id supported
  have delayTwo : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, delay, _⟩ := id guard
    exact delay
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  -- The run replay, rounding each source-falling key by one increment.
  obtain ⟨before, after, queue, allPayments, allAllocations, runCalls, initial, history, cut,
    _⟩ := reservedReplay_run shared tail high supported twoSlots electra
      (fun i => if i ∈ ledger.sourceFalling then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0)
      (fun pre step rest split i v w found next unset assigned reference drop =>
        ite_eq_left (ledger.sourceFalling_of_firstDown shared supported delay pre step rest split
          i v w found next unset assigned reference drop))
      reservedReplay_slotStep block replayed
  -- The given fresh coverage replays the same tags.
  --
  -- So it names the replay's queue, calls and payments.
  obtain ⟨_, _, _, _, _, _, _, _, _, tagReplay, _⟩ := history.counters_original
  obtain ⟨allPaid, coverReplay, named⟩ := coverage
  obtain ⟨tagsEq, paymentsEq⟩ := named
  -- A tag replay is determined by its events, start position and initial queue.
  obtain ⟨rfl, _, rfl, rfl⟩ := TagReplay.unique tagReplay coverReplay
  have lengths := history.paired_rounds.length_eq
  let pairs := (allPayments.zip allAllocations).filter fun pair =>
    pair.1.1.tag.isFresh
  have payEq : payments = pairs.map (fun pair => pair.1.2) := by
    rw [paymentsEq]
    exact (zip_filter_fst_map _ Prod.snd _ _ lengths).symm
  have tagEq : tags = pairs.map (fun pair => pair.1.1) := by
    rw [tagsEq]
    exact (zip_filter_fst_map _ Prod.fst _ _ lengths).symm
  obtain ⟨partition, rounds, roundSum, baselineSum⟩ :=
    history.release_roundingWith ledger (allocations := pairs.map Prod.snd) ⟨payEq, rfl, tagEq⟩
      chosen
  obtain ⟨initialEq, creditBound, releasesEq, total⟩ := ownership_counts initial history
  have deposited := deposits shared tail high supported twoSlots electra events replayed
  have issued := issuance_electraWith shared tail high gloas supported twoSlots electra replayed
  have funding : CumulativeFundingWith (config := config) gloas x y high events selected
      (pairs.map Prod.snd) before after :=
    ⟨initialEq, creditBound, releasesEq, deposited, issued,
      otherCredit_le_allowanceAtWith_electra shared genesis tail caps aligned electra gloas flag
        pq.1 pq.sharedKeys pq.2.2.1 pq.2.2.2 twoSlots high endEpoch guard replayed issued
        (Nat.le_of_add_right_le deposited),
      capacity shared tail high supported twoSlots events replayed electra selected payments tags
        actual chosen queue consumed runCalls ⟨allPayments, coverReplay, tagsEq, paymentsEq⟩
        freshTags,
      by rw [releasesEq]; exact baselineSum, total⟩
  have demand := endpointDemand_of_reserveCut_any_fork (shared.append tail) genesis
    pq.2.1 cut
  obtain ⟨tokens, terminal⟩ := terminalAllocation_of_demand cut.1 demand
  exact ⟨pairs.map Prod.snd, before, after, tokens, initial,
    ⟨allPayments, allAllocations, history, payEq, rfl⟩, funding, terminal,
    newCohortAllocation_electraWith shared tail high gloas supported twoSlots electra events
      replayed ledger terminal,
    ScheduledAllocation.ofReads tail pq.1 high, demand,
    cumulativeFunding_boundWith electra initial funding,
    partition, rounds, roundSum, baselineSum⟩

/-- The release from the block replay and the deposit funding bound. -/
private theorem releaseProducer_of_block
    -- The Gloas flag: the branch is supported with it, and the budgets are those of the flag.
    {gloas : Bool}
    -- Each block step keeps the reserved replay, through one replay of its operations.
    (block : BlockReplay (preset := preset) (config := config) (checks := checks))
    -- On each supported branch from Electra, the deposit funding bound holds.
    (deposits : ∀ g x y : ForkedBeaconState preset,
      (∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
        SupportedWith gloas shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
        .pectra ≤ x.fork → ∀ events, tail.balanceEvents high = .ok events →
          -- The deposit credits and the carry at `y` fit the carry at `x` and the window's exits.
          (events.map funding_deposit_credit).sum + fundingCarry y ≤
            fundingCarry x +
              ((List.range (driftHorizon x high + 1)).map
                    (exitFlowAtWith (config := config) gloas x high)).sum))
    -- The states of the branch.
    (g x y : ForkedBeaconState preset) :
    -- The release of the selected consolidation payments holds on each supported branch.
    SelectedReleaseProducerWith (config := config) (checks := checks) (g := g) (x := x) (y := y)
      gloas :=
  -- Its selected capacity holds, since the run's selected charges fit the carry and flow.
  selectedReleaseProducer_of_run block (deposits _ _ _)
    (fun shared tail high supported twoSlots _ replayed electra _ _ _ _ chosen _ _ _ fresh
        unique =>
      selected_capacity_of_run block shared tail high supported twoSlots replayed electra
        chosen fresh unique)

/-- On a supported branch, the gain outside the initial previous-only keys fits the gain budget. -/
theorem gainWithoutPreviousOnly_le_gainBudgetWith_of_block
    -- The Gloas flag: the branch is supported with it, and the budget is that of the flag.
    {gloas : Bool}
    -- It needs the operation replay of each block step.
    (block : BlockReplay (preset := preset) (config := config) (checks := checks))
    -- It needs the deposit bound on each supported branch from Electra.
    (deposits : ∀ g x y : ForkedBeaconState preset,
      (∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
        SupportedWith gloas shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
        .pectra ≤ x.fork → ∀ events, tail.balanceEvents high = .ok events →
          -- The deposit credits and the carry at `y` fit the carry at `x` and the window's exits.
          (events.map funding_deposit_credit).sum + fundingCarry y ≤
            fundingCarry x +
              ((List.range (driftHorizon x high + 1)).map
                    (exitFlowAtWith (config := config) gloas x high)).sum))
    -- A shared run from `g` to `x`, then a branch from `x` to `y` read through `high`.
    {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) (high : Nat)
    -- The branch is supported with the Gloas flag `gloas`.
    (supported : SupportedWith gloas shared tail high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    -- The gain from `x` to `y` outside the previous-only keys of `x` is at most the budget.
    gainWithoutPreviousOnly x y ≤ gainBudgetWith (config := config) gloas x high :=
  gainWithoutPreviousOnly_le_gainBudgetWith_of (fun _ _ _ => selectedInputs_of_run
    reservedReplay_slotStep block) (releaseProducer_of_block block deposits) shared tail high
    supported twoSlots

/-- On a supported branch, the gain outside the initial previous-only keys fits the gain budget. -/
theorem gainWithoutPreviousOnly_le_gainBudget_of_block
    -- It needs the operation replay of each block step.
    (block : BlockReplay (preset := preset) (config := config) (checks := checks))
    -- It needs the deposit bound on each supported branch from Electra.
    (deposits : ∀ g x y : ForkedBeaconState preset,
      (∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
        Supported shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat → .pectra ≤ x.fork →
        ∀ events, tail.balanceEvents high = .ok events →
          -- The deposit credits and the carry at `y` fit the carry at `x` and the window's exits.
          (events.map funding_deposit_credit).sum + fundingCarry y ≤
            fundingCarry x +
              ((List.range (driftHorizon x high + 1)).map
                    (exitFlowAt (config := config) x high)).sum))
    -- A shared run from `g` to `x`, then a branch from `x` to `y` read through `high`.
    {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) (high : Nat)
    -- The branch is supported.
    (supported : Supported shared tail high)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    -- The gain from `x` to `y` outside the previous-only keys of `x` is at most the budget.
    gainWithoutPreviousOnly x y ≤ gainBudget (config := config) x high :=
  gainWithoutPreviousOnly_le_gainBudgetWith_of_block block
    (fun g x y shared tail high supported => deposits g x y shared tail high supported.toSupported)
    shared tail high supported.toWith twoSlots

/-- The headline from the block replay and the deposit funding bound. -/
theorem headline_of_block
    -- The block replay: each block step keeps the reserved replay.
    (block : BlockReplay (preset := preset) (config := config) (checks := checks))
    -- On each supported branch from Electra, the deposit funding bound holds.
    (deposits : ∀ g x y : ForkedBeaconState preset,
      (∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
        Supported shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat → .pectra ≤ x.fork →
        ∀ events, tail.balanceEvents high = .ok events →
          -- The deposit credits and the carry at `y` fit the carry at `x` and the window's exits.
          (events.map funding_deposit_credit).sum + fundingCarry y ≤
            fundingCarry x +
              ((List.range (driftHorizon x high + 1)).map
                    (exitFlowAt (config := config) x high)).sum)) :
    -- The a priori bound of accountable safety for two conflicting finalized checkpoints holds.
    AccountableDriftBound (preset := preset) (config := config) (checks := checks) ∧
      -- Its guarded form, which also counts keys that exit before two calls, holds.
      AccountableWindowBound (preset := preset) (config := config) (checks := checks) :=
  -- With the slot replay, the block replay gives the selected inputs.
  --
  -- The assembled release holds, as the run's selected charges fit the carry and flow.
  headline_ledger
    (fun _ _ _ => (selectedInputs_of_run reservedReplay_slotStep block).toSelectedInputs)
    (fun g x y => (releaseProducer_of_block block
      (fun g x y shared tail high supported => deposits g x y shared tail high
        supported.toSupported) g x y).toSelectedReleaseProducer)

/-- The drift of a supported branch from the block replay and the deposit funding bound. -/
theorem stateProducer_of_blockWith
    -- The Gloas flag: the branch is supported with it, and the drift is that of the flag.
    {gloas : Bool}
    -- The replay of each block step, an input of the headline too.
    (block : BlockReplay (preset := preset) (config := config) (checks := checks))
    -- The deposit bound on each supported branch from Electra, the other input of the headline.
    (deposits : ∀ g x y : ForkedBeaconState preset,
      (∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
        SupportedWith gloas shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
        .pectra ≤ x.fork → ∀ events, tail.balanceEvents high = .ok events →
          -- The deposit credits and the carry at `y` fit the carry at `x` and the window's exits.
          (events.map funding_deposit_credit).sum + fundingCarry y ≤
            fundingCarry x +
              ((List.range (driftHorizon x high + 1)).map
                    (exitFlowAtWith (config := config) gloas x high)).sum))
    -- The states of the branch.
    (g x y : ForkedBeaconState preset) :
    -- The drift of each supported branch from `x` to `y` is at most the a priori drift.
    StateProducerWith (config := config) (checks := checks) (g := g) (x := x) (y := y) gloas :=
  stateProducer_of_ledgerWith (commonLedger_provedWith
    (fun _ _ _ => selectedInputs_of_run reservedReplay_slotStep block)
    (releaseProducer_of_block block deposits) g x y)

/-- The drift of a supported branch from the block replay and the deposit funding bound. -/
theorem stateProducer_of_block
    -- The replay of each block step, an input of the headline too.
    (block : BlockReplay (preset := preset) (config := config) (checks := checks))
    -- The deposit bound on each supported branch from Electra, the other input of the headline.
    (deposits : ∀ g x y : ForkedBeaconState preset,
      (∀ (shared : Run config checks g x) (tail : Run config checks x y) high,
        Supported shared tail high → 2 ≤ preset.SLOTS_PER_EPOCH.toNat → .pectra ≤ x.fork →
        ∀ events, tail.balanceEvents high = .ok events →
          -- The deposit credits and the carry at `y` fit the carry at `x` and the window's exits.
          (events.map funding_deposit_credit).sum + fundingCarry y ≤
            fundingCarry x +
              ((List.range (driftHorizon x high + 1)).map
                    (exitFlowAt (config := config) x high)).sum))
    -- The states of the branch.
    (g x y : ForkedBeaconState preset) :
    -- The drift of each supported branch from `x` to `y` is at most the a priori drift.
    StateProducer (config := config) (checks := checks) (g := g) (x := x) (y := y) :=
  (stateProducer_of_blockWith block
    (fun g x y shared tail high supported => deposits g x y shared tail high
      supported.toSupported) g x y).toStateProducer

end

end

end EthLib.Consensus.DirectSafety.Apriori.Internal
