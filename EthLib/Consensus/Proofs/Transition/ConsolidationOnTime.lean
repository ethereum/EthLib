module

import Batteries.Data.UInt
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.PartialWithdrawalQueue
import EthLib.Consensus.Proofs.Transition.SyncAggregate
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.EpochAccounting
import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Builders
import EthLib.Consensus.Proofs.Transition.PqRegistrationsLiveRun

/-!
# Proofs: queued consolidations settle on time through PQ

Unless its source is slashed, a queued consolidation stays queued until its withdrawable epoch.

An epoch-boundary slot settles it through PQ, and withdrawals cannot take the stake first.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.Transition.ConsolidationOnTime

set_option autoImplicit false

open EthLib EthLib.Base EthLib.Consensus EthLib.Consensus.DirectSafety

section

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {electra : .pectra ≤ fork}

/-- What a relation needs to hold across each block. -/
private structure Walk (config : Config) (checks : SignatureChecks) (electra : .pectra ≤ fork)
    (R : BeaconState preset fork → BeaconState preset fork → Prop) : Prop where
  ops : BlockOperationLaws config checks R
  same : ∀ {s t}, t.validators.data = s.validators.data → t.slot = s.slot →
    departureQueues electra t = departureQueues electra s →
    t.pendingConsolidations = s.pendingConsolidations → R s t
  withdrawalRequest : ∀ {s t} {electra' : .pectra ≤ fork} {request : WithdrawalRequest},
    processWithdrawalRequest config s electra' request = .ok t → R s t
  consolidationRequest : ∀ {s t} {electra' : .pectra ≤ fork} {request : ConsolidationRequest},
    processConsolidationRequest config s electra' request = .ok t → R s t
  execution : ∀ {s t} {bellatrix : .bellatrix ≤ fork} {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork},
    processBlockExecution config checks engine s body bellatrix = .ok t → R s t

variable {R : BeaconState preset fork → BeaconState preset fork → Prop}

private theorem Walk.fold (walk : Walk config checks electra R) {α : Type}
    {action : BeaconState preset fork → α → Except TransitionError (BeaconState preset fork)}
    (each : ∀ s a t, action s a = .ok t → R s t)
    {s t : BeaconState preset fork} {items : List α}
    (ok : items.foldlM action s = .ok t) : R s t :=
  foldlM_ok_rel R walk.ops.refl walk.ops.trans each ok

private theorem Walk.depositRequest (walk : Walk config checks electra R) {s t :
    BeaconState preset fork}
    {electra' : .pectra ≤ fork} {request : DepositRequest}
    (ok : processDepositRequest s electra' request = .ok t) : R s t :=
  walk.same (congrArg (·.data) (validators_processDepositRequest ok))
    (frame_processDepositRequest ok).slot (depositRequest_departureQueues electra ok)
    (SamePendingQueue.depositRequest ok)

private theorem Walk.parent (walk : Walk config checks electra R)
    {s t : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : processParentExecutionPayload config checks s gloas body = .ok t) :
    R s t := by
  rcases processParentExecutionPayload_ok ok with ⟨-, -, rfl⟩ |
    ⟨-, a, b, c, d, e, f, _, _, g, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
      buildersOk, builderExitsOk, -, exitsOk, -, rfl⟩
  · exact walk.ops.refl _
  have trans := @walk.ops.trans
  refine trans (t := a) ?_ <|
    trans (t := b) (walk.fold (fun _ _ _ ok => walk.depositRequest ok) depositsOk) <|
    trans (t := c) (walk.fold (fun _ _ _ ok => walk.withdrawalRequest ok) withdrawalsOk) <|
    trans (t := d) (walk.fold (fun _ _ _ ok => walk.consolidationRequest ok) consolidationsOk) <|
    trans (t := e) (walk.fold (fun _ _ _ ok => ?_) buildersOk) <|
    trans (t := f) (walk.fold (fun _ _ _ ok => ?_) builderExitsOk) <|
    trans (t := g) ?_ (walk.same rfl rfl rfl rfl)
  · rw [settleParentPayment_eq settledOk]
    exact walk.same rfl rfl rfl rfl
  · obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    exact walk.same rfl rfl rfl rfl
  · obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact walk.same rfl rfl rfl rfl
  · generalize midEq : ({ f with
      validatorPqRegistrations := _
      builderPqRegistrations := _ } : BeaconState preset fork) = mid at exitsOk
    have first : R f mid := by
      rw [← midEq]
      exact walk.same rfl rfl rfl rfl
    refine walk.ops.trans first ?_
    clear midEq first
    unfold processParentVoluntaryExits at exitsOk
    split at exitsOk
    · rw [← Array.foldlM_toList] at exitsOk
      refine walk.fold (action := fun a r => processVoluntaryExitRequest config a _ r)
        (fun _ _ _ step => ?_) exitsOk
      rcases voluntaryExitRequest_cases step with rfl | ⟨_, _, _, exited⟩
      · exact walk.ops.refl _
      · exact walk.ops.initiateValidatorExit exited
    · cases exitsOk
      exact walk.ops.refl _

/-- The steps of a block before its operations. -/
private theorem Walk.input (walk : Walk config checks electra R) :
    BlockInputLaws config checks R where
  refl := walk.ops.refl
  trans := walk.ops.trans
  parentPayload := fun ok => walk.parent ok
  header := by
    intro _ _ _ ok
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
    exact walk.same rfl rfl rfl rfl
  execution := fun ok => walk.execution ok
  randao := by
    intro _ _ _ ok
    obtain ⟨_, rfl⟩ := processRandao_eq ok
    exact walk.same rfl rfl rfl rfl
  eth1 := by
    intro _ _ _ _ ok
    have eq := (processEth1Data_eq ok).2.2
    exact walk.same (by rw [← eq]) (by rw [← eq]) (by rw [← eq]; rfl) (by rw [← eq])

/-- A relation that holds across each step of a block holds across the block. -/
private theorem Walk.block (walk : Walk config checks electra R)
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {block : BeaconBlock preset fork} (ok : processBlock config checks engine s block = .ok t) :
    R s t := by
  obtain ⟨_, _, -, -, -, head, operations, tail⟩ :=
    processBlock_parts_of R R R walk.input.walk walk.ops.processOperations walk.ops.refl
      (fun ok => by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
        exact walk.same rfl rfl rfl rfl) ok
  exact walk.ops.trans head (walk.ops.trans operations tail)

end

section

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {electra : .pectra ≤ fork} {s t u : BeaconState preset fork}

/-- A record whose exit is set keeps an exit, and its withdrawal moves only by a slashing. -/
private def Same (v w : Validator) : Prop :=
  v.exitEpoch ≠ FAR_FUTURE_EPOCH → w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
    v.withdrawableEpoch ≤ w.withdrawableEpoch ∧
    (w.slashed = false → v.slashed = false ∧ w.withdrawableEpoch = v.withdrawableEpoch)

private theorem Same.of_eq {v w : Validator} (exit : w.exitEpoch = v.exitEpoch)
    (wd : w.withdrawableEpoch = v.withdrawableEpoch) (sl : w.slashed = v.slashed) : Same v w :=
  fun far => ⟨by rw [exit]; exact far, by rw [wd]; exact UInt64.le_refl _,
    fun h => ⟨sl ▸ h, wd⟩⟩

/-- Each validator with an exit stays in the registry with the same exit and withdrawal. -/
private def Keep (s t : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ Same v w

private theorem Keep.refl (s : BeaconState preset fork) : Keep s s :=
  fun _ v h => ⟨v, h, .of_eq rfl rfl rfl⟩

private theorem Keep.trans (one : Keep s t) (two : Keep t u) : Keep s u := fun i v h => by
  obtain ⟨w, hw, a⟩ := one i v h
  obtain ⟨z, hz, b⟩ := two i w hw
  refine ⟨z, hz, fun far => ?_⟩
  obtain ⟨far, le, eq⟩ := a far
  obtain ⟨far, le', eq'⟩ := b far
  exact ⟨far, UInt64.le_trans le le',
    fun h => ⟨(eq (eq' h).1).1, (eq' h).2.trans (eq (eq' h).1).2⟩⟩

private theorem Keep.of_data (same : t.validators.data = s.validators.data) : Keep s t :=
  fun _ v h => ⟨v, by rw [same]; exact h, .of_eq rfl rfl rfl⟩

private theorem Keep.set {j : Nat} {new : Validator} {inside : j < s.validators.data.size}
    (registry : t.validators.data = s.validators.data.set j new inside)
    (fine : ∀ v, s.validators.data[j]? = some v → Same v new) : Keep s t := fun i v h => by
  rw [registry, Array.getElem?_set]
  split
  · rename_i same
    subst same
    exact ⟨new, rfl, fine v h⟩
  · exact ⟨v, h, .of_eq rfl rfl rfl⟩

private theorem Keep.push {new : Validator}
    (registry : t.validators.data = s.validators.data.push new) : Keep s t := fun i v h => by
  refine ⟨v, ?_, .of_eq rfl rfl rfl⟩
  have := (Array.getElem?_eq_some_iff.mp h).1
  rw [registry, Array.getElem?_push, ite_eq_right (by omega)]
  exact h

private theorem Keep.exit {index : ValidatorIndex}
    (ok : initiateValidatorExit config s index = .ok t) : Keep s t := by
  obtain ⟨v, found, ⟨-, rfl⟩ | ⟨unset, _, _, _, called, -, set⟩⟩ := initiateValidatorExit_ok ok
  · exact .refl _
  obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq called
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine .set (inside := inside) rfl fun w hw far => ?_
  cases (getValidator_eq_ok_iff.mp found).symm.trans hw
  exact absurd unset far

private theorem Keep.slash {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config s index whistleblower = .ok t) : Keep s t := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have kept : run.result.validators = run.marked.validators := by
    rw [run.validators_result, increaseBalance_validators run.whistleblowerPaidOk,
      increaseBalance_validators run.raisedOk, decreaseBalance_validators run.loweredOk]
  obtain ⟨inside, marked⟩ := setValidator_ok run.markedOk
  refine (Keep.exit run.exitedOk).trans
    (.set (inside := inside) (by rw [kept, marked]; rfl) fun w hw far => ?_)
  cases (getValidator_eq_ok_iff.mp run.validatorOk).symm.trans hw
  exact ⟨far, UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_max]; omega), fun h => nomatch h⟩

private theorem Keep.withdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) : Keep s t := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, asked⟩
  · exact .refl _
  · exact .exit exited
  · simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at asked
    obtain ⟨_, _, _, _, asked⟩ := asked
    split at asked
    · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at asked
      obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := asked
      obtain ⟨run, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
      exact .of_data rfl
    · cases asked
      exact .refl _

private theorem Keep.consolidation {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) : Keep s t := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, called⟩
  · exact .refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    obtain ⟨_, moved⟩ := queueExcessActiveBalance_writes run.queuedOk
    obtain ⟨inside, set⟩ := setValidator_ok run.switchedOk
    have registry : run.result.validators.data = s.validators.data.set _
        { run.validator with withdrawalCredentials :=
          run.validator.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] } inside := by
      rw [SwitchToCompoundingValidatorRun.result, moved, set]
      rfl
    refine .set registry fun w hw => ?_
    cases (getValidator_eq_ok_iff.mp run.validatorOk).symm.trans hw
    exact .of_eq rfl rfl rfl
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps called
    obtain ⟨inside, written⟩ := setValidator_ok run.writtenOk
    refine .set (inside := inside) (congrArg (·.validators.data) written)
      fun w hw far => ?_
    cases accepted.sourceAt.symm.trans hw
    exact absurd accepted.sourceStays far

private theorem Keep.deposit (electra : .pectra ≤ fork) {before : fork < .hegota} {deposit :
    Deposit}
    (ok : processDeposit config checks before s deposit = .ok t) : Keep s t := by
  obtain ⟨-, -, _, -, applied⟩ := processDeposit_ok ok
  rcases applyDeposit_cases applied with rfl | ⟨_, m, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨early, _⟩
  · exact .of_data rfl
  · exact .of_data rfl
  · have pushed := addValidatorToRegistry_validators_eq_push added
    exact .push pushed
  · exact absurd electra (Nat.not_le_of_lt early)

/-- Each step of a block keeps the exits and the withdrawals that are set. -/
private theorem keep_walk : Walk (preset := preset) (fork := fork) config checks electra Keep where
  ops :=
    { refl := .refl
      trans := .trans
      proposerSlashing := fun ok => .slash (slashValidator_of_processProposerSlashing ok)
      attesterSlashing := fun ok => foldlM_slashIfSlashable_rel Keep .refl .trans
        (fun _ _ slashed => .slash slashed) (foldlM_slashIfSlashable_of_processAttesterSlashing ok)
      attestation := fun ok => .of_data (congrArg (·.data) (processAttestation_registry ok).1)
      deposit := fun ok => .deposit electra ok
      initiateValidatorExit := fun ok => .exit ok
      setValidatorAt := by
        intro a b _ old new address found written _ credentials
        subst new
        obtain ⟨inside, rfl⟩ := setValidatorAt_ok written
        refine .set (inside := inside) rfl fun w hw => ?_
        cases (getValidatorAt_eq_ok_iff.mp found).symm.trans hw
        exact .of_eq rfl rfl rfl
      executionRequests := fun ok => processExecutionRequests_step_of Keep .refl .trans
        (fun ok => .of_data (congrArg (·.data) (validators_processDepositRequest ok)))
        .withdrawalRequest .consolidation ok }
  same := fun registry _ _ _ => .of_data registry
  withdrawalRequest := .withdrawalRequest
  consolidationRequest := .consolidation
  execution := fun ok => .of_data (congrArg (·.data) (processBlockExecution_validators ok))

/-- Each stage of an epoch keeps the exits and the withdrawals that are set. -/
private theorem Keep.stage (electra : .pectra ≤ fork) {stage : EpochStage}
    (edge : EpochStage.Edge config checks stage s t) : Keep s t := by
  by_cases registry : stage = .registry
  · subst registry
    obtain ⟨_, _, folded⟩ := processRegistryUpdates_ok_of_electra electra edge
    refine foldlM_ok_rel Keep .refl .trans (fun a _ b step => ?_) folded
    have write : ∀ {j : Nat} {v new : Validator}, getValidatorAt a j = .ok v →
        a.setValidatorAt j new = .ok b → Same v new → Keep a b := by
      intro j v new found set same
      obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
      refine .set (inside := inside) rfl fun w hw => ?_
      cases (getValidatorAt_eq_ok_iff.mp found).symm.trans hw
      exact same
    simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨v, found, step⟩ := step
    split at step
    · simp only [bind_ok_iff, liftAccessor_ok] at step
      obtain ⟨_, _, set⟩ := step
      exact write found set (.of_eq rfl rfl rfl)
    split at step
    · simp only [bind_ok_iff, liftAccessor_ok] at step
      obtain ⟨_, _, exited⟩ := step
      exact .exit exited
    split at step
    · exact write found (liftAccessor_ok.mp step) (.of_eq rfl rfl rfl)
    · cases step
      exact .refl _
  by_cases deposits : stage = .pendingDeposits
  · subst deposits
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    refine processPendingDeposits_of Keep .refl .trans (fun {a b _} ok => ?_)
      (fun _ _ _ => .of_data rfl) edge
    rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ | ⟨-, added⟩
    · exact .refl _
    · exact .of_data (congrArg (·.data) (increaseBalance_validators raised))
    · exact .push (addValidatorToRegistry_validators_eq_push added)
  by_cases balances : stage = .effectiveBalances
  · subst balances
    refine processEffectiveBalanceUpdates_induction (Keep s) ?_ (.refl _) edge
    intro a j b held ok
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨v, found, _, _, _, _, set⟩ := ok
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    refine held.trans (.set (inside := inside) rfl fun w hw => ?_)
    cases (getValidatorAt_eq_ok_iff.mp found).symm.trans hw
    exact .of_eq rfl rfl rfl
  · exact .of_data (congrArg (·.data) (edge.validators_eq ⟨registry, deposits, balances⟩))

/-- Any stages of an epoch keep the exits and the withdrawals that are set. -/
private theorem Keep.trace (electra : .pectra ≤ fork) {stages : List EpochStage}
    (trace : EpochTrace (EpochStage.action config checks) stages s t) : Keep s t :=
  trace.transport Keep .refl .trans fun _ _ _ _ computed =>
    .stage electra (EpochStage.action_cases.mp computed)

end

section

variable {preset : Preset} {fork : Base.Fork}

/-- What the entries of a list move out of, and into, one validator. -/
private def out (moved : PendingConsolidation → Nat) (i : Nat) (l :
    List PendingConsolidation) : Nat :=
  ((l.filter fun c => c.sourceIndex.toNat = i).map moved).sum
private def into (moved : PendingConsolidation → Nat) (i : Nat) (l :
    List PendingConsolidation) : Nat :=
  ((l.filter fun c => c.targetIndex.toNat = i).map moved).sum

/-- One pass: a ledger with one amount for each entry read. -/
private theorem pass_ledger {next : Epoch} : ∀ {l : List PendingConsolidation}
    -- Premises and conclusion of this step.
    {s : BeaconState preset fork} {r : BeaconState preset fork × Nat},
    passPendingConsolidations next s l = .ok r → (l.map (·.sourceIndex)).Nodup →
    ∃ moved : PendingConsolidation → Nat,
      (∀ c ∈ l.take r.2, ∃ v b, s.validators.data[c.sourceIndex.toNat]? = some v ∧
        (v.slashed = true → moved c = 0) ∧
        (v.slashed = false → s.balances.data[c.sourceIndex.toNat]? = some b ∧
          moved c ≤ v.effectiveBalance.toNat ∧
          min b.toNat v.effectiveBalance.toNat ≤ moved c)) ∧
      ∀ i b, s.balances.data[i]? = some b → ∃ b', r.1.balances.data[i]? = some b' ∧
        b'.toNat + out moved i (l.take r.2) = b.toNat + into moved i (l.take r.2)
  | [], s, r, ok, _ => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨fun _ => 0, by simp, fun i b h => ⟨b, h, by simp [out, into]⟩⟩
  | c :: rest, s, r, ok, distinct => by
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
    have other : ∀ d ∈ rest, d.sourceIndex ≠ c.sourceIndex := fun d m e =>
      fresh (List.mem_map.mpr ⟨d, m, e⟩)
    simp only [passPendingConsolidations, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨v, found, ok⟩ := ok
    have hv := getValidator_eq_ok_iff.mp found
    have old : ∀ {m : PendingConsolidation → Nat} {k : Nat} {n}, ∀ d ∈ rest.take n,
        Function.update m c k d = m d := fun d mem => Function.update_of_ne
      (fun e => other d (List.mem_of_mem_take mem) (by rw [e])) _ _
    have outs : ∀ {m : PendingConsolidation → Nat} {k : Nat} {n i}, out (Function.update m c k) i
        ((c :: rest).take (n + 1)) =
          (if c.sourceIndex.toNat = i then k else 0) + out m i (rest.take n) := by
      intro m k n i
      have same : ((rest.take n).filter fun d => d.sourceIndex.toNat = i).map
          (Function.update m c k) = ((rest.take n).filter fun d => d.sourceIndex.toNat = i).map m :=
        List.map_congr_left fun d mem => old d (List.mem_filter.mp mem).1
      by_cases e : c.sourceIndex.toNat = i <;>
        simp [out, List.take_succ_cons, e, same]
    have intos : ∀ {m : PendingConsolidation → Nat} {k : Nat} {n i}, into (Function.update m c k) i
        ((c :: rest).take (n + 1)) =
          (if c.targetIndex.toNat = i then k else 0) + into m i (rest.take n) := by
      intro m k n i
      have same : ((rest.take n).filter fun d => d.targetIndex.toNat = i).map
          (Function.update m c k) = ((rest.take n).filter fun d => d.targetIndex.toNat = i).map m :=
        List.map_congr_left fun d mem => old d (List.mem_filter.mp mem).1
      by_cases e : c.targetIndex.toNat = i <;>
        simp [into, List.take_succ_cons, e, same]
    split at ok
    · rename_i slashed
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
      obtain ⟨⟨t, n⟩, recur, rfl⟩ := ok
      obtain ⟨m, each, ledger⟩ := pass_ledger recur distinct
      refine ⟨Function.update m c 0, ?_, fun i x hx => ?_⟩
      · intro d mem
        rw [List.take_succ_cons] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · refine ⟨v, 0, hv, fun _ => Function.update_self .., fun h => ?_⟩
          rw [slashed] at h
          cases h
        · rw [old d mem]
          exact each d mem
      · obtain ⟨z, hz, e⟩ := ledger i x hx
        refine ⟨z, hz, ?_⟩
        rw [outs, intos, ite_self, ite_self]
        omega
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      exact ⟨fun _ => 0, by simp, fun i b h => ⟨b, h, by simp [out, into]⟩⟩
    rename_i unslashed _
    simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨b, held, low, lowOk, up, upOk, ⟨t, n⟩, recur, rfl⟩ := ok
    have hb := getBalance_eq_ok_iff.mp held
    have registry : up.validators = s.validators :=
      (increaseBalance_validators upOk).trans (decreaseBalance_validators lowOk)
    obtain ⟨m, each, ledger⟩ := pass_ledger recur distinct
    refine ⟨Function.update m c (min b v.effectiveBalance).toNat, ?_, ?_⟩
    · intro d mem
      rw [List.take_succ_cons] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · refine ⟨v, b, hv, fun h => absurd h unslashed, fun _ => ⟨hb, ?_⟩⟩
        rw [Function.update_self, UInt64.toNat_min]
        omega
      · obtain ⟨w, x, hw, a, z⟩ := each d mem
        rw [registry] at hw
        rw [old d mem]
        cases fair : w.slashed
        swap
        · exact ⟨w, 0, hw, a, fun h => by rw [fair] at h; cases h⟩
        obtain ⟨hx, most, least⟩ := z fair
        have inside : d.sourceIndex.toNat < s.balances.data.size := by
          have := (Array.getElem?_eq_some_iff.mp hx).1
          obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp upOk
          obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowOk
          simpa [BeaconState.putBalance] using this
        have start := Array.getElem?_eq_getElem inside
        generalize s.balances.data[d.sourceIndex.toNat] = y at start
        obtain ⟨y1, h1, e1⟩ := balance_decreaseBalance lowOk start
        obtain ⟨y2, h2, e2⟩ := balance_increaseBalance upOk h1
        cases h2.symm.trans hx
        have ne : c.sourceIndex.toNat ≠ d.sourceIndex.toNat := fun e =>
          other d (List.mem_of_mem_take mem) (UInt64.toNat_inj.mp e.symm)
        rw [ite_eq_right ne] at e1
        exact ⟨w, y, hw, a, fun _ => ⟨start, most, by omega⟩⟩
    · intro i x hx
      obtain ⟨y1, h1, e1⟩ := balance_decreaseBalance lowOk hx
      obtain ⟨y2, h2, e2⟩ := balance_increaseBalance upOk h1
      obtain ⟨z, hz, e⟩ := ledger i y2 h2
      refine ⟨z, hz, ?_⟩
      rw [outs, intos]
      by_cases e3 : c.sourceIndex.toNat = i
      · rw [ite_eq_left e3] at e1 ⊢
        rw [e3] at hb
        cases hb.symm.trans hx
        have : (min b v.effectiveBalance).toNat ≤ b.toNat := by rw [UInt64.toNat_min]; omega
        omega
      · rw [ite_eq_right e3] at e1 ⊢
        omega

end

section

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {electra : .pectra ≤ fork} {s t u : BeaconState preset fork} {c : PendingConsolidation}

/-- The epoch step of a slot settles the entry `c`. -/
private def Settles (c : PendingConsolidation) (electra : .pectra ≤ fork)
    (run : AdvanceSlotRun config checks s) : Prop :=
  ∃ (before done : BeaconState preset fork) (settled : List PendingConsolidation)
    (moved : PendingConsolidation → Nat),
    EpochTrace (EpochStage.action config checks) (EpochStage.stagesBefore .pendingConsolidations)
      run.cached before ∧
    processPendingConsolidations before electra = .ok done ∧
    EpochTrace (EpochStage.action config checks) (EpochStage.stagesAfter .pendingConsolidations)
      done run.epoched ∧
    (before.pendingConsolidations electra).data.toList =
      settled ++ (done.pendingConsolidations electra).data.toList ∧
    c ∈ settled ∧
    (∀ d ∈ settled, ∃ v, before.validators.data[d.sourceIndex.toNat]? = some v ∧
      (v.slashed = true → moved d = 0) ∧
      (v.slashed = false → v.withdrawableEpoch = getCurrentEpoch run.result ∧
        ∃ b, before.balances.data[d.sourceIndex.toNat]? = some b ∧
          moved d ≤ v.effectiveBalance.toNat ∧
          min b.toNat v.effectiveBalance.toNat ≤ moved d)) ∧
    ∀ (i : Nat) (b : Gwei), before.balances.data[i]? = some b →
      ∃ b', done.balances.data[i]? = some b' ∧
        b'.toNat + ((settled.filter fun d => d.sourceIndex.toNat = i).map moved).sum =
          b.toNat + ((settled.filter fun d => d.targetIndex.toNat = i).map moved).sum

/-- The validator at `i` has an exit, and it is slashed or it may withdraw by the epoch `E`. -/
private def Done (i E : Nat) (s : BeaconState preset fork) : Prop :=
  ∃ w, s.validators.data[i]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
    (w.slashed = false → w.withdrawableEpoch.toNat ≤ E)

private theorem Done.keep {i E E' : Nat} (h : Done i E s) (keep : Keep s t) (le : E ≤ E') :
    Done i E' t := by
  obtain ⟨w, hw, far, wd⟩ := h
  obtain ⟨z, hz, same⟩ := keep i w hw
  obtain ⟨far, -, eq⟩ := same far
  exact ⟨z, hz, far, fun h => by rw [(eq h).2]; exact Nat.le_trans (wd (eq h).1) le⟩

/-- An entry whose source is unslashed and must still wait stays in the queue. -/
private theorem early_stays (ok : processPendingConsolidations s electra = .ok t)
    (member : c ∈ (s.pendingConsolidations electra).data.toList)
    {v : Validator} (found : s.validators.data[c.sourceIndex.toNat]? = some v)
    (unslashed : v.slashed = false) (wait : getCurrentEpoch s + 1 < v.withdrawableEpoch) :
    c ∈ (t.pendingConsolidations electra).data.toList := by
  rw [processPendingConsolidations_queue ok]
  generalize (s.pendingConsolidations electra).data.toList = l at *
  induction l with
  | nil => cases member
  | cons a l ih =>
    rcases List.mem_cons.mp member with rfl | m
    · rw [List.dropWhile_cons_of_neg (by simp [found, unslashed, UInt64.not_le.mpr wait])]
      exact List.mem_cons_self
    · by_cases pass : (s.validators.data[a.sourceIndex.toNat]?.any fun source =>
          source.slashed || source.withdrawableEpoch ≤ getCurrentEpoch s + 1) = true
      · simp only [List.dropWhile_cons, pass, ↓reduceIte]
        exact ih m
      · simp only [List.dropWhile_cons, pass]
        exact List.mem_cons_of_mem _ m

private theorem next_fits (ok : processPendingConsolidations s electra = .ok t) :
    (getCurrentEpoch s + 1).toNat = (getCurrentEpoch s).toNat + 1 := by
  simp only [processPendingConsolidations, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at ok
  obtain ⟨_, next, -⟩ := ok
  have fits := (Uint64.addChecked_ok_iff.mp next).1
  exact Uint64.toNat_add_of_lt fits

/-- One slot keeps the entry, or its epoch step settles it. -/
private theorem slot_settles (run : AdvanceSlotRun config checks s)
    (ordered : PendingConsolidationsOrdered config (getCurrentEpoch s).toNat s)
    (member : c ∈ (s.pendingConsolidations electra).data.toList) :
    c ∈ (run.result.pendingConsolidations electra).data.toList ∨
      (Settles c electra run ∧ Done c.sourceIndex.toNat (getCurrentEpoch run.result).toNat
        run.result) := by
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
  have slot : before.slot = s.slot := by
    have := head.transport (fun a b : BeaconState preset fork => b.slot = a.slot) (fun _ => rfl)
      (fun one two => two.trans one)
      (fun _ _ _ _ computed => (EpochStage.action_cases.mp computed).slot_eq)
    rw [this, eq]
  have now : getCurrentEpoch before = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  have orderedAt : PendingConsolidationsOrdered config (getCurrentEpoch before).toNat before := by
    refine head.induction_on
      (fun _ u => PendingConsolidationsOrdered config (getCurrentEpoch u).toNat u) ?_
      (fun _ _ _ _ ok held => (EpochStage.action_cases.mp ok).pendingConsolidationsOrdered held)
    rw [eq]
    exact ordered
  rw [now] at orderedAt
  by_cases stays : c ∈ (done.pendingConsolidations electra).data.toList
  · refine .inl ?_
    change c ∈ (run.epoched.pendingConsolidations electra).data.toList
    rw [tailQueue]
    exact stays
  refine .inr ?_
  obtain ⟨holds, order⟩ := orderedAt
  obtain ⟨distinct, sources⟩ := holds electra
  obtain ⟨-, order⟩ := order electra
  have fits := next_fits edge
  have due : ∀ d ∈ (before.pendingConsolidations electra).data.toList,
      d ∉ (done.pendingConsolidations electra).data.toList → ∀ v,
      before.validators.data[d.sourceIndex.toNat]? = some v → v.slashed = false →
      v.withdrawableEpoch.toNat = (getCurrentEpoch s).toNat + 1 := by
    intro d md gone v hv fair
    have low := (order d md v hv).2
    have high : ¬ getCurrentEpoch before + 1 < v.withdrawableEpoch := fun wait =>
      gone (early_stays edge md hv fair wait)
    rw [UInt64.lt_iff_toNat_lt, fits, now] at high
    omega
  obtain ⟨r, pass, balances, queue⟩ := processPendingConsolidations_pass edge
  obtain ⟨moved, each, ledger⟩ := pass_ledger pass distinct
  have split := (List.take_append_drop r.2
    (before.pendingConsolidations electra).data.toList).symm
  rw [← queue] at split
  have apart : ∀ d ∈ (before.pendingConsolidations electra).data.toList.take r.2,
      d ∉ (done.pendingConsolidations electra).data.toList := by
    intro d one two
    rw [split, List.map_append, List.nodup_append] at distinct
    exact distinct.2.2 _ (List.mem_map_of_mem one) _ (List.mem_map_of_mem two) rfl
  rw [← headQueue] at start
  have read : c ∈ (before.pendingConsolidations electra).data.toList.take r.2 := by
    rw [split] at start
    exact (List.mem_append.mp start).resolve_right stays
  refine ⟨⟨before, done, _, moved, head, edge, tail, split, read, fun d md => ?_,
    fun i b hb => ?_⟩, ?_⟩
  · obtain ⟨v, b, hv, zero, fair⟩ := each d md
    exact ⟨v, hv, zero, fun h => ⟨UInt64.toNat_inj.mp
      ((due d (List.mem_of_mem_take md) (apart d md) v hv h).trans ep.symm),
      b, fair h⟩⟩
  · rw [balances]
    exact ledger i b hb
  · obtain ⟨v, hv, -, -, far⟩ := sources c start
    have here : Done c.sourceIndex.toNat ((getCurrentEpoch s).toNat + 1) done :=
      ⟨v, by rw [(processPendingConsolidations_kept edge).1]; exact hv, far,
        fun h => Nat.le_of_eq (due c start stays v hv h)⟩
    have last := here.keep (Keep.trace electra tail) (Nat.le_refl _)
    rw [ep]
    exact last

end

section

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {electra : .pectra ≤ fork} {s t u : BeaconState preset fork}

/-- The queue of partial withdrawals pays nothing to a validator that has an exit epoch. -/
private theorem partials_skip {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat}
    {index : ValidatorIndex} {v : Validator}
    (found : s.validators.data[index.toNat]? = some v) (far : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∀ (queue : List PendingPartialWithdrawal) (paid : Array Withdrawal) (next : WithdrawalIndex)
      (read : Nat) {result : WithdrawalsPart},
      getPendingPartialWithdrawals.loop s prior epoch limit queue paid next read = .ok result →
      withdrawnFrom result.withdrawals index = withdrawnFrom paid index
  | [], _, _, _, _, ok => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    rfl
  | p :: rest, paid, _, read, result, ok => by
    simp only [getPendingPartialWithdrawals.loop] at ok
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      rfl
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨w, hw, b, -, ok⟩ := ok
    split at ok
    · rename_i eligible
      simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨⟨more, _⟩, appended, ok⟩ := ok
      rw [partials_skip found far rest _ _ _ ok]
      have sum := appendWithdrawal_withdrawnFrom_eq appended #[] index
      simp only [Array.empty_append] at sum
      rw [sum, ite_eq_right (fun same => ?_), Nat.add_zero]
      subst same
      cases (getValidator_eq_ok_iff.mp hw).symm.trans found
      simp only [isEligibleForPartialWithdrawals, Bool.and_eq_true, beq_iff_eq] at eligible
      exact far eligible.1.1
    · exact partials_skip found far rest _ _ _ ok

/-- Expected withdrawals leave an exiting validator up to its max effective balance. -/
private theorem sweep_leaves {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    -- Premises and conclusion of this step.
    {index : ValidatorIndex} (named : fork < .glamsterdam ∨ isBuilderIndex index = false)
    -- Hypothesis for this step.
    (ok : getExpectedWithdrawals s capella = .ok expected)
    -- Hypothesis for this step.
    {v : Validator} (found : s.validators.data[index.toNat]? = some v)
    -- Hypothesis for this step.
    {b : Gwei} (held : s.balances.data[index.toNat]? = some b)
    -- Hypothesis for this step.
    (wait : getCurrentEpoch s < v.withdrawableEpoch) (far : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- Conclusion part for this step.
    withdrawnFrom expected.withdrawals index +
        min b.toNat (maxEffectiveBalanceAtFork preset fork v).toNat ≤ b.toNat := by
  unfold getExpectedWithdrawals at ok
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨builders, index1, _⟩, buildersOk, ⟨partials, index2, _⟩, partialsOk,
    ⟨buildersSweep, index3, _⟩, buildersSweepOk, ⟨sweep, index4, _⟩, sweepOk,
    _, _, _, _, _, _, _, _, rfl⟩ := ok
  have quiet : withdrawnFrom partials index = 0 := by
    split at partialsOk
    · unfold getPendingPartialWithdrawals at partialsOk
      simp only [bind_ok_iff, ensure_ok_iff] at partialsOk
      obtain ⟨_, _, _, _, loopOk⟩ := partialsOk
      exact (partials_skip found far _ _ _ _ loopOk).trans (by simp [withdrawnFrom])
    · cases partialsOk
      simp [withdrawnFrom]
  have both : withdrawnFrom builders index = 0 ∧ withdrawnFrom buildersSweep index = 0 := by
    by_cases gloas : .glamsterdam ≤ fork
    · have plain := named.resolve_left (Nat.not_lt_of_le gloas)
      simp only [gloas, ↓reduceDIte] at buildersOk buildersSweepOk
      constructor
      · refine withdrawnFrom_eq_zero fun withdrawal member same => ?_
        obtain ⟨_, -, name, -⟩ := getBuilderWithdrawals_pays buildersOk withdrawal member
        rw [← same, name, isBuilderIndex_convertBuilderIndexToValidatorIndex] at plain
        cases plain
      · refine withdrawnFrom_eq_zero fun withdrawal member same => ?_
        obtain ⟨k, inside, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp member)
        obtain ⟨_, _, _, name, -⟩ := getBuildersSweepWithdrawals_pays buildersSweepOk k inside
        rw [← same, name, isBuilderIndex_convertBuilderIndexToValidatorIndex] at plain
        cases plain
    · simp only [gloas, ↓reduceDIte, Except.ok.injEq] at buildersOk buildersSweepOk
      cases buildersOk
      cases buildersSweepOk
      simp [withdrawnFrom]
  unfold getValidatorsSweepWithdrawals at sweepOk
  simp only [bind_ok_iff, ensure_ok_iff] at sweepOk
  obtain ⟨_, _, loopOk⟩ := sweepOk
  exact getValidatorsSweepWithdrawals_loop_capped found held wait _ _ _ _ _
    (by simp only [withdrawnFrom_append, both, quiet]
        simp [withdrawnFrom]) loopOk

/-- When a block computes its withdrawals, a source with an exit still has that exit. -/
private theorem headed_keeps {engine : ExecutionEngine preset fork} {block :
    BeaconBlock preset fork}
    (electra : .pectra ≤ fork) (run : StateBeforeOperationsRun config checks engine s block) :
    Keep s run.headed ∧ run.headed.slot = s.slot := by
  obtain ⟨_, _, headed⟩ := processBlockHeader_eq run.headedOk
  have parented : Keep s run.parented ∧ run.parented.slot = s.slot := by
    by_cases gloas : .glamsterdam ≤ fork
    · exact ⟨(keep_walk (electra := electra)).parent (run.parentedOk gloas),
        (frame_processParentExecutionPayload (run.parentedOk gloas)).slot⟩
    · rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact ⟨.refl _, rfl⟩
  rw [headed]
  exact ⟨parented.1.trans (.of_data rfl), parented.2⟩

end

section

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {c : PendingConsolidation}

/-- The upgrades of a slot keep a source that is done, although PQ moves its exit earlier. -/
private theorem done_upgrades {s t : ForkedBeaconState preset} {i E : Nat} (electra :
    .pectra ≤ s.fork)
    (ok : processUpgrades config checks s = .ok t) (held : Done i E s.state) :
    Done i E t.state := by
  suffices .pectra ≤ t.fork ∧ Done i E t.state from this.2
  refine processUpgrades_induction (property := fun u => .pectra ≤ u.fork ∧ Done i E u.state) ?_
    ⟨electra, held⟩ ok
  rintro ⟨fork, a⟩ b ⟨early, held⟩ next
  dsimp only at early held
  refine ⟨Nat.le_trans early (Nat.le_of_lt b.property), ?_⟩
  cases fork <;> first
    | exact absurd early (by decide)
    | (simp only [upgradeNext] at next; cases next; done)
    | simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at next
  all_goals obtain ⟨_, upgraded, rfl⟩ := next
  · simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    exact held
  · unfold upgradeToGloas at upgraded
    obtain ⟨root, -, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    exact held
  · rw [upgradeToHeze_ok_iff.mp upgraded]
    exact held
  · obtain ⟨v, found, far, wd⟩ := held
    obtain ⟨w, hw, made⟩ := upgradeToPq_validator upgraded found
    refine ⟨w, hw, ?_⟩
    unfold PqMigrated at made
    generalize (validatorPqData a)[i.toUInt64]? = data at made
    rcases data with _ | data
    · obtain ⟨-, rfl⟩ := made
      constructor
      · intro same
        have same := congrArg UInt64.toNat same
        change (min v.exitEpoch (getCurrentEpoch a)).toNat = _ at same
        rw [UInt64.toNat_min] at same
        have top : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
        have most := v.exitEpoch.toNat_lt
        exact far (UInt64.toNat_inj.mp (by omega))
      · intro fair
        change v.slashed = false at fair
        have := wd fair
        change (if v.slashed = true then v.withdrawableEpoch else _).toNat ≤ E
        rw [fair, ite_eq_right Bool.false_ne_true, UInt64.toNat_min]
        omega
    · subst made
      exact ⟨far, wd⟩

/-- The entry `c` is settled in the slot from `a` to `b`. -/
private def SettledIn (c : PendingConsolidation) {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : Prop :=
  ∃ (a b : ForkedBeaconState preset) (ok : advanceSlotAcross config checks a = .ok b)
    (later : .pectra ≤ a.fork) (slot : AdvanceSlotRun config checks a.state),
    run.Contains (.slot ok) ∧ advanceSlot config checks a.state = .ok slot.result ∧
    c ∈ (a.state.pendingConsolidations later).data ∧ Settles c later slot

private theorem SettledIn.snoc {x y z : ForkedBeaconState preset} {run : Run config checks x y}
    {step : Step config checks y z} (h : SettledIn c run) : SettledIn c (run.snoc step) := by
  obtain ⟨a, b, ok, later, slot, member, rest⟩ := h
  exact ⟨a, b, ok, later, slot, .earlier member step, rest⟩

/-- Along a run the entry stays, or one slot settles it and its source is done. -/
private theorem run_settles {x y : ForkedBeaconState preset} (run : Run config checks x y)
    -- Premises and conclusion of this step.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- Hypothesis for this step.
    (electraX : .pectra ≤ x.fork)
    (ordered : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      run.Contains step →
        PendingConsolidationsOrdered config (getCurrentEpoch a.state).toNat a.state)
    -- Hypothesis for this step.
    (member : c ∈ (x.state.pendingConsolidations electraX).data.toList) :
    -- Conclusion part for this step.
    ∃ late : .pectra ≤ y.fork,
      c ∈ (y.state.pendingConsolidations late).data.toList ∨
      -- Conclusion part for this step.
      (SettledIn c run ∧
        -- Conclusion part for this step.
        Done c.sourceIndex.toNat (getCurrentEpoch y.state).toNat y.state) := by
  induction run with
  | nil => exact ⟨electraX, .inl member⟩
  | @snoc middle last pre step ih =>
    obtain ⟨electra, held⟩ := ih fun step' member => ordered step' (.earlier member step)
    have order := ordered step (.last pre step)
    have grows := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    refine ⟨Nat.le_trans electra step.chainStep.fork_le, ?_⟩
    cases step with
    | block engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      rcases held with held | ⟨settled, done⟩
      · obtain ⟨-, appends⟩ := ConsolidationQueueRise.applySignedBlock_appends delay ok
        obtain ⟨added, queue, -⟩ := appends electra
        refine .inl ?_
        rw [queue]
        exact List.mem_append_left _ held
      · exact .inr ⟨settled.snoc,
          done.keep ((keep_walk (electra := electra)).block run.processedOk) grows⟩
    | slot ok =>
      obtain ⟨t, slotOk, upgraded⟩ := bind_ok_iff.mp ok
      obtain ⟨slot, rfl⟩ := advanceSlot_steps slotOk
      have queue := processUpgrades_fundingSources upgraded
      have now : getCurrentEpoch last.state = getCurrentEpoch slot.result := by
        simp only [getCurrentEpoch, processUpgrades_slot upgraded]
      rcases held with held | ⟨settled, done⟩
      · rcases slot_settles slot order held with stays | ⟨settles, done⟩
        · refine .inl ?_
          rw [fundingSources_of_electra (Nat.le_trans electra (Step.slot ok).chainStep.fork_le),
            fundingSources_of_electra electra] at queue
          rw [queue]
          exact stays
        · refine .inr ⟨⟨_, _, ok, electra, slot, .last pre _, slotOk,
            Array.mem_toList_iff.mp held, settles⟩, ?_⟩
          rw [now]
          exact done_upgrades (s := ⟨middle.fork, slot.result⟩) electra upgraded done
      · refine .inr ⟨settled.snoc, ?_⟩
        refine done_upgrades (s := ⟨middle.fork, slot.result⟩) electra upgraded (done.keep ?_ grows)
        obtain ⟨_, eq⟩ := processSlot_ok slot.cachedOk
        have start : Keep middle.state slot.cached := .of_data (by rw [eq])
        rcases processEpochIfLastSlot_cases slot.epochedOk with ⟨-, epoch⟩ | ⟨-, same⟩
        · exact (start.trans (.trace electra (processEpoch_trace epoch))).trans (.of_data rfl)
        · refine start.trans (.of_data ?_)
          change slot.epoched.validators.data = _
          rw [same]

end

section

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The PQ upgrade keeps slashing and bounds each unslashed queued source's withdrawable epoch. -/
private theorem source_lowered {s : BeaconState preset .hegota} {t : BeaconState preset .pq}
    -- Premises and conclusion of this step.
    (ok : upgradeToPq config s = .ok t) (live : PqRegistrationsLive s) {i : ValidatorIndex}
    -- Hypothesis for this step.
    {v w : Validator} (found : s.validators.data[i.toNat]? = some v)
    -- Hypothesis for this step.
    (far : v.exitEpoch ≠ FAR_FUTURE_EPOCH) (now : t.validators.data[i.toNat]? = some w) :
    -- Conclusion part for this step.
    w.slashed = v.slashed ∧
      -- Conclusion part for this step.
      (v.slashed = true → w.withdrawableEpoch.toNat = v.withdrawableEpoch.toNat) ∧
      -- Conclusion part for this step.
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

/-- The upgrade to PQ keeps the queue in order, however long the queue is. -/
private theorem sound_pq {s : BeaconState preset .hegota} {t : BeaconState preset .pq}
    (ok : upgradeToPq config s = .ok t) (live : PqRegistrationsLive s)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.WithdrawalDelaysOrdered) (holds : PendingConsolidationsSound config s) :
    PendingConsolidationsSound config t := by
  obtain ⟨⟨base, order⟩, apart⟩ := holds
  have size := upgradeToPq_validators_size ok
  have migrated := fun (i : Nat) v found =>
    upgradeToPq_validator (position := i) (validator := v) ok found
  have lowered := @source_lowered _ _ _ _ ok live
  have electra : Fork.pectra ≤ .hegota := by decide
  obtain ⟨queue, earliest, epoch⟩ :
      (t.pendingConsolidations (by decide)).data = (s.pendingConsolidations electra).data ∧
        t.earliestConsolidationEpoch (by decide) = s.earliestConsolidationEpoch electra ∧
          getCurrentEpoch t = getCurrentEpoch s := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp ok
    exact ⟨rfl, rfl, rfl⟩
  clear ok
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
    exact ⟨v, found, lowered found far now⟩
  refine ⟨⟨fun witness => ?_, fun witness => ?_⟩, fun witness c mem => ?_⟩
  · rw [queue, epoch]
    refine ⟨unique, fun c mem => ?_⟩
    obtain ⟨v, read, active, lower, assigned⟩ := sources c mem
    obtain ⟨w, now, made⟩ := migrated _ v read
    exact ⟨w, now, by rw [made.activationEpoch]; exact active, made.withdrawalDelay delays lower,
      made.exitEpoch_ne assigned⟩
  · rw [queue, earliest, epoch]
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

/-- An upgrade before PQ keeps the queue in order. -/
private theorem sound_early {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (early : post.val.fork < .pq)
    (holds : PendingConsolidationsSound config pre.state) :
    PendingConsolidationsSound config post.val.state := by
  refine upgradeNext_pending (P := fun {f} s => f < .pq → PendingConsolidationsSound config s)
    (fun _ before _ => ?_) (fun _ _ empty _ => ?_)
    (fun {_ _ s t} electra later early _ slot validators queue earliest holds _ => ?_)
    (fun _ _ _ _ late => absurd late (Nat.lt_irrefl _)) (fun _ => holds) ok early
  · exact ⟨⟨fun e => absurd e (Nat.not_le_of_lt before),
      fun e => absurd e (Nat.not_le_of_lt before)⟩, fun e => absurd e (Nat.not_le_of_lt before)⟩
  · exact ⟨⟨fun e => by simp [empty e], fun e => by simp [empty e]⟩, fun e => by simp [empty e]⟩
  · have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
    obtain ⟨⟨base, order⟩, apart⟩ := holds early
    refine ⟨⟨fun _ => ?_, fun _ => ?_⟩, fun _ => ?_⟩
    · simpa only [queue, validators, epoch] using base electra
    · simpa only [queue, validators, earliest, epoch] using order electra
    · simpa only [queue, validators] using apart electra

/-- The upgrades of a slot keep the queue in order, and each PQ registration live. -/
private theorem sound_upgrades {x y : ForkedBeaconState preset}
    (ok : processUpgrades config checks x = .ok y)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : .pq ≤ y.fork → config.WithdrawalDelaysOrdered)
    (live : .pq ≤ y.fork → PqRegistrationsLive x.state)
    (holds : PendingConsolidationsSound config x.state) :
    PendingConsolidationsSound config y.state := by
  suffices (.pq ≤ y.fork → config.WithdrawalDelaysOrdered ∧ PqRegistrationsLive y.state) →
      PendingConsolidationsSound config y.state by
    refine this fun late => ⟨delays late, ?_⟩
    by_cases heze : .hegota ≤ y.fork ∧ y.fork < .pq
    · exact absurd heze.2 (Nat.not_lt_of_le late)
    · exact .of_not_heze heze
  by_cases late : .pq ≤ y.fork
  swap
  · refine fun _ => (processUpgrades_induction (property := fun z => z.fork < .pq →
      PendingConsolidationsSound config z.state) (fun {pre post} held next early =>
        sound_early next early (held (Nat.lt_trans post.property early)))
        (fun _ => holds) ok) (Nat.lt_of_not_le late)
  have delays := delays late
  refine fun _ => (processUpgrades_induction (property := fun z =>
    PqRegistrationsLive z.state ∧ PendingConsolidationsSound config z.state) ?_
      ⟨live late, holds⟩ ok).2
  rintro ⟨fork, a⟩ b ⟨live, held⟩ next
  have early := fun h => sound_early next h held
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

/-- On a chain from genesis, the pending consolidation queue stays ordered at every fork. -/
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

end

/-- A queued consolidation settles at its source's withdrawable epoch, before any withdrawal tak -/
theorem queued_consolidation_on_time {preset : Preset} {config : Config} {checks : SignatureChecks}
    {g x y : ForkedBeaconState preset}
    -- A chain from genesis to `x`, then any run of slots and signed blocks to `y`.
    (genesis : Genesis (config := config) (checks := checks) g) (before : Run config checks g x)
    (run : Run config checks x y)
    -- Hypothesis for this step.
    (electraX : .pectra ≤ x.fork) (electraY : .pectra ≤ y.fork)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- At PQ, unregistered withdrawal delay is not shorter than the minimum delay.
    (delays : .pq ≤ y.fork → config.WithdrawalDelaysOrdered)
    -- Hypothesis for this step.
    (slots : .pq ≤ y.fork → 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The consolidation `c` is in the queue at `x`.
    {c : PendingConsolidation} (pending : c ∈ (x.state.pendingConsolidations electraX).data) :
    -- On time: unless its source is slashed, `c` is queued exactly while the source must wait.
    (∃ w, y.state.validators.data[c.sourceIndex.toNat]? = some w ∧
      (w.slashed = false → (c ∈ (y.state.pendingConsolidations electraY).data ↔
        getCurrentEpoch y.state < w.withdrawableEpoch))) ∧
    -- If `c` has left the queue, one slot of the run settled it, the slot from `a` to `b`.
    (c ∉ (y.state.pendingConsolidations electraY).data →
      ∃ (a b : ForkedBeaconState preset) (ok : advanceSlotAcross config checks a = .ok b)
        (later : .pectra ≤ a.fork) (slot : AdvanceSlotRun config checks a.state)
        -- The stage of the epoch starts at `start` and ends at `done`.
        (start done : BeaconState preset a.fork)
        (settled : List PendingConsolidation) (moved : PendingConsolidation → Nat),
        run.Contains (.slot ok) ∧ advanceSlot config checks a.state = .ok slot.result ∧
        c ∈ (a.state.pendingConsolidations later).data ∧
        EpochTrace (EpochStage.action config checks)
          (EpochStage.stagesBefore .pendingConsolidations) slot.cached start ∧
        processPendingConsolidations start later = .ok done ∧
        EpochTrace (EpochStage.action config checks)
          (EpochStage.stagesAfter .pendingConsolidations) done slot.epoched ∧
        -- It takes the entries `settled` off the front of the queue, and `c` is one of them.
        (start.pendingConsolidations later).data.toList =
          settled ++ (done.pendingConsolidations later).data.toList ∧
        c ∈ settled ∧
        (∀ d ∈ settled, ∃ v, start.validators.data[d.sourceIndex.toNat]? = some v ∧
          -- An entry with a slashed source moves nothing.
          (v.slashed = true → moved d = 0) ∧
          -- Any other settles in the first slot of the epoch in which its source may withdraw.
          (v.slashed = false → v.withdrawableEpoch = getCurrentEpoch slot.result ∧
            ∃ balance, start.balances.data[d.sourceIndex.toNat]? = some balance ∧
              -- It moves the effective balance, or at least the whole balance if that is less.
              moved d ≤ v.effectiveBalance.toNat ∧
              min balance.toNat v.effectiveBalance.toNat ≤ moved d)) ∧
        -- Each balance changes by just what the settled entries move into it and out of it.
        ∀ (i : Nat) (balance : Gwei), start.balances.data[i]? = some balance →
          ∃ balance', done.balances.data[i]? = some balance' ∧
            balance'.toNat + ((settled.filter fun d => d.sourceIndex.toNat = i).map moved).sum =
              balance.toNat +
                ((settled.filter fun d => d.targetIndex.toNat = i).map moved).sum) ∧
    -- No loss on the way: take a block of the run that starts with `c` in the queue.
    ∀ (fork : Fork) (s t : BeaconState preset fork) (engine : ExecutionEngine preset fork)
      (block : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, s⟩ = false)
      (ok : applySignedBlock config checks engine s block true = .ok t)
      (input : StateBeforeOperationsRun config checks engine s block.message)
      (electra : .pectra ≤ fork) (capella : .shapella ≤ fork) (expected : ExpectedWithdrawals)
      (v : Validator) (balance : Gwei),
      run.Contains (.block engine block due ok) →
      c ∈ (s.pendingConsolidations electra).data →
      -- From Gloas the index of the source must not read as the index of a builder.
      (.glamsterdam ≤ fork → isBuilderIndex c.sourceIndex = false) →
      -- `expected` lists the withdrawals of this block, read where the block computes them.
      getExpectedWithdrawals input.headed capella = .ok expected →
      input.headed.validators.data[c.sourceIndex.toNat]? = some v →
      input.headed.balances.data[c.sourceIndex.toNat]? = some balance →
      -- They leave the source its balance, up to its largest effective balance.
      withdrawnFrom expected.withdrawals c.sourceIndex +
        min balance.toNat (maxEffectiveBalanceAtFork preset fork v).toNat ≤ balance.toNat := by
  -- The queue is in order at the start of each step.
  have ordered : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      run.Contains step →
        PendingConsolidationsOrdered config (getCurrentEpoch a.state).toNat a.state := by
    intro a b step member
    obtain ⟨pre, post, -⟩ := run.contains_split step member
    have up : a.fork ≤ y.fork :=
      Nat.le_trans step.chainStep.fork_le (fork_le_of_chainSteps post.chainSteps)
    exact (sound_run genesis delay (before.append pre)
      (fun late => delays (Nat.le_trans late up)) fun late => slots (Nat.le_trans late up)).1
  obtain ⟨holds, order⟩ := (sound_run genesis delay (before.append run) delays slots).1
  obtain ⟨-, sources⟩ := holds electraY
  obtain ⟨-, order⟩ := order electraY
  obtain ⟨_, fate⟩ := run_settles run delay electraX ordered (Array.mem_toList_iff.mpr pending)
  refine ⟨?_, fun gone => ?_, ?_⟩
  · rcases fate with stays | ⟨-, w, hw, -, over⟩
    · obtain ⟨w, hw, -⟩ := sources c stays
      exact ⟨w, hw, fun _ => ⟨fun _ => UInt64.lt_iff_toNat_lt.mpr (order c stays w hw).2,
        fun _ => Array.mem_toList_iff.mp stays⟩⟩
    · refine ⟨w, hw, fun fair => ⟨fun stays => ?_, fun wait => ?_⟩⟩
      · exact UInt64.lt_iff_toNat_lt.mpr (order c (Array.mem_toList_iff.mpr stays) w hw).2
      · exact absurd (over fair) (Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp wait))
  · rcases fate with stays | ⟨⟨a, b, ok, later, slot, inside, done, member, settles⟩, -⟩
    · exact absurd (Array.mem_toList_iff.mp stays) gone
    · obtain ⟨start, last, settled, moved, rest⟩ := settles
      exact ⟨a, b, ok, later, slot, start, last, settled, moved, inside, done, member, rest⟩
  · intro fork s t engine block due ok input electra capella expected v balance inside queued
      named computed found held
    obtain ⟨holds, order⟩ := ordered _ inside
    obtain ⟨u, hu, -, -, far⟩ := (holds electra).2 c (Array.mem_toList_iff.mpr queued)
    have wait := ((order electra).2 c (Array.mem_toList_iff.mpr queued) u hu).2
    obtain ⟨keep, slot⟩ := headed_keeps electra input
    obtain ⟨w, hw, same⟩ := keep _ u hu
    cases found.symm.trans hw
    obtain ⟨far, later, -⟩ := same far
    refine sweep_leaves ?_ computed found held ?_ far
    · by_cases gloas : .glamsterdam ≤ fork
      · exact .inr (named gloas)
      · exact .inl (Nat.lt_of_not_le gloas)
    · have now : getCurrentEpoch input.headed = getCurrentEpoch s := by
        simp only [getCurrentEpoch, slot]
      rw [now]
      exact UInt64.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mpr wait) later

end EthLib.Consensus.Proofs.Transition.ConsolidationOnTime
