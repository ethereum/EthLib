module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: what a parent payload with execution requests keeps

From Gloas a full parent payload may carry execution requests.

They keep the slashed flag, the VRF root and the leanXMSS key of each validator.

They keep the budget bounds, with the budget raised by the amounts of the deposit requests.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Xmss

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-! ## The records that an honest block reads -/

/-- Each validator of the first state keeps its slashed flag, its VRF root and its leanXMSS key. -/
def SigningRecordsKept (state after : BeaconState preset fork) : Prop :=
  ∀ (position : Nat) (old : Validator), state.validators.data[position]? = some old →
    ∃ new : Validator, after.validators.data[position]? = some new ∧
      new.slashed = old.slashed ∧ new.vrfRoot = old.vrfRoot ∧ new.xmssPubkey = old.xmssPubkey

theorem SigningRecordsKept.refl (state : BeaconState preset fork) :
    SigningRecordsKept state state :=
  fun _ old found => ⟨old, found, rfl, rfl, rfl⟩

theorem SigningRecordsKept.trans {first second third : BeaconState preset fork}
    (one : SigningRecordsKept first second) (two : SigningRecordsKept second third) :
    SigningRecordsKept first third := fun position old found => by
  obtain ⟨middle, middleOk, slashedOne, rootOne, keyOne⟩ := one position old found
  obtain ⟨new, newOk, slashedTwo, rootTwo, keyTwo⟩ := two position middle middleOk
  exact ⟨new, newOk, slashedTwo.trans slashedOne, rootTwo.trans rootOne, keyTwo.trans keyOne⟩

theorem SigningRecordsKept.of_validators {state after : BeaconState preset fork}
    (validators : after.validators.data = state.validators.data) : SigningRecordsKept state after :=
  fun _ old found => ⟨old, by rw [validators]; exact found, rfl, rfl, rfl⟩

/-- Writing a record with the same slashed flag, VRF root and leanXMSS key keeps the records. -/
theorem signingRecordsKept_setValidator {state after : BeaconState preset fork}
    {index : ValidatorIndex} {validator old : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (same : validator.slashed = old.slashed ∧ validator.vrfRoot = old.vrfRoot ∧
      validator.xmssPubkey = old.xmssPubkey) : SigningRecordsKept state after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read := getValidator_eq_ok_iff.mp found
  intro position prev located
  by_cases here : position = index.toNat
  · subst here
    rw [read] at located
    obtain rfl := Option.some.inj located
    refine ⟨validator, ?_, same⟩
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside]
  · refine ⟨prev, ?_, rfl, rfl, rfl⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm here, ↓reduceIte]
    exact located

/-- An exit writes only the exit and the withdrawable epochs of one validator. -/
theorem signingRecordsKept_initiateValidatorExit {state after : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config state index = .ok after) :
    SigningRecordsKept state after := by
  obtain ⟨old, read, ⟨-, rfl⟩ | ⟨-, queued, exitEpoch, withdrawable, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact SigningRecordsKept.refl _
  -- The exit queue moves no validator.
  · have same := (exitQueue_validators_removed queue).1
    exact fun position prev located => signingRecordsKept_setValidator
      ((getValidator_of_validators_eq same index).trans read) set ⟨rfl, rfl, rfl⟩ position prev
      (by rw [same]; exact located)

private theorem signingRecordsKept_processWithdrawalRequest {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    SigningRecordsKept state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, -, exited⟩ | ⟨_, _, _, -, withdrawn⟩
  · exact SigningRecordsKept.refl _
  · exact signingRecordsKept_initiateValidatorExit exited
  -- A partial withdrawal only moves the churn and appends to its queue.
  · simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure,
      Except.pure] at withdrawn
    obtain ⟨_, _, _, _, withdrawn⟩ := withdrawn
    split at withdrawn
    · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at withdrawn
      obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := withdrawn
      obtain ⟨-, validators, -⟩ := computeExitEpochAndUpdateChurn_earliest churned
      exact SigningRecordsKept.of_validators (by rw [validators])
    · cases withdrawn
      exact SigningRecordsKept.refl _

private theorem signingRecordsKept_processConsolidationRequest
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    SigningRecordsKept state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, -, switched⟩ | ⟨source, record, _, _, accepted, queued⟩
  · exact SigningRecordsKept.refl _
  -- A switch rewrites the credentials, then queues the excess balance.
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    obtain ⟨_, written⟩ := queueExcessActiveBalance_writes run.queuedOk
    have queued : run.queued.validators.data = run.switched.validators.data := by rw [written]
    exact (signingRecordsKept_setValidator run.validatorOk run.switchedOk ⟨rfl, rfl, rfl⟩).trans
      (SigningRecordsKept.of_validators queued)
  -- A queued consolidation sets the exit and the withdrawable epochs of its source.
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have found : getValidator run.churn.result.1 source = .ok record :=
      getValidator_eq_ok_iff.mpr accepted.sourceAt
    exact (SigningRecordsKept.of_validators rfl).trans
      ((signingRecordsKept_setValidator found run.writtenOk ⟨rfl, rfl, rfl⟩).trans
        (SigningRecordsKept.of_validators rfl))

private theorem signingRecordsKept_processVoluntaryExitRequest
    {state after : BeaconState preset fork} {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    SigningRecordsKept state after := by
  rcases voluntaryExitRequest_cases computed with rfl | ⟨_, _, -, exited⟩
  · exact SigningRecordsKept.refl _
  · exact signingRecordsKept_initiateValidatorExit exited

/-- From Gloas the parent payload keeps the records that an honest block reads, with any requests.

They are the slashed flag, the VRF root and the leanXMSS key of each validator. -/
theorem signingRecordsKept_processParentExecutionPayload {checks : SignatureChecks}
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    SigningRecordsKept state after :=
  processParentExecutionPayload_step_of SigningRecordsKept SigningRecordsKept.refl
    (fun one two => one.trans two)
    (fun _ validators => SigningRecordsKept.of_validators (by rw [validators]))
    signingRecordsKept_processWithdrawalRequest signingRecordsKept_processConsolidationRequest
    signingRecordsKept_processVoluntaryExitRequest computed

/-! ## The budget across the parent payload -/

/-- Writing one entry of the second list of a sum read in step changes the sum by that term. -/
private theorem sum_zipWith_set_right {α β : Type} (f : α → β → Nat) (value : β) :
    ∀ (first : List α) (second : List β) (index : Nat) (inFirst : index < first.length)
      (inSecond : index < second.length),
      (first.zipWith f (second.set index value)).sum + f first[index] second[index] =
        (first.zipWith f second).sum + f first[index] value
  | [], _, _, inFirst, _ => absurd inFirst (Nat.not_lt_zero _)
  | _ :: _, [], _, _, inSecond => absurd inSecond (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, _ => by
    simp only [List.set_cons_zero, List.zipWith_cons_cons, List.sum_cons,
      List.getElem_cons_zero]
    omega
  | _ :: first, _ :: second, index + 1, inFirst, inSecond => by
    have := sum_zipWith_set_right f value first second index
      (by simpa using inFirst) (by simpa using inSecond)
    simp only [List.set_cons_succ, List.zipWith_cons_cons, List.sum_cons,
      List.getElem_cons_succ]
    omega

/-- Writing one entry of the first list of a sum read in step does not raise the sum.

The term at that entry must not grow. -/
private theorem sum_zipWith_set_left_le {α β : Type} (f : α → β → Nat) (value : α) :
    ∀ (first : List α) (second : List β) (index : Nat),
      (∀ b, ∀ inside : index < first.length, f value b ≤ f first[index] b) →
      ((first.set index value).zipWith f second).sum ≤ (first.zipWith f second).sum
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | a :: first, b :: second, 0, bounded => by
    have := bounded b (by simp)
    simp only [List.set_cons_zero, List.zipWith_cons_cons, List.sum_cons,
      List.getElem_cons_zero] at this ⊢
    omega
  | a :: first, b :: second, index + 1, bounded => by
    have := sum_zipWith_set_left_le f value first second index fun b inside =>
      bounded b (by simpa using inside)
    simp only [List.set_cons_succ, List.zipWith_cons_cons, List.sum_cons]
    omega

/-- The bounds of a budget carry to a later state, given what that state changes.

That state may change the registry, the balances, the pending deposits and the exit churn.

Each change must stay within the given bounds. -/
private theorem withinBudget_of {budget raised scoreBound : Nat}
    {state after : BeaconState preset fork}
    (holds : WithinBudget budget scoreBound state) (le : budget ≤ raised)
    (size : after.validators.data.size = state.validators.data.size)
    (balancesSize : after.balances.data.size = state.balances.data.size)
    (capped : ∀ validator ∈ after.validators.data,
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator)
    (funded : stakeSum after + pendingDepositSum after ≤ raised)
    (slashings : after.slashings = state.slashings)
    (scores : after.inactivityScores = state.inactivityScores)
    (depositCarry : after.depositBalanceToConsume = state.depositBalanceToConsume)
    (exitCarry : ∀ electra : .pectra ≤ fork, (after.exitBalanceToConsume electra).toNat ≤ raised) :
    WithinBudget raised scoreBound after := by
  refine ⟨?_, ?_, capped, funded, ?_, ?_, fun electra => ⟨?_, exitCarry electra⟩⟩
  · have within := holds.within
    unfold BeaconState.RegistryWithinLimit at within ⊢
    omega
  · have matched := holds.matched
    unfold BalancesMatch at matched ⊢
    omega
  · rw [slashedBalanceSum_eq_of_slashings slashings]
    exact Nat.le_trans holds.slashed le
  · rw [scores]
    exact holds.scored
  · rw [depositCarry]
    exact Nat.le_trans (holds.carried electra).1 le

/-- What the attestation steps read of a state that a parent payload reaches, with a budget.

It holds the budget bounds, the sizes of the flags and the size of the registry.

Its pending payments weigh at most those of the first state. -/
private structure PayloadCarried (scoreBound : Nat) (first : BeaconState preset fork)
    (budget : Nat) (state : BeaconState preset fork) : Prop where
  holds : WithinBudget budget scoreBound state
  flags : ParticipationMatches state
  size : state.validators.data.size = first.validators.data.size
  payments : ∀ (gloas : .glamsterdam ≤ fork) (position : Nat)
    (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat),
    (state.builderPendingPayments gloas)[position].weight.toNat ≤
      (first.builderPendingPayments gloas)[position].weight.toNat

/-- A step that keeps every field that the carried facts read keeps them. -/
private theorem PayloadCarried.of_eq {scoreBound budget : Nat}
    {first state after : BeaconState preset fork}
    (carried : PayloadCarried scoreBound first budget state)
    (validators : after.validators = state.validators) (balances : after.balances = state.balances)
    (pending : after.pendingDeposits = state.pendingDeposits)
    (slashings : after.slashings = state.slashings)
    (previous : after.previousEpochParticipation = state.previousEpochParticipation)
    (current : after.currentEpochParticipation = state.currentEpochParticipation)
    (scores : after.inactivityScores = state.inactivityScores)
    (depositCarry : after.depositBalanceToConsume = state.depositBalanceToConsume)
    (exitCarry : after.exitBalanceToConsume = state.exitBalanceToConsume)
    (payments : after.builderPendingPayments = state.builderPendingPayments) :
    PayloadCarried scoreBound first budget after := by
  have stake : stakeSum after = stakeSum state := by unfold stakeSum; rw [validators, balances]
  have queued : pendingDepositSum after = pendingDepositSum state := by
    unfold pendingDepositSum
    rw [pending]
  refine ⟨withinBudget_of carried.holds (Nat.le_refl _) (by rw [validators])
    (by rw [balances]) (by rw [validators]; exact carried.holds.capped)
    (by rw [stake, queued]; exact carried.holds.funded) slashings scores depositCarry
    (fun electra => by rw [exitCarry]; exact (carried.holds.carried electra).2), ?_,
    by rw [validators]; exact carried.size,
    fun gloas => by rw [payments]; exact carried.payments gloas⟩
  intro altair
  rw [previous, current, validators]
  exact carried.flags altair

/-- A larger budget is a budget too. -/
private theorem PayloadCarried.mono {scoreBound budget raised : Nat}
    {first state : BeaconState preset fork} (carried : PayloadCarried scoreBound first budget state)
    (le : budget ≤ raised) : PayloadCarried scoreBound first raised state :=
  ⟨withinBudget_of carried.holds le rfl rfl carried.holds.capped
    (Nat.le_trans carried.holds.funded le) rfl rfl rfl
    (fun electra => Nat.le_trans (carried.holds.carried electra).2 le),
    carried.flags, carried.size, carried.payments⟩

/-- From Gloas the churn of exits is at most a budget of the state.

The least churn and one increment must be within the budget, and the budget must fit in 64 bits. -/
theorem exitChurnLimit_le_of_withinBudget {budget scoreBound : Nat}
    {state : BeaconState preset fork} {churn : Gwei} (gloas : .glamsterdam ≤ fork)
    (holds : WithinBudget budget scoreBound state) (fits : budget < 2 ^ 64)
    (minChurn : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget)
    (computed : exitChurnLimit config state = .ok churn) : churn.toNat ≤ budget := by
  unfold exitChurnLimit at computed
  rw [ite_eq_left gloas] at computed
  obtain ⟨total, totalOk, -, rfl⟩ := getExitChurnLimit_ok_iff.mp computed
  obtain ⟨other, otherOk, -, small⟩ := getTotalActiveBalance_exists_ok holds.within
    (Nat.lt_of_le_of_lt holds.effectiveBalanceSum_le fits)
  rw [totalOk, Except.ok.injEq] at otherOk
  subst otherOk
  -- The total active balance is one increment, or at most the effective balances.
  have totalLe : total.toNat ≤ budget := by
    rcases small with same | small
    · rw [same]
      exact incrementLe
    · exact Nat.le_trans small holds.effectiveBalanceSum_le
  have shareLe : (total / config.CHURN_LIMIT_QUOTIENT_GLOAS).toNat ≤ budget := by
    rw [UInt64.toNat_div]
    exact Nat.le_trans (Nat.div_le_self _ _) totalLe
  have maxLe : (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
      (total / config.CHURN_LIMIT_QUOTIENT_GLOAS)).toNat ≤ budget := by
    rw [UInt64.max_def]
    split
    · exact shareLe
    · exact minChurn
  -- Rounding down to an increment does not raise it.
  rw [toNat_roundToIncrement]
  omega

/-- The conditions on the budget that the exit churn of a parent payload needs. -/
private structure ChurnRoom (budget : Nat) : Prop where
  fits : budget < 2 ^ 64
  minChurn : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget
  incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget

/-- From Gloas the churn of an exit keeps the carried facts.

The churn left is at most the larger of the churn left before and one churn. -/
private theorem PayloadCarried.exitChurn {scoreBound budget : Nat}
    {first state : BeaconState preset fork} {electra : .pectra ≤ fork} {amount : Gwei}
    {out : BeaconState preset fork × Epoch} (gloas : .glamsterdam ≤ fork)
    (room : ChurnRoom (preset := preset) (config := config) budget)
    (carried : PayloadCarried scoreBound first budget state)
    (computed : computeExitEpochAndUpdateChurn config state electra amount = .ok out) :
    PayloadCarried scoreBound first budget out.1 := by
  obtain ⟨run, rfl⟩ := computeExitEpochAndUpdateChurn_steps computed
  have churnLe := exitChurnLimit_le_of_withinBudget gloas carried.holds room.fits room.minChurn
    room.incrementLe run.perEpochChurnOk
  have oldLe := (carried.holds.carried electra).2
  obtain ⟨-, spent, last⟩ := churnQueue_spend run.placed
  have availableLe : (if state.earliestExitEpoch electra < max (state.earliestExitEpoch electra)
      run.firstEpoch then run.perEpochChurn else state.exitBalanceToConsume electra).toNat ≤
        budget := by
    split
    · exact churnLe
    · exact oldLe
  -- The queue takes the first open epoch, or it leaves less than one churn.
  have leftLe : run.left.toNat ≤ budget := by
    rcases last with same | below
    · rw [same, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at spent
      omega
    · omega
  exact ⟨withinBudget_of carried.holds (Nat.le_refl _) rfl rfl carried.holds.capped
    carried.holds.funded rfl rfl rfl (fun _ => leftLe), carried.flags, carried.size,
    carried.payments⟩

/-- Writing one validator keeps the carried facts, when its effective balance stays.

Its effective balance must stay within its largest one. -/
private theorem PayloadCarried.setValidator {scoreBound budget : Nat}
    {first state after : BeaconState preset fork} {index : ValidatorIndex} {old new : Validator}
    (carried : PayloadCarried scoreBound first budget state)
    (found : getValidator state index = .ok old) (set : state.setValidator index new = .ok after)
    (effective : new.effectiveBalance = old.effectiveBalance)
    (cap : old.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork old →
      new.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork new) :
    PayloadCarried scoreBound first budget after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read := getValidator_eq_ok_iff.mp found
  have listed : state.validators.data.toList[index.toNat]? = some old := by
    rw [Array.getElem?_toList]
    exact read
  -- The stake term at the position keeps its effective balance and its balance.
  have stake : stakeSum (state.putValidator index.toNat inside new) ≤ stakeSum state := by
    unfold stakeSum
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.toList_set]
    refine sum_zipWith_set_left_le _ _ _ _ _ fun b inBounds => ?_
    have same : state.validators.data.toList[index.toNat] = old :=
      Option.some.inj ((List.getElem?_eq_getElem inBounds).symm.trans listed)
    rw [same, effective]
  have capped : ∀ validator ∈ (state.putValidator index.toNat inside new).validators.data,
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator := by
    intro validator member
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
    rcases Array.mem_or_eq_of_mem_set member with member | rfl
    · exact carried.holds.capped validator member
    · exact cap (carried.holds.capped old (Array.mem_of_getElem? read))
  have size : (state.putValidator index.toNat inside new).validators.data.size =
      state.validators.data.size := by
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.size_set]
  refine ⟨withinBudget_of carried.holds (Nat.le_refl _) size rfl capped
    (Nat.le_trans (Nat.add_le_add_right stake _) carried.holds.funded) rfl rfl rfl
    (fun electra => (carried.holds.carried electra).2), ?_, size.trans carried.size,
    carried.payments⟩
  intro altair
  rw [size]
  exact carried.flags altair

/-- A deposit request queues at most its amount, so the carried facts hold with that much more. -/
private theorem PayloadCarried.depositRequest {scoreBound budget : Nat}
    {first state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : DepositRequest} (carried : PayloadCarried scoreBound first budget state)
    (computed : processDepositRequest state electra request = .ok after) :
    PayloadCarried scoreBound first (budget + request.amount.toNat) after := by
  obtain ⟨added, -, -, start, records, pending, rfl⟩ := processDepositRequest_ok computed
  -- The request appends its deposit, or a mismatched preregistration drops it.
  have queued : pendingDepositSum { state with
      depositRequestsStartIndex := start
      validatorPreregistrations := records
      pendingDeposits := pending } ≤ pendingDepositSum state + request.amount.toNat := by
    rcases added with pushed | ⟨-, same⟩
    · rw [pendingDepositSum_of_push electra pushed]
    · have unchanged : pendingDepositSum { state with
          depositRequestsStartIndex := start
          validatorPreregistrations := records
          pendingDeposits := pending } = pendingDepositSum state := by
        unfold pendingDepositSum
        simp only at same
        rw [same]
      omega
  have funded := carried.holds.funded
  have stake : stakeSum { state with
      depositRequestsStartIndex := start
      validatorPreregistrations := records
      pendingDeposits := pending } = stakeSum state := rfl
  exact ⟨withinBudget_of carried.holds (Nat.le_add_right _ _) rfl rfl carried.holds.capped
    (by omega) rfl rfl rfl
    (fun electra => Nat.le_trans (carried.holds.carried electra).2 (Nat.le_add_right _ _)),
    carried.flags, carried.size, carried.payments⟩

/-- From Gloas an exit keeps the carried facts. -/
private theorem PayloadCarried.exit {scoreBound budget : Nat}
    {first state after : BeaconState preset fork} {index : ValidatorIndex}
    (gloas : .glamsterdam ≤ fork) (room : ChurnRoom (preset := preset) (config := config) budget)
    (carried : PayloadCarried scoreBound first budget state)
    (computed : initiateValidatorExit config state index = .ok after) :
    PayloadCarried scoreBound first budget after := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨old, found, ⟨-, rfl⟩ | ⟨-, queued, exitEpoch, withdrawable, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact carried
  -- The PQ registration goes, the exit churn is spent, then the exit epochs are set.
  · have removed : PayloadCarried scoreBound first budget
        (removeValidatorPqRegistration state index) :=
      carried.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have churned : computeExitEpochAndUpdateChurn config (removeValidatorPqRegistration state index)
        electra old.effectiveBalance = .ok (queued, exitEpoch) := by
      unfold exitQueue at queue
      rw [dite_eq_left electra] at queue
      exact queue
    have found' : getValidator queued index = .ok old := by
      rw [getValidator_of_validators_eq (exitQueue_validators_removed queue).1 index]
      exact found
    exact (removed.exitChurn gloas room churned).setValidator found' set rfl fun capped => capped

/-- From Gloas a partial withdrawal request keeps the carried facts. -/
private theorem PayloadCarried.partialWithdrawal {scoreBound budget : Nat}
    {first state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (gloas : .glamsterdam ≤ fork) (room : ChurnRoom (preset := preset) (config := config) budget)
    (carried : PayloadCarried scoreBound first budget state)
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    PayloadCarried scoreBound first budget after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure,
    Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  -- The exit churn is spent, then the withdrawal joins its queue.
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, spent, _, _, _, _, rfl⟩ := computed
    exact (carried.exitChurn gloas room spent).of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · cases computed
    exact carried

/-- Queueing the excess balance of a validator keeps the carried facts.

The effective balance of the validator must be at most the activation balance.

So the balance that leaves the stake joins the pending deposits. -/
private theorem PayloadCarried.queueExcess {scoreBound budget : Nat}
    {first state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} (carried : PayloadCarried scoreBound first budget state)
    (low : ∀ validator, getValidator state index = .ok validator →
      validator.effectiveBalance.toNat ≤ preset.MIN_ACTIVATION_BALANCE.toNat)
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    PayloadCarried scoreBound first budget after := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps computed
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  · simp only [QueueExcessActiveBalanceRun.result, above, ↓reduceIte]
    obtain ⟨inside, lowered⟩ := setBalance_ok (run.loweredOk above)
    have pushed := appendWithinLimit_data (run.pendingOk above)
    have found := getValidator_eq_ok_iff.mp (run.validatorOk above)
    have effLe := low run.validator (run.validatorOk above)
    have balanceAt := getBalance_eq_ok_iff.mp run.balanceOk
    have aboveNat := UInt64.lt_iff_toNat_lt.mp above
    have excess : (run.balance - preset.MIN_ACTIVATION_BALANCE).toNat =
        run.balance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)
    have inValidators : index.toNat < state.validators.data.toList.length := by
      simpa using (Array.getElem?_eq_some_iff.mp found).1
    have inBalances : index.toNat < state.balances.data.toList.length := by simpa using inside
    have validatorAt : state.validators.data.toList[index.toNat] = run.validator := by
      have := (Array.getElem?_eq_some_iff.mp found).2
      simpa using this
    have balanceAt' : state.balances.data.toList[index.toNat] = run.balance := by
      have := (Array.getElem?_eq_some_iff.mp balanceAt).2
      simpa using this
    -- The stake term at the position falls from the balance to the activation balance.
    have stake : stakeSum run.lowered +
        (run.balance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) = stakeSum state := by
      have step := sum_zipWith_set_right (fun (validator : Validator) (balance : Gwei) =>
        max validator.effectiveBalance.toNat balance.toNat) preset.MIN_ACTIVATION_BALANCE
        state.validators.data.toList state.balances.data.toList index.toNat inValidators
        inBalances
      rw [validatorAt, balanceAt'] at step
      unfold stakeSum
      rw [lowered]
      simp only [BeaconState.putBalance, Array.toList_set]
      have one : max run.validator.effectiveBalance.toNat run.balance.toNat =
          run.balance.toNat := by omega
      have two : max run.validator.effectiveBalance.toNat preset.MIN_ACTIVATION_BALANCE.toNat =
          preset.MIN_ACTIVATION_BALANCE.toNat := by omega
      rw [one, two] at step
      omega
    -- The excess joins the pending deposits.
    have queued : pendingDepositSum { run.lowered with pendingDeposits := fun _ => run.pending } =
        pendingDepositSum state + (run.balance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by
      have pushed' := pendingDepositSum_of_push (s := state)
        (t := { run.lowered with pendingDeposits := fun _ => run.pending }) electra pushed
      rw [pushed', excess]
    have sizes : run.lowered.validators = state.validators ∧
        run.lowered.balances.data.size = state.balances.data.size := by
      rw [lowered]
      exact ⟨rfl, by simp [BeaconState.putBalance]⟩
    have funded := carried.holds.funded
    have stake' : stakeSum { run.lowered with pendingDeposits := fun _ => run.pending } =
        stakeSum run.lowered := rfl
    have frame : run.lowered.slashings = state.slashings ∧
        run.lowered.inactivityScores = state.inactivityScores ∧
        run.lowered.depositBalanceToConsume = state.depositBalanceToConsume ∧
        run.lowered.exitBalanceToConsume = state.exitBalanceToConsume ∧
        run.lowered.previousEpochParticipation = state.previousEpochParticipation ∧
        run.lowered.currentEpochParticipation = state.currentEpochParticipation ∧
        run.lowered.builderPendingPayments = state.builderPendingPayments := by
      rw [lowered]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨slashings, scores, depositCarry, exitCarry, previous, current, payments⟩ := frame
    refine ⟨withinBudget_of carried.holds (Nat.le_refl _) (by rw [sizes.1]) sizes.2
      (by intro validator member; rw [sizes.1] at member; exact carried.holds.capped _ member)
      (by rw [stake', queued]; omega) slashings scores depositCarry
      (fun electra => by rw [exitCarry]; exact (carried.holds.carried electra).2), ?_,
      by rw [sizes.1]; exact carried.size,
      fun gloas => by rw [payments]; exact carried.payments gloas⟩
    intro altair
    show ((run.lowered.previousEpochParticipation altair).data.size =
        run.lowered.validators.data.size ∧ _)
    rw [previous, current, sizes.1]
    exact carried.flags altair
  · simp only [QueueExcessActiveBalanceRun.result, above, ↓reduceIte]
    exact carried

/-- A switch to compounding credentials keeps the carried facts.

Its validator has credentials of prefix `0x01`.

So its effective balance is at most the activation balance. -/
private theorem PayloadCarried.switch {scoreBound budget : Nat}
    {first state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} {index : ValidatorIndex} {validator : Validator}
    (caps : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (carried : PayloadCarried scoreBound first budget state)
    (accepted : SwitchAccepted state request index validator)
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    PayloadCarried scoreBound first budget after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  have same : run.validator = validator := by
    have := getValidator_eq_ok_iff.mp run.validatorOk
    rw [accepted.found] at this
    exact (Option.some.inj this).symm
  -- Credentials of prefix `0x01` are not compounding.
  have eth1 : hasEth1WithdrawalCredential run.validator = true := by
    have valid := accepted.valid
    unfold isValidSwitchToCompoundingRequest at valid
    simp only [Bool.and_eq_true] at valid
    rw [same]
    exact valid.1.1.2
  have notCompounding : hasCompoundingWithdrawalCredential run.validator = false := by
    unfold hasEth1WithdrawalCredential at eth1
    unfold hasCompoundingWithdrawalCredential isCompoundingWithdrawalCredential
    rw [beq_iff_eq] at eth1
    rw [eth1]
    decide
  have capOld := carried.holds.capped run.validator
    (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp run.validatorOk))
  have low : run.validator.effectiveBalance ≤ preset.MIN_ACTIVATION_BALANCE := by
    unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance at capOld
    rw [ite_eq_left electra, notCompounding] at capOld
    simpa using capOld
  -- The new credentials allow at least the activation balance.
  have switched := carried.setValidator run.validatorOk run.switchedOk rfl fun _ => by
    show run.validator.effectiveBalance ≤ _
    unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
    rw [ite_eq_left electra]
    split
    · exact UInt64.le_trans low caps
    · exact low
  refine switched.queueExcess (fun other found => ?_) run.queuedOk
  obtain ⟨inside, written⟩ := setValidator_ok run.switchedOk
  have read := getValidator_eq_ok_iff.mp found
  rw [written] at read
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set_self inside] at read
  rw [← Option.some.inj read]
  exact UInt64.le_iff_toNat_le.mp low

/-- From Gloas a consolidation request keeps the carried facts. -/
private theorem PayloadCarried.consolidationRequest {scoreBound budget : Nat}
    {first state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (caps : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    (carried : PayloadCarried scoreBound first budget state)
    (computed : processConsolidationRequest config state electra request = .ok after) :
    PayloadCarried scoreBound first budget after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, accepted, switched⟩ | ⟨source, record, _, _, accepted, queued⟩
  · exact carried
  · exact carried.switch caps accepted switched
  -- The consolidation churn is not read, the source gets its epochs, and the queue grows.
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have churned : PayloadCarried scoreBound first budget run.churn.result.1 :=
      carried.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have found : getValidator run.churn.result.1 source = .ok record :=
      getValidator_eq_ok_iff.mpr accepted.sourceAt
    exact (churned.setValidator found run.writtenOk rfl fun capped => capped).of_eq
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- From Gloas a withdrawal request keeps the carried facts. -/
private theorem PayloadCarried.withdrawalRequest {scoreBound budget : Nat}
    {first state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : WithdrawalRequest} (gloas : .glamsterdam ≤ fork)
    (room : ChurnRoom (preset := preset) (config := config) budget)
    (carried : PayloadCarried scoreBound first budget state)
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    PayloadCarried scoreBound first budget after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, -, exited⟩ | ⟨_, _, _, -, withdrawn⟩
  · exact carried
  · exact carried.exit gloas room exited
  · exact carried.partialWithdrawal gloas room withdrawn

/-- From PQ a voluntary exit request keeps the carried facts. -/
private theorem PayloadCarried.voluntaryExitRequest {scoreBound budget : Nat}
    {first state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest} (room : ChurnRoom (preset := preset) (config := config) budget)
    (carried : PayloadCarried scoreBound first budget state)
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    PayloadCarried scoreBound first budget after := by
  rcases voluntaryExitRequest_cases computed with rfl | ⟨_, _, -, exited⟩
  · exact carried
  · exact carried.exit (Nat.le_trans (by decide) pq) room exited

/-- Settling the payment of the builder of the parent gives no pending payment more weight. -/
theorem settleParentPayment_weight_le {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} (computed : settleParentPayment state gloas = .ok after)
    (index : Nat) (inRange : index < 2 * preset.SLOTS_PER_EPOCH.toNat) :
    (after.builderPendingPayments gloas)[index].weight.toNat ≤
      (state.builderPendingPayments gloas)[index].weight.toNat := by
  by_cases other : (parentPaymentPosition state).map UInt64.toNat ≠ some index
  · rw [settleParentPayment_payments computed index inRange other]
  -- The settled payment becomes the payment of no bid, of weight 0.
  · have same := Classical.not_not.mp other
    cases position : parentPaymentPosition state with
    | none =>
      rw [position] at same
      cases same
    | some settled =>
      rw [position] at same
      simp only [Option.map_some, Option.some.injEq] at same
      subst same
      unfold settleParentPayment at computed
      rw [position] at computed
      obtain ⟨inside, payments, _⟩ := settleBuilderPayment_spec (liftAccessor_ok.mp computed)
      simp only [payments, Serialization.Ssz.RootedVector.getElem_set_self]
      exact Nat.zero_le _

private theorem PayloadCarried.settle {scoreBound budget : Nat}
    {first state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    (carried : PayloadCarried scoreBound first budget state)
    (computed : settleParentPayment state gloas = .ok after) :
    PayloadCarried scoreBound first budget after := by
  have shape := settleParentPayment_eq computed
  have weights := settleParentPayment_weight_le computed
  rw [shape] at weights ⊢
  exact ⟨withinBudget_of carried.holds (Nat.le_refl _) rfl rfl carried.holds.capped
    carried.holds.funded rfl rfl rfl (fun electra => (carried.holds.carried electra).2),
    carried.flags, carried.size, fun _ position inside =>
      Nat.le_trans (weights position inside) (carried.payments gloas position inside)⟩

/-- Deposit requests in turn keep the carried facts, with the budget raised by their amounts. -/
private theorem PayloadCarried.deposits {scoreBound : Nat} {first : BeaconState preset fork}
    {electra : .pectra ≤ fork} :
    ∀ (requests : List DepositRequest) (budget : Nat) (state after : BeaconState preset fork),
      PayloadCarried scoreBound first budget state →
      requests.foldlM (processDepositRequest · electra ·) state = .ok after →
      PayloadCarried scoreBound first (budget + (requests.map (·.amount.toNat)).sum) after
  | [], budget, state, after, carried, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simpa using carried
  | request :: rest, budget, state, after, carried, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, step, folded⟩ := computed
    have := PayloadCarried.deposits rest _ middle after (carried.depositRequest step) folded
    simp only [List.map_cons, List.sum_cons]
    rwa [Nat.add_assoc] at this

/-- From Gloas a full parent payload keeps the budget bounds that the attestation steps read.

The budget rises by the amounts of the deposits of the block.

It also keeps the sizes of the flags and of the registry, and no pending payment gains weight. -/
theorem processParentExecutionPayload_withinBudget {checks : SignatureChecks}
    {scoreBound budget : Nat} {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    -- The switches to compounding credentials need the activation balance within the largest one.
    (caps : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The raised budget fits in 64 bits.
    (fits : budget + blockDepositAmount body < 2 ^ 64)
    -- The exit churn needs the least churn and one increment within the budget.
    (minChurn : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget)
    (holds : WithinBudget budget scoreBound state) (participation : ParticipationMatches state)
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    WithinBudget (budget + blockDepositAmount body) scoreBound after ∧
      ParticipationMatches after ∧
      after.validators.data.size = state.validators.data.size ∧
      ∀ (position : Nat) (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat),
        (after.builderPendingPayments gloas)[position].weight.toNat ≤
          (state.builderPendingPayments gloas)[position].weight.toNat := by
  -- The amounts of the parent's deposit requests are part of those of the block.
  have parentLe : ((body.parentExecutionRequests gloas).deposits.data.toList.map
      (·.amount.toNat)).sum ≤ blockDepositAmount body := by
    unfold blockDepositAmount
    rw [dite_eq_left gloas]
    exact Nat.le_add_left _ _
  have room : ChurnRoom (preset := preset) (config := config)
      (budget + ((body.parentExecutionRequests gloas).deposits.data.toList.map
        (·.amount.toNat)).sum) :=
    ⟨by omega, Nat.le_trans minChurn (Nat.le_add_right _ _),
      Nat.le_trans incrementLe (Nat.le_add_right _ _)⟩
  have start : PayloadCarried scoreBound state budget state :=
    ⟨holds, participation, rfl, fun _ _ _ => Nat.le_refl _⟩
  -- Each step of the payload keeps the carried facts, and the deposits raise the budget.
  have carried : PayloadCarried scoreBound state (budget +
      ((body.parentExecutionRequests gloas).deposits.data.toList.map (·.amount.toNat)).sum)
      after := by
    rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
      ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations,
        validatorRecords, builderRecords, _, _, settledOk, depositsOk, withdrawalsOk,
        consolidationsOk, buildersOk, exitsOk, -, -, requestedOk, -, rfl⟩
    · exact start.mono (Nat.le_add_right _ _)
    have deposited := PayloadCarried.deposits _ _ _ _ (start.settle settledOk) depositsOk
    have withdrawn := foldlM_ok_invariant (PayloadCarried scoreBound state _)
      (fun _ _ _ held ok => held.withdrawalRequest gloas room ok) deposited withdrawalsOk
    have consolidated := foldlM_ok_invariant (PayloadCarried scoreBound state _)
      (fun _ _ _ held ok => held.consolidationRequest caps ok) withdrawn consolidationsOk
    have built := foldlM_ok_invariant (PayloadCarried scoreBound state _)
      (fun _ _ _ held ok => by
        obtain ⟨_, _, rfl⟩ := processBuilderDepositRequest_eq ok
        exact held.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) consolidated buildersOk
    have builderExited := foldlM_ok_invariant (PayloadCarried scoreBound state _)
      (fun _ _ _ held ok => by
        obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
        exact held.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) built exitsOk
    -- The PQ registrations and the preregistrations write only their own records.
    have recorded : PayloadCarried scoreBound state _ { exited with
        validatorPqRegistrations := validatorRegistrations
        builderPqRegistrations := builderRegistrations
        validatorPreregistrations := validatorRecords
        builderPreregistrations := builderRecords } :=
      builderExited.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have requested := processParentVoluntaryExits_rel
      (fun a b => PayloadCarried scoreBound state _ a → PayloadCarried scoreBound state _ b)
      (fun _ => id) (fun one two => two ∘ one)
      (fun ok held => held.voluntaryExitRequest room ok) requestedOk recorded
    exact requested.of_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have raised := carried.mono (Nat.add_le_add_left parentLe budget)
  exact ⟨raised.holds, raised.flags, raised.size, raised.payments gloas⟩

end EthLib.Consensus
