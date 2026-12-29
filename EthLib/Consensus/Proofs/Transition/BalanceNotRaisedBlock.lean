module

public import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.BlockRewards
import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Proofs: a block raises no balance of a validator it does not credit

A block credits a balance in a few ways:

- Its proposer earns the rewards of the attestations, of the slashings and of the sync aggregate.
- Each member of the sync committee that signs earns a reward.
- Before Electra, a deposit adds its amount to the validator with its key.

Every other step of a block lowers a balance or keeps it, at every fork.

So the balance of a validator that is not the proposer does not rise in the block.

From Altair to Heze this also needs the validator to sign no sync aggregate.

Before Heze it also needs no deposit of the block to carry its key.

A block also keeps the inactivity score at each position of the registry before it.

A new validator takes a position at the end of the registry, so no earlier score moves.

The bounds on an inactivity leak assume that a balance does not rise between two epochs.

The proposer is read at several steps of the block, and each read gives the same validator.

That holds when the mixes span more than the seed lookahead plus two epochs.

This holds on mainnet and on the minimal preset.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-! ## Balances that fall, rise or stay -/

/-- The balance at a position stays, and does not rise, from one state to another.

Unlike the shared relation of a balance not raised, the position must keep a balance. -/
def BalanceDown (index : Nat) (state after : BeaconState preset fork) : Prop :=
  ∀ earlier, state.balances.data[index]? = some earlier →
    ∃ later, after.balances.data[index]? = some later ∧ later ≤ earlier

/-- The balance at a position stays, and does not fall, from one state to another. -/
def BalanceRises (index : Nat) (state after : BeaconState preset fork) : Prop :=
  ∀ earlier, state.balances.data[index]? = some earlier →
    ∃ later, after.balances.data[index]? = some later ∧ earlier ≤ later

/-- The balance at a position stays the same from one state to another. -/
def BalanceStays (index : Nat) (state after : BeaconState preset fork) : Prop :=
  ∀ earlier, state.balances.data[index]? = some earlier →
    after.balances.data[index]? = some earlier

/-- A state keeps each of its balances. -/
private theorem BalanceDown.refl (index : Nat) (state : BeaconState preset fork) :
    BalanceDown index state state :=
  fun earlier found => ⟨earlier, found, UInt64.le_refl _⟩

/-- Two steps that keep a balance from rising keep it from rising. -/
private theorem BalanceDown.trans {index : Nat} {first second third : BeaconState preset fork}
    (one : BalanceDown index first second) (two : BalanceDown index second third) :
    BalanceDown index first third := by
  intro earlier found
  obtain ⟨middle, atMiddle, low⟩ := one earlier found
  obtain ⟨later, atLater, lower⟩ := two middle atMiddle
  exact ⟨later, atLater, UInt64.le_trans lower low⟩

/-- A step that keeps the balances keeps the balance at each position. -/
private theorem BalanceDown.of_balances {index : Nat} (same : after.balances = state.balances) :
    BalanceDown index state after := by
  intro earlier found
  exact ⟨earlier, by rw [same]; exact found, UInt64.le_refl _⟩

/-- A fold of steps that each keep a balance from rising keeps it. -/
private theorem BalanceDown.foldlM {index : Nat} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (each : ∀ s x t, step s x = .ok t → BalanceDown index s t) {items : List α}
    (computed : items.foldlM step state = .ok after) : BalanceDown index state after :=
  foldlM_ok_rel (BalanceDown index) (BalanceDown.refl index) BalanceDown.trans each computed

/-- Lowering a balance keeps every balance from rising. -/
private theorem down_decreaseBalance {position : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state position delta = .ok after) (index : Nat) :
    BalanceDown index state after := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp computed
  intro earlier found
  simp only [BeaconState.putBalance, Array.getElem?_set]
  split
  · rename_i same
    subst same
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
    subst found
    refine ⟨_, rfl, ?_⟩
    rw [Uint64.saturatingSub]
    split
    · exact UInt64.sub_le (UInt64.le_of_lt ‹_›)
    · exact UInt64.zero_le
  · exact ⟨earlier, found, UInt64.le_refl _⟩

/-- Raising the balance at another position keeps the balance at this one. -/
private theorem down_increaseBalance {position : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state position delta = .ok after) {index : Nat}
    (other : position.toNat ≠ index) : BalanceDown index state after := by
  obtain ⟨inside, -, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  intro earlier found
  simp only [BeaconState.putBalance, Array.getElem?_set, other, ↓reduceIte]
  exact ⟨earlier, found, UInt64.le_refl _⟩


/-- Setting a balance to at most its old value keeps every balance from rising. -/
private theorem down_setBalance {position : ValidatorIndex} {balance : Gwei}
    (set : state.setBalance position balance = .ok after)
    (low : ∀ old, state.balances.data[position.toNat]? = some old → balance ≤ old)
    (index : Nat) : BalanceDown index state after := by
  obtain ⟨inside, rfl⟩ := setBalance_ok set
  intro earlier found
  simp only [BeaconState.putBalance, Array.getElem?_set]
  split
  · rename_i same
    subst same
    exact ⟨balance, by simp, low earlier found⟩
  · exact ⟨earlier, found, UInt64.le_refl _⟩

/-- A write to a validator keeps the balances. -/
private theorem down_setValidator {position : ValidatorIndex} {validator : Validator}
    (set : state.setValidator position validator = .ok after) (index : Nat) :
    BalanceDown index state after := by
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact BalanceDown.of_balances rfl

/-- An exit keeps the balances. -/
private theorem down_initiateValidatorExit {position : ValidatorIndex}
    (computed : initiateValidatorExit config state position = .ok after) (index : Nat) :
    BalanceDown index state after := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact BalanceDown.refl _ _
  · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    exact (BalanceDown.of_balances rfl).trans (down_setValidator set index)

/-- A partial withdrawal request keeps the balances. -/
private theorem down_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {position : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra position validator amount owed =
      .ok after) (index : Nat) :
    BalanceDown index state after := by
  rcases requestPartialWithdrawal_steps computed with rfl | ⟨_, _, _, _, _, churned, -, -, rfl⟩
  · exact BalanceDown.refl _ _
  · exact BalanceDown.of_balances (computeExitEpochAndUpdateChurn_earliest churned).2.2

/-- A withdrawal request keeps every balance from rising. -/
private theorem down_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) (index : Nat) :
    BalanceDown index state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact BalanceDown.refl _ _
  · exact down_initiateValidatorExit exited index
  · exact down_requestPartialWithdrawal withdrawn index

private theorem down_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) (index : Nat) :
    BalanceDown index state after := by
  rcases voluntaryExitRequest_cases computed with rfl | ⟨_, _, _, exited⟩
  · exact BalanceDown.refl _ _
  · exact down_initiateValidatorExit exited index

/-- A switch to compounding credentials keeps every balance from rising. -/
private theorem down_switchToCompoundingValidator {electra : .pectra ≤ fork}
    {position : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra position = .ok after) (index : Nat) :
    BalanceDown index state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  refine (down_setValidator run.switchedOk index).trans ?_
  obtain ⟨queue, queued⟩ := queueExcessActiveBalance_steps run.queuedOk
  rw [SwitchToCompoundingValidatorRun.result, queued]
  -- The queueing never raises the balance at its index, and keeps the others.
  intro earlier found
  rw [queue.getElem?_balances_result]
  split
  · rename_i same
    subst same
    rw [getBalance_eq_ok_iff.mp queue.balanceOk, Option.some.injEq] at found
    subst found
    rw [UInt64.min_def]
    split
    · exact ⟨_, rfl, UInt64.le_refl _⟩
    · rename_i above
      exact ⟨_, rfl, UInt64.le_of_lt (UInt64.not_le.mp above)⟩
  · exact ⟨earlier, found, UInt64.le_refl _⟩

/-- A queued consolidation keeps the balances. -/
private theorem down_queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    (index : Nat) : BalanceDown index state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  exact (down_setValidator run.writtenOk index).trans (BalanceDown.of_balances rfl)

/-- A consolidation request keeps every balance from rising. -/
private theorem down_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after)
    (index : Nat) : BalanceDown index state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · exact BalanceDown.refl _ _
  · exact down_switchToCompoundingValidator switched index
  · exact down_queueConsolidation queued index

/-- A deposit request keeps the balances. -/
private theorem down_processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) (index : Nat) :
    BalanceDown index state after :=
  BalanceDown.of_balances (balances_processDepositRequest computed)

/-- The withdrawals lower balances, and from Gloas those of builders. -/
private theorem down_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) (index : Nat) :
    BalanceDown index state after := by
  have applied {s t : BeaconState preset fork} {expected : ExpectedWithdrawals}
      (ok : applyExpectedWithdrawals s capella expected = .ok t) : BalanceDown index s t := by
    obtain ⟨mid, midOk, balances, -⟩ := applyExpectedWithdrawals_balances ok
    refine BalanceDown.trans ?_ (BalanceDown.of_balances balances)
    unfold applyWithdrawals at midOk
    rw [← Array.foldlM_toList] at midOk
    refine BalanceDown.foldlM (fun u withdrawal v step => ?_) midOk
    obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases step
    · exact BalanceDown.of_balances rfl
    · exact down_decreaseBalance lowered index
  exact processWithdrawals_of (BalanceDown index) (BalanceDown.refl _ _) (fun _ => applied)
    computed

/-! ## Fields that a block keeps -/

/-- The registry does not shrink, and each of its earlier positions keeps its inactivity score. -/
def BlockScored (state after : BeaconState preset fork) : Prop :=
  state.validators.data.size ≤ after.validators.data.size ∧
    ∀ i < state.validators.data.size, ScoreKept i state after

/-- A state keeps its own registry and scores. -/
private theorem BlockScored.refl (state : BeaconState preset fork) : BlockScored state state :=
  ⟨Nat.le_refl _, fun i _ => ScoreKept.refl i state⟩

/-- Two steps that keep the scores of the registry keep them. -/
private theorem BlockScored.trans {first second third : BeaconState preset fork}
    (one : BlockScored first second) (two : BlockScored second third) : BlockScored first third :=
  ⟨Nat.le_trans one.1 two.1,
    fun i below => (one.2 i below).trans (two.2 i (Nat.lt_of_lt_of_le below one.1))⟩

/-- A step that keeps the registry and the scores keeps the scores of the registry. -/
private theorem BlockScored.of_eq (validators : after.validators = state.validators)
    (scores : after.inactivityScores = state.inactivityScores) : BlockScored state after :=
  ⟨Nat.le_of_eq (by rw [validators]), fun i _ => ScoreKept.of_scores scores i⟩

/-- A step keeps the slot, the proposer lookahead, the current sync committee and the mixes.

The registry does not shrink, and each of its earlier positions keeps its inactivity score. -/
def BlockFixed (state after : BeaconState preset fork) : Prop :=
  after.slot = state.slot ∧ after.proposerLookahead = state.proposerLookahead ∧
    after.currentSyncCommittee = state.currentSyncCommittee ∧
    after.randaoMixes = state.randaoMixes ∧ BlockScored state after

/-- A step keeps the fields if it keeps each, keeps the scores and does not shrink the registry. -/
private theorem BlockFixed.of_eq
    -- The slot stays.
    (slot : after.slot = state.slot := by rfl)
    -- The proposer lookahead stays.
    (proposerLookahead : after.proposerLookahead = state.proposerLookahead := by rfl)
    -- The current sync committee stays.
    (currentSyncCommittee : after.currentSyncCommittee = state.currentSyncCommittee := by rfl)
    -- The RANDAO mixes stay.
    (randaoMixes : after.randaoMixes = state.randaoMixes := by rfl)
    -- The registry does not shrink.
    (grows : state.validators.data.size ≤ after.validators.data.size := by
      exact Nat.le_refl _)
    -- The inactivity scores stay.
    (scores : after.inactivityScores = state.inactivityScores := by rfl) :
    -- The step keeps the fields, and each earlier position keeps its score.
    BlockFixed state after :=
  ⟨slot, proposerLookahead, currentSyncCommittee, randaoMixes, grows,
    fun i _ => ScoreKept.of_scores scores i⟩

/-- A state keeps its own fields. -/
theorem BlockFixed.refl (state : BeaconState preset fork) : BlockFixed state state :=
  BlockFixed.of_eq

/-- Two steps that keep the fields keep them. -/
private theorem BlockFixed.trans {first second third : BeaconState preset fork}
    (one : BlockFixed first second) (two : BlockFixed second third) : BlockFixed first third :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    two.2.2.2.1.trans one.2.2.2.1, one.2.2.2.2.trans two.2.2.2.2⟩

/-- A fold of steps that keep the fields keeps them. -/
private theorem BlockFixed.foldlM {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (each : ∀ s x t, step s x = .ok t → BlockFixed s t) {items : List α}
    (computed : items.foldlM step state = .ok after) : BlockFixed state after :=
  foldlM_ok_rel BlockFixed BlockFixed.refl BlockFixed.trans each computed

/-- A step writes a score only as a zero: each score after it was there before, or is zero. -/
private def ScoreZero (state after : BeaconState preset fork) : Prop :=
  ∀ altair : .altair ≤ fork, ∀ (i : Nat) (v : UInt64),
    (after.inactivityScores altair).data[i]? = some v →
      (state.inactivityScores altair).data[i]? = some v ∨ v = 0

/-- A state writes no score. -/
private theorem ScoreZero.refl (state : BeaconState preset fork) : ScoreZero state state :=
  fun _ _ _ found => .inl found

/-- Two steps that write scores only as zeros write them only as zeros. -/
private theorem ScoreZero.trans {first second third : BeaconState preset fork}
    (one : ScoreZero first second) (two : ScoreZero second third) : ScoreZero first third :=
  fun altair i v found =>
    (two altair i v found).elim (one altair i v) .inr

/-- A step that keeps the scores writes only zeros. -/
private theorem ScoreZero.of_scores (same : after.inactivityScores = state.inactivityScores) :
    ScoreZero state after := fun altair _ _ found => .inl (by rw [← same]; exact found)

/-- A step keeps the fields, and writes a score only as a zero. -/
private def FixedZ (state after : BeaconState preset fork) : Prop :=
  BlockFixed state after ∧ ScoreZero state after

/-- A step keeps the fields when it keeps each of them and the scores. -/
private theorem FixedZ.of_eq
    -- The slot stays.
    (slot : after.slot = state.slot := by rfl)
    -- The proposer lookahead stays.
    (proposerLookahead : after.proposerLookahead = state.proposerLookahead := by rfl)
    -- The current sync committee stays.
    (currentSyncCommittee : after.currentSyncCommittee = state.currentSyncCommittee := by rfl)
    -- The RANDAO mixes stay.
    (randaoMixes : after.randaoMixes = state.randaoMixes := by rfl)
    -- The registry does not shrink.
    (grows : state.validators.data.size ≤ after.validators.data.size := by
      exact Nat.le_refl _)
    -- The inactivity scores stay.
    (scores : after.inactivityScores = state.inactivityScores := by rfl) :
    -- The step keeps the fields, and writes a score only as a zero.
    FixedZ state after :=
  ⟨BlockFixed.of_eq slot proposerLookahead currentSyncCommittee randaoMixes grows scores,
    ScoreZero.of_scores scores⟩

/-- A state keeps its own fields. -/
private theorem FixedZ.refl (state : BeaconState preset fork) : FixedZ state state :=
  ⟨BlockFixed.refl state, ScoreZero.refl state⟩

/-- Two steps that keep the fields keep them. -/
private theorem FixedZ.trans {first second third : BeaconState preset fork}
    (one : FixedZ first second) (two : FixedZ second third) : FixedZ first third :=
  ⟨BlockFixed.trans one.1 two.1, one.2.trans two.2⟩

/-- A fold of steps that keep the fields keeps them. -/
private theorem FixedZ.foldlM {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (each : ∀ s x t, step s x = .ok t → FixedZ s t) {items : List α}
    (computed : items.foldlM step state = .ok after) : FixedZ state after :=
  foldlM_ok_rel FixedZ FixedZ.refl FixedZ.trans each computed

/-- A write to a validator keeps the fields. -/
private theorem fixed_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) : FixedZ state after := by
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact FixedZ.of_eq (grows := by simp [BeaconState.putValidator])

/-- A write to a balance keeps the fields. -/
private theorem fixed_setBalance {index : ValidatorIndex} {balance : Gwei}
    (set : state.setBalance index balance = .ok after) : FixedZ state after := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact FixedZ.of_eq

/-- Raising a balance keeps the fields. -/
private theorem fixed_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : FixedZ state after := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  exact fixed_setBalance set

/-- Lowering a balance keeps the fields. -/
private theorem fixed_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : FixedZ state after := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  exact fixed_setBalance set

/-- An exit keeps the fields. -/
private theorem fixed_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : FixedZ state after := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact FixedZ.refl _
  · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    refine FixedZ.trans ?_ (fixed_setValidator set)
    exact FixedZ.of_eq

/-- A slashing keeps the fields. -/
private theorem fixed_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    FixedZ state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have cancelled : FixedZ run.whistleblowerPaid after := by
    rw [done, run.result_writes]
    exact FixedZ.of_eq
  refine (fixed_initiateValidatorExit run.exitedOk).trans <|
    ((fixed_setValidator run.markedOk).trans ?_).trans <|
    (fixed_decreaseBalance run.loweredOk).trans <|
    (fixed_increaseBalance run.raisedOk).trans <|
    (fixed_increaseBalance run.whistleblowerPaidOk).trans cancelled
  exact FixedZ.of_eq

/-- A deposit request keeps the fields. -/
private theorem fixed_processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    FixedZ state after := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok computed
  exact FixedZ.of_eq

/-- A partial withdrawal request keeps the fields. -/
private theorem fixed_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    FixedZ state after := by
  rcases requestPartialWithdrawal_steps computed with rfl | ⟨_, _, _, _, _, churned, -, -, rfl⟩
  · exact FixedZ.refl _
  · -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact FixedZ.of_eq

/-- A withdrawal request keeps the fields. -/
private theorem fixed_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    FixedZ state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact FixedZ.refl _
  · exact fixed_initiateValidatorExit exited
  · exact fixed_requestPartialWithdrawal withdrawn

private theorem fixed_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    FixedZ state after := by
  rcases voluntaryExitRequest_cases computed with rfl | ⟨_, _, _, exited⟩
  · exact FixedZ.refl _
  · exact fixed_initiateValidatorExit exited

/-- A switch to compounding credentials keeps the fields. -/
private theorem fixed_switchToCompoundingValidator {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    FixedZ state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  refine (fixed_setValidator run.switchedOk).trans ?_
  obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
  rw [SwitchToCompoundingValidatorRun.result, queued]
  exact FixedZ.of_eq

/-- A queued consolidation keeps the fields. -/
private theorem fixed_queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    FixedZ state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  refine (FixedZ.trans ?_ (fixed_setValidator run.writtenOk)).trans ?_ <;> exact FixedZ.of_eq

/-- A consolidation request keeps the fields. -/
private theorem fixed_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    FixedZ state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · exact FixedZ.refl _
  · exact fixed_switchToCompoundingValidator switched
  · exact fixed_queueConsolidation queued

/-- One step of an attester slashing keeps the fields. -/
private theorem fixed_slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (computed : slashIfSlashable config step index = .ok next) :
    FixedZ step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps computed
  exact run.result_of slashedAny (FixedZ.refl _) fun _ _ slashed => fixed_slashValidator slashed

/-- An attestation keeps the fields. -/
private theorem fixed_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    FixedZ state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    have last : FixedZ run.raised run.result := by
      rw [run.result_writes]
      exact FixedZ.of_eq
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        FixedZ state (setEpochParticipation state current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      exact FixedZ.of_eq
    exact (flags _ _).trans ((fixed_increaseBalance run.raisedOk).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    exact FixedZ.of_eq

/-- A new validator keeps the fields.

It lands at the end of the registry, so each validator before it keeps its score. -/
private theorem fixed_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    FixedZ state after := by
  have grows : state.validators.data.size ≤ after.validators.data.size := by
    rw [addValidatorToRegistry_validators_eq_push computed, Array.size_push]
    exact Nat.le_succ _
  have original := computed
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok computed
  refine ⟨⟨rfl, rfl, rfl, rfl, grows, fun i below altair => ?_⟩, fun later i v found => ?_⟩
  · show _ = _
    rw [run.scoresOk altair i, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · exact (addValidatorToRegistry_keeps later original).2.2.2 i v found

/-- A deposit keeps the fields. -/
private theorem fixed_applyDeposit {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {signature : Cryptography.Bls.BLSSignature}
    (computed : applyDeposit config checks state pubkey withdrawalCredentials amount signature =
      .ok after) :
    FixedZ state after := by
  rcases applyDeposit_cases computed with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, computed⟩
  · exact FixedZ.refl _
  · exact FixedZ.of_eq
  · exact (fixed_addValidatorToRegistry added).trans FixedZ.of_eq
  · rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
    · exact FixedZ.refl _
    · exact fixed_increaseBalance raised
    · exact fixed_addValidatorToRegistry added

/-- A deposit of a block keeps the fields. -/
private theorem fixed_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    FixedZ state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  exact FixedZ.trans (second := { state with eth1DepositIndex := fun _ => next })
    FixedZ.of_eq
    (fixed_applyDeposit applied)

/-- A voluntary exit keeps the fields. -/
private theorem fixed_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    FixedZ state after :=
  fixed_initiateValidatorExit (processVoluntaryExit_initiates computed)

/-- A change of credentials keeps the fields. -/
private theorem fixed_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    FixedZ state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  have set := run.nextOk
  exact fixed_setValidator set

/-- A step keeps what the proposer of the slot reads, and the current sync committee. -/
private def Steady (state after : BeaconState preset fork) : Prop :=
  (after.slot = state.slot ∧ after.proposerLookahead = state.proposerLookahead ∧
    after.currentSyncCommittee = state.currentSyncCommittee) ∧
    (fork < Fork.fusaka → ActiveKept (getCurrentEpoch state) state after ∧
      MixesKeptBut (getCurrentEpoch state) state after ∧ EffectiveKept state after ∧
      state.validators.data.size ≤ after.validators.data.size)

/-- A state keeps what its proposer reads. -/
private theorem Steady.refl (state : BeaconState preset fork) : Steady state state :=
  ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨ActiveKept.refl _ _, fun _ _ => rfl, EffectiveKept.refl _,
    Nat.le_refl _⟩⟩

/-- Two steps that keep what the proposer reads keep it. -/
private theorem Steady.trans {first second third : BeaconState preset fork}
    (one : Steady first second) (two : Steady second third) : Steady first third := by
  have epoch : getCurrentEpoch second = getCurrentEpoch first := by
    simp only [getCurrentEpoch, one.1.1]
  refine ⟨⟨two.1.1.trans one.1.1, two.1.2.1.trans one.1.2.1, two.1.2.2.trans one.1.2.2⟩,
    fun early => ?_⟩
  obtain ⟨active, mixes, effective, grows⟩ := one.2 early
  obtain ⟨active', mixes', effective', grows'⟩ := two.2 early
  rw [epoch] at active' mixes'
  exact ⟨active.trans active', fun other apart => (mixes' other apart).trans (mixes other apart),
    EffectiveKept.trans effective effective' grows, Nat.le_trans grows grows'⟩

/-- A step that keeps the fields, activity and effective balances is steady. -/
private theorem Steady.of_parts (fixed : BlockFixed state after) (active : ActiveStep state after)
    (effective : EffectiveKept state after)
    (grows : state.validators.data.size ≤ after.validators.data.size) : Steady state after :=
  ⟨⟨fixed.1, fixed.2.1, fixed.2.2.1⟩, fun _ => ⟨active.2.mono
    (getCurrentEpoch_le_activityFixedEpoch _), fun _ _ => by rw [fixed.2.2.2.1], effective, grows⟩⟩

/-- A step that keeps the fields and the registry is steady. -/
private theorem Steady.of_validators (fixed : BlockFixed state after)
    (validators : after.validators.data = state.validators.data) : Steady state after :=
  Steady.of_parts fixed (ActiveStep.of_validators validators fixed.1)
    (effectiveKept_data validators) (Nat.le_of_eq (by rw [validators]))

/-- A steady step keeps the proposer, when the mixes span more than the seed lookahead plus two. -/
private theorem Steady.proposer
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (steady : Steady state after) :
    getBeaconProposerIndex after = getBeaconProposerIndex state := by
  obtain ⟨⟨slot, lookahead, -⟩, early⟩ := steady
  refine getBeaconProposerIndex_congr_of_seed slot (fun _ => by rw [lookahead]) (fun before => ?_)
    (fun before => (early before).1.getActiveValidatorIndicesChecked_eq (UInt64.le_refl _))
    (fun before j inside => ?_)
  · -- The seed reads the mix one epoch beyond the seed lookahead, never that of the write.
    obtain ⟨-, mixes, -, -⟩ := early before
    refine getSeed_eq_of_mix _ fun shifted shiftedEq => mixes shifted fun same => ?_
    have same := congrArg UInt64.toNat same
    rw [UInt64.toNat_mod, UInt64.toNat_mod] at same
    exact Nat.mod_ne_of_sub_lt (low := (getCurrentEpoch state).toNat) (high := shifted.toNat)
      (length := preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) (by omega) (by omega) same
  · -- Each validator of the state keeps its effective balance.
    obtain ⟨-, -, effective, grows⟩ := early before
    have same := effective j inside
    simp only [effectiveAt, Array.getElem?_eq_getElem inside,
      Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside grows), Option.map_some,
      Option.getD_some] at same ⊢
    rw [UInt64.toNat_inj.mp same]

/-! ## The operations of a block -/

/-- A step keeps a balance from rising, keeps what the proposer reads, and keeps the keys. -/
private def Kept (index : Nat) (state after : BeaconState preset fork) : Prop :=
  BalanceDown index state after ∧ Steady state after ∧ validatorKeys state <+: validatorKeys after

/-- A state keeps its own balance, proposer and keys. -/
private theorem Kept.refl (index : Nat) (state : BeaconState preset fork) :
    Kept index state state :=
  ⟨BalanceDown.refl index state, Steady.refl state, List.prefix_refl _⟩

/-- Two steps that keep a balance, the proposer and the keys keep them. -/
private theorem Kept.trans {index : Nat} {first second third : BeaconState preset fork}
    (one : Kept index first second) (two : Kept index second third) : Kept index first third :=
  ⟨one.1.trans two.1, one.2.1.trans two.2.1, one.2.2.trans two.2.2⟩

/-- A fold keeps a relation from its start when each step does, given the relation so far. -/
private theorem Kept.foldlM {index : Nat} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    {start : BeaconState preset fork} {items : List α}
    (each : ∀ u x v, x ∈ items → Kept index start u → step u x = .ok v → Kept index u v) :
    ∀ {first last : BeaconState preset fork}, Kept index start first →
      items.foldlM step first = .ok last → Kept index start last :=
  foldlM_ok_invariant_of_mem (Kept index start)
    (fun _ _ _ member held computed => held.trans (each _ _ _ member held computed))

/-- A slashing keeps what the proposer of the slot reads. -/
private theorem steady_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    Steady state after :=
  Steady.of_parts (fixed_slashValidator computed).1 (activeStep_slashValidator computed)
    (effectiveKept_slash computed)
    (frame_slashValidator computed).registryGrows

/-- A slashing with no whistleblower raises only the balance of the proposer after it. -/
private theorem down_slashValidator {slashedIndex proposer : ValidatorIndex}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (computed : slashValidator config state slashedIndex none = .ok after)
    (read : getBeaconProposerIndex after = .ok proposer) {index : Nat}
    (other : proposer.toNat ≠ index) : BalanceDown index state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  -- The proposer read in the slashing is the one after it, since the rest keeps it.
  have cancelled : Steady run.whistleblowerPaid after := by
    rw [done, run.result_writes]
    exact Steady.of_validators BlockFixed.of_eq rfl
  have same : run.proposer = proposer := by
    rw [Steady.proposer apart cancelled,
      getBeaconProposerIndex_increaseBalance run.whistleblowerPaidOk,
      getBeaconProposerIndex_increaseBalance run.raisedOk, run.proposerOk] at read
    exact Except.ok.inj read
  subst same
  have lastOk := run.whistleblowerPaidOk
  simp only [Option.getD_none] at lastOk
  refine (down_initiateValidatorExit run.exitedOk index).trans <|
    ((down_setValidator run.markedOk index).trans (BalanceDown.of_balances rfl)).trans <|
    (down_decreaseBalance run.loweredOk index).trans <|
    (down_increaseBalance run.raisedOk other).trans <| (down_increaseBalance lastOk other).trans ?_
  rw [done, run.result_writes]
  exact BalanceDown.of_balances rfl

/-- A slashing with no whistleblower keeps a balance other than the proposer's from rising. -/
private theorem kept_slashValidator {slashedIndex proposer : ValidatorIndex}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (computed : slashValidator config state slashedIndex none = .ok after)
    (read : getBeaconProposerIndex state = .ok proposer) {index : Nat}
    (other : proposer.toNat ≠ index) : Kept index state after :=
  have steady := steady_slashValidator computed
  ⟨down_slashValidator apart computed ((Steady.proposer apart steady).trans read) other, steady,
    (frame_slashValidator computed).pubkeysPrefix⟩

/-- A proposer slashing raises no balance other than the proposer's. -/
private theorem kept_processProposerSlashing {slashing : ProposerSlashing _}
    {proposer : ValidatorIndex}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (computed : processProposerSlashing config checks state slashing = .ok after)
    (read : getBeaconProposerIndex state = .ok proposer) {index : Nat}
    (other : proposer.toNat ≠ index) : Kept index state after := by
  have slashed := slashValidator_of_processProposerSlashing computed
  exact kept_slashValidator apart slashed read other

/-- An attester slashing raises no balance other than the proposer's. -/
private theorem kept_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    {proposer : ValidatorIndex}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (computed : processAttesterSlashing config checks state slashing = .ok after)
    (read : getBeaconProposerIndex state = .ok proposer) {index : Nat}
    (other : proposer.toNat ≠ index) : Kept index state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  refine foldlM_ok_invariant (fun step => Kept index state step.1) (fun step _ next held ok => ?_)
    (show Kept index state (state, false).1 from Kept.refl index state) folded
  obtain ⟨middle, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact run.result_of slashedAny held fun _ _ slashed =>
    held.trans (kept_slashValidator apart slashed
      ((Steady.proposer apart held.2.1).trans read) other)

/-- An attestation raises no balance other than the proposer's. -/
private theorem kept_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot} {proposer : ValidatorIndex}
    (computed : processAttestation config checks state parentSlot attestation = .ok after)
    (read : getBeaconProposerIndex state = .ok proposer) {index : Nat}
    (other : proposer.toNat ≠ index) : Kept index state after := by
  have registry := processAttestation_registry computed
  refine ⟨?_, Steady.of_validators (fixed_processAttestation computed).1
    (congrArg (·.data) registry.1), (frame_processAttestation computed).pubkeysPrefix⟩
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨_, _, _, chosen, -, -, -, chosenOk, _, -, -, balances⟩ :=
      processAttestationAltair_balance computed
    rw [read, Except.ok.injEq] at chosenOk
    subst chosenOk
    intro earlier found
    obtain ⟨final, atFinal, value⟩ := balances index earlier found
    simp only [other, ↓reduceIte, Nat.add_zero] at value
    exact ⟨final, atFinal, UInt64.le_of_eq (UInt64.toNat_inj.mp value)⟩
  · obtain ⟨_, _, _, _, _, recorded, _⟩ :=
      processAttestation_records (Nat.lt_of_not_le altair) computed
    have kept := recordPendingAttestation_ok recorded
    split at kept <;>
    · obtain ⟨_, rest⟩ := kept
      exact BalanceDown.of_balances (congrArg (·.balances) rest)

/-- A new validator lands after the registry, so it keeps the balance at a position of it. -/
theorem addValidatorToRegistry_balance {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {index : Nat}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras = .ok after)
    (inside : index < state.validators.data.size) {earlier : Gwei}
    (found : state.balances.data[index]? = some earlier) :
    after.balances.data[index]? = some earlier := by
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok computed
  -- The new balance goes at the end of the registry or of the balances, so past this index.
  have below := (Array.getElem?_eq_some_iff.mp found).1
  have apart : index ≠ run.position := by
    rcases run.position_cases with position | position <;> omega
  show _ = _
  rw [run.balancesOk, ite_eq_right_of_eq_false _ _ (eq_false apart)]
  exact found

/-- A new validator keeps the balance at a position of the registry from rising. -/
private theorem down_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {index : Nat}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras = .ok after)
    (inside : index < state.validators.data.size) : BalanceDown index state after := by
  intro earlier found
  exact ⟨earlier, addValidatorToRegistry_balance computed inside found, UInt64.le_refl _⟩

/-- A deposit to another key keeps the balance at the position of a validator from rising. -/
private theorem down_applyPendingDeposit {index : Nat} {validator : Validator}
    {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    (found : state.validators.data[index]? = some validator)
    (other : depositRegistryKey fork deposit.pubkey ≠ validator.pubkey) :
    BalanceDown index state after := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  unfold applyPendingDeposit at computed
  split at computed
  · split at computed
    · cases computed
      exact BalanceDown.refl index _
    simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · obtain ⟨_, _, added⟩ := bind_ok_iff.mp computed
      exact down_addValidatorToRegistry added inside
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      exact computed ▸ BalanceDown.refl index _
  · rename_i position located
    simp only [liftAccessor_ok, bind_ok_iff, liftArith, mapError_ok_iff] at computed
    obtain ⟨target, converted, raised⟩ := computed
    obtain ⟨there, keyed⟩ := Array.findIdx?_eq_some_iff_getElem.mp located
    refine down_increaseBalance raised ?_
    rw [(Uint64.ofNatChecked_ok_iff.mp converted).2]
    rintro rfl
    rw [Array.getElem?_eq_getElem there, Option.some.injEq] at found
    subst found
    exact other (beq_iff_eq.mp keyed.1).symm

/-- A deposit of a block to another key keeps the balance at the position of a validator. -/
theorem down_processDeposit {before : fork < .hegota} {deposit : Deposit} {index : Nat}
    {validator : Validator}
    (computed : processDeposit config checks before state deposit = .ok after)
    (found : state.validators.data[index]? = some validator)
    (other : deposit.data.pubkey ≠ validator.pubkey) : BalanceDown index state after := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  refine (BalanceDown.of_balances
    (after := { state with eth1DepositIndex := fun _ => next }) rfl).trans ?_
  rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, applied⟩
  · exact BalanceDown.refl _ _
  · exact BalanceDown.of_balances rfl
  · exact (down_addValidatorToRegistry added inside).trans (BalanceDown.of_balances rfl)
  · exact down_applyPendingDeposit applied found
      (by rwa [depositRegistryKey_of_lt_pq (Nat.lt_trans before (by decide))])

/-- A deposit of a block to another key keeps a balance from rising. -/
private theorem kept_processDeposit {before : fork < .hegota} {deposit : Deposit} {index : Nat}
    {validator : Validator}
    (computed : processDeposit config checks before state deposit = .ok after)
    (found : state.validators.data[index]? = some validator)
    (other : deposit.data.pubkey ≠ validator.pubkey) : Kept index state after :=
  ⟨down_processDeposit computed found other,
    Steady.of_parts (fixed_processDeposit computed).1 (activeStep_processDeposit computed)
      (effectiveKept_processDeposit computed) (frame_processDeposit computed).registryGrows,
    (frame_processDeposit computed).pubkeysPrefix⟩

/-- A voluntary exit keeps a balance, the proposer and the keys. -/
private theorem kept_processVoluntaryExit {signed : SignedVoluntaryExit} {index : Nat}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    Kept index state after :=
  ⟨down_initiateValidatorExit (processVoluntaryExit_initiates computed) index,
    Steady.of_parts (fixed_processVoluntaryExit computed).1
      (activeStep_processVoluntaryExit computed)
      (effectiveKept_voluntaryExit computed) (frame_processVoluntaryExit computed).registryGrows,
    (frame_processVoluntaryExit computed).pubkeysPrefix⟩

/-- A change of credentials keeps a balance, the proposer and the keys. -/
private theorem kept_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    {index : Nat} (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    Kept index state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  have set := run.nextOk
  exact ⟨down_setValidator set index,
    Steady.of_parts (fixed_processBlsToExecutionChange computed).1
      (activeStep_processBlsToExecutionChange computed) (effectiveKept_blsChange computed)
      (frame_processBlsToExecutionChange computed).registryGrows,
    (frame_processBlsToExecutionChange computed).pubkeysPrefix⟩

/-- A deposit request keeps a balance, the proposer and the keys. -/
private theorem kept_processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    {index : Nat} (computed : processDepositRequest state electra request = .ok after) :
    Kept index state after :=
  ⟨down_processDepositRequest computed index,
    Steady.of_parts (fixed_processDepositRequest computed).1
      (activeStep_processDepositRequest computed)
      (effectiveKept_depositRequest computed) (frame_processDepositRequest computed).registryGrows,
    (frame_processDepositRequest computed).pubkeysPrefix⟩

/-- A withdrawal request keeps a balance from rising. -/
private theorem kept_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest} {index : Nat}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    Kept index state after :=
  ⟨down_processWithdrawalRequest computed index,
    Steady.of_parts (fixed_processWithdrawalRequest computed).1
      (activeStep_processWithdrawalRequest computed) (effectiveKept_withdrawalRequest computed)
      (frame_processWithdrawalRequest computed).registryGrows,
    (frame_processWithdrawalRequest computed).pubkeysPrefix⟩

/-- A consolidation request keeps a balance from rising. -/
private theorem kept_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest} {index : Nat}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    Kept index state after :=
  ⟨down_processConsolidationRequest computed index,
    Steady.of_parts (fixed_processConsolidationRequest computed).1
      (activeStep_processConsolidationRequest computed)
      (effectiveKept_consolidationRequest computed)
      (frame_processConsolidationRequest computed).registryGrows,
    (frame_processConsolidationRequest computed).pubkeysPrefix⟩

/-- The steps of a fold that each keep a balance keep it. -/
private theorem kept_foldlM {index : Nat} {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (each : ∀ s x t, step s x = .ok t → Kept index s t) {items : List α}
    (computed : items.foldlM step state = .ok after) : Kept index state after :=
  foldlM_ok_rel (Kept index) (Kept.refl index) Kept.trans each computed

/-- The requests of the execution layer keep a balance from rising. -/
private theorem kept_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam} {index : Nat}
    (computed : processExecutionRequests config state body electra = .ok after) :
    Kept index state after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := computed
  exact (kept_foldlM (fun _ _ _ ok => kept_processDepositRequest ok) depositsOk).trans <|
    (kept_foldlM (fun _ _ _ ok => kept_processWithdrawalRequest ok) withdrawalsOk).trans
      (kept_foldlM (fun _ _ _ ok => kept_processConsolidationRequest ok) consolidationsOk)

/-- The operations keep a balance other than the proposer's, whose key no deposit carries. -/
private theorem kept_processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    {proposer : ValidatorIndex} {index : Nat} {validator : Validator}
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The operations take `state` to `after`.
    (computed : processOperations config checks state body parentSlot = .ok after)
    -- The proposer of `state` is `proposer`.
    (read : getBeaconProposerIndex state = .ok proposer)
    -- The proposer is not at `index`.
    (other : proposer.toNat ≠ index)
    -- The validator at `index` is `validator`.
    (found : state.validators.data[index]? = some validator)
    -- Before Heze, no deposit of the block carries the key of the validator.
    (undeposited : ∀ before : fork < .hegota, ∀ deposit ∈ (body.deposits before).data,
      deposit.data.pubkey ≠ validator.pubkey) :
    -- The balance at `index` does not rise, and what the proposer reads and the keys stay.
    Kept index state after := by
  -- Each state the operations pass through has the proposer and the key of the state before.
  have reads {u : BeaconState preset fork} (held : Kept index state u) :
      getBeaconProposerIndex u = .ok proposer :=
    (Steady.proposer apart held.2.1).trans read
  have proposers {u v : BeaconState preset fork} {slashings : List (ProposerSlashing fork)}
      (held : Kept index state u)
      (ok : slashings.foldlM (processProposerSlashing config checks) u = .ok v) :
      Kept index state v :=
    Kept.foldlM (fun _ _ _ _ held ok => kept_processProposerSlashing apart ok (reads held) other)
      held ok
  have attesters {u v : BeaconState preset fork} {slashings : List (AttesterSlashing preset fork)}
      (held : Kept index state u)
      (ok : slashings.foldlM (processAttesterSlashing config checks) u = .ok v) :
      Kept index state v :=
    Kept.foldlM (fun _ _ _ _ held ok => kept_processAttesterSlashing apart ok (reads held) other)
      held ok
  have attestations {u v : BeaconState preset fork} {votes : List (Attestation preset fork)}
      (held : Kept index state u)
      (ok : votes.foldlM (processAttestation config checks · parentSlot ·) u = .ok v) :
      Kept index state v :=
    Kept.foldlM (fun _ _ _ _ held ok => kept_processAttestation ok (reads held) other) held ok
  have exits {u v : BeaconState preset fork} {signed : List SignedVoluntaryExit}
      (held : Kept index state u)
      (ok : signed.foldlM (processVoluntaryExit config checks) u = .ok v) :
      Kept index state v :=
    held.trans (kept_foldlM (fun _ _ _ ok => kept_processVoluntaryExit ok) ok)
  have changes {u v : BeaconState preset fork} {signed : List SignedBLSToExecutionChange}
      (held : Kept index state u)
      (ok : signed.foldlM (processBlsToExecutionChange config checks) u = .ok v) :
      Kept index state v :=
    held.trans (kept_foldlM (fun _ _ _ ok => kept_processBlsToExecutionChange ok) ok)
  unfold processOperations at computed
  split at computed
  · obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
    rw [run.result_eq_changed]
    exact changes (exits (attestations (attesters (proposers (Kept.refl index state)
      run.proposerSlashedOk) run.attesterSlashedOk) run.attestedOk) run.exitedOk) run.changedOk
  simp only [bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, _, _, _, _, proposersOk, _, attestersOk, _, attestedOk, _, depositedOk, exited,
    exitsOk, changed, changesOk, requestsOk⟩ := computed
  have attested := attestations (attesters (proposers (Kept.refl index state) proposersOk)
    attestersOk) attestedOk
  -- No deposit carries the key, which each state keeps at the position.
  have deposited := Kept.foldlM (fun u deposit v member held ok => by
    obtain ⟨now, atNow, same⟩ := validators_getElem?_of_validatorKeys_prefix held.2.2 found
    refine kept_processDeposit ok atNow ?_
    rw [same]
    exact undeposited _ deposit (Array.mem_toList_iff.mp member)) attested depositedOk
  have changed : Kept index state changed := by
    unfold processBlsToExecutionChanges at changesOk
    rw [← Array.foldlM_toList] at changesOk
    exact changes (exits deposited exitsOk) changesOk
  split at requestsOk
  · exact changed.trans (kept_processExecutionRequests requestsOk)
  · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
    exact requestsOk ▸ changed

/-! ## The steps of a block before its operations -/

/-- A step that keeps the fields, the balances and the registry keeps a balance. -/
private theorem Kept.of_eq {index : Nat} (fixed : BlockFixed state after)
    (balances : after.balances = state.balances)
    (validators : after.validators = state.validators) :
    Kept index state after :=
  ⟨BalanceDown.of_balances balances, Steady.of_validators fixed (by rw [validators]), by
    simp only [validatorKeys, validators]
    exact List.prefix_refl _⟩

/-- Applying the expected withdrawals keeps the fields. -/
private theorem fixed_applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    FixedZ state after := by
  apply applyExpectedWithdrawals_of_setters FixedZ FixedZ.refl
    (fun one two => one.trans two) (fun step => by
      rw [applyWithdrawal_eq step]
      exact FixedZ.of_eq) (computed := computed)
  all_goals exact fun _ _ => FixedZ.of_eq

/-- The withdrawal step keeps the fields. -/
private theorem fixed_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) : FixedZ state after :=
  processWithdrawals_of FixedZ (FixedZ.refl _) (fun _ => fixed_applyExpectedWithdrawals) computed

/-- The execution part of a block keeps a balance from rising and keeps the fields.

It also writes a score only as a zero. -/
private theorem fixedZ_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork} {index : Nat}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    (BalanceDown index state after ∧ BlockFixed state after) ∧ ScoreZero state after := by
  have withdrawals {s t : BeaconState preset fork} {capella : .shapella ≤ fork}
      {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
      (ok : processWithdrawals s capella payload = .ok t) :
      (BalanceDown index s t ∧ BlockFixed s t) ∧ ScoreZero s t :=
    ⟨⟨down_processWithdrawals ok index, (fixed_processWithdrawals ok).1⟩,
      (fixed_processWithdrawals ok).2⟩
  exact processBlockExecution_of_writes
    (fun s t => (BalanceDown index s t ∧ BlockFixed s t) ∧ ScoreZero s t)
    ⟨⟨BalanceDown.refl _ _, BlockFixed.refl _⟩, ScoreZero.refl _⟩
    (fun one two => ⟨⟨one.1.1.trans two.1.1, one.1.2.trans two.1.2⟩, one.2.trans two.2⟩)
    withdrawals
    (fun _ _ => ⟨⟨BalanceDown.of_balances rfl, BlockFixed.of_eq⟩, ScoreZero.of_scores rfl⟩)
    computed

/-- The execution part of a block keeps a balance from rising, and keeps the fields. -/
theorem down_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork} {index : Nat}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    BalanceDown index state after ∧ BlockFixed state after :=
  (fixedZ_processBlockExecution computed).1

/-- The execution part of a block keeps a balance from rising. -/
private theorem kept_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork} {index : Nat}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    Kept index state after := by
  have validators := processBlockExecution_validators computed
  have both := down_processBlockExecution (index := index) computed
  exact ⟨both.1, Steady.of_validators both.2 (by rw [validators]), by
    simp only [validatorKeys, validators]
    exact List.prefix_refl _⟩

/-- From Gloas, the payload of the parent keeps a balance from rising and keeps the fields.

It also writes a score only as a zero. -/
private theorem fixedZ_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {index : Nat}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    (BalanceDown index state after ∧ BlockFixed state after) ∧ ScoreZero state after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, _, _, _, _, _, _, _, _, _, _,
      settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk,
      exitsOk, -, requestedOk, -, rfl⟩
  · exact ⟨⟨BalanceDown.refl _ _, BlockFixed.refl _⟩, ScoreZero.refl _⟩
  have settled := settleParentPayment_eq settledOk
  have builders {s t : BeaconState preset fork} {request : BuilderDepositRequest}
      (ok : processBuilderDepositRequest config checks s gloas request = .ok t) :
      BalanceDown index s t := by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    exact BalanceDown.of_balances rfl
  have exits {s t : BeaconState preset fork} {request : BuilderExitRequest}
      (ok : processBuilderExitRequest config s gloas request = .ok t) : BalanceDown index s t := by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact BalanceDown.of_balances rfl
  have fixed : FixedZ state _ :=
    (show FixedZ state _ by rw [settled]; exact FixedZ.of_eq).trans <|
    (FixedZ.foldlM (fun _ _ _ ok => fixed_processDepositRequest ok) depositsOk).trans <|
    (FixedZ.foldlM (fun _ _ _ ok => fixed_processWithdrawalRequest ok) withdrawalsOk).trans <|
    (FixedZ.foldlM (fun _ _ _ ok => fixed_processConsolidationRequest ok)
      consolidationsOk).trans <|
    (FixedZ.foldlM (fun _ _ _ ok => ?_) buildersOk).trans <|
    (FixedZ.foldlM (fun _ _ _ ok => ?_) exitsOk).trans <| (FixedZ.of_eq).trans <|
    (processParentVoluntaryExits_rel FixedZ FixedZ.refl (fun one two => one.trans two)
      fixed_processVoluntaryExitRequest requestedOk).trans FixedZ.of_eq
  · exact ⟨⟨(BalanceDown.of_balances (by rw [settled])).trans <|
      (BalanceDown.foldlM (fun _ _ _ ok => down_processDepositRequest ok index) depositsOk).trans <|
      (BalanceDown.foldlM (fun _ _ _ ok => down_processWithdrawalRequest ok index)
        withdrawalsOk).trans <|
      (BalanceDown.foldlM (fun _ _ _ ok => down_processConsolidationRequest ok index)
        consolidationsOk).trans <|
      (BalanceDown.foldlM (fun _ _ _ ok => builders ok) buildersOk).trans <|
      (BalanceDown.foldlM (fun _ _ _ ok => exits ok) exitsOk).trans <|
      (BalanceDown.of_balances rfl).trans <|
      (processParentVoluntaryExits_rel (BalanceDown index) (BalanceDown.refl index)
        (fun one two => one.trans two) (fun ok => down_processVoluntaryExitRequest ok index)
        requestedOk).trans (BalanceDown.of_balances rfl), fixed.1⟩, fixed.2⟩
  · obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    exact FixedZ.of_eq
  · obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact FixedZ.of_eq

/-- From Gloas, the payload of the parent keeps a balance from rising, and keeps the fields. -/
theorem down_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork} {index : Nat}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    BalanceDown index state after ∧ BlockFixed state after :=
  (fixedZ_processParentExecutionPayload computed).1

/-- The header step reads the proposer of the block. -/
theorem processBlockHeader_proposer {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) :
    getBeaconProposerIndex state = .ok block.proposerIndex := by
  unfold processBlockHeader at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, _, _, proposer, proposerOk, _, same, -⟩ := computed
  rw [proposerOk, same]

/-- The header step keeps a balance, the proposer and the keys. -/
private theorem kept_processBlockHeader {block : BeaconBlock preset fork} {index : Nat}
    (computed : processBlockHeader state block = .ok after) : Kept index state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact Kept.of_eq BlockFixed.of_eq rfl rfl

/-- The RANDAO step keeps a balance, the keys and what the proposer reads. -/
private theorem kept_processRandao {body : BeaconBlockBody preset fork} {index : Nat}
    (computed : processRandao config checks state body = .ok after) : Kept index state after := by
  have mixes := mixesKeptBut_processRandao computed
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact ⟨BalanceDown.of_balances rfl, ⟨⟨rfl, rfl, rfl⟩,
    fun _ => ⟨ActiveKept.of_validators rfl _, mixes, effectiveKept_data rfl, Nat.le_refl _⟩⟩,
    List.prefix_refl _⟩

/-- The vote on the deposit contract keeps a balance, the proposer and the keys. -/
private theorem kept_processEth1Data {before : fork < .hegota} {body : BeaconBlockBody preset fork}
    {index : Nat} (computed : processEth1Data before state body = .ok after) :
    Kept index state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  rw [← rest]
  exact Kept.of_eq BlockFixed.of_eq rfl rfl

/-! ## The sync aggregate -/

/-- Sync rewards: no rise without a signer or paid proposer there, no fall without a non-signer. -/
theorem syncRewards_bounds {reward proposerReward index : Nat} {chosen : ValidatorIndex} :
    -- The members, each with its bit, and a starting balance.
    ∀ (members : List (ValidatorIndex × Bool)) (balance : Nat),
      -- Assume no signer is at `index`, nor the chosen proposer while any member signs.
      ((∀ member ∈ members, member.2 = true → member.1.toNat ≠ index ∧ chosen.toNat ≠ index) →
        -- Then the balance after the rewards and penalties of the members does not rise.
        members.foldl (fun balance member =>
          if member.2 then balance + (if member.1.toNat = index then reward else 0) +
            (if chosen.toNat = index then proposerReward else 0)
          else if member.1.toNat = index then balance - reward else balance) balance ≤ balance) ∧
      -- Assume no member without its bit is at `index`.
      ((∀ member ∈ members, member.2 = false → member.1.toNat ≠ index) →
        -- Then the balance after the rewards and penalties of the members does not fall.
        balance ≤ members.foldl (fun balance member =>
          if member.2 then balance + (if member.1.toNat = index then reward else 0) +
            (if chosen.toNat = index then proposerReward else 0)
          else if member.1.toNat = index then balance - reward else balance) balance)
  | [], _ => ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | member :: members, balance => by
    rw [List.foldl_cons]
    constructor
    · intro apart
      refine Nat.le_trans ((syncRewards_bounds members _).1
        fun other inside => apart other (List.mem_cons_of_mem _ inside)) ?_
      have head := apart member List.mem_cons_self
      split
      · rename_i signed
        simp [(head signed).1, (head signed).2]
      · split
        · exact Nat.sub_le _ _
        · exact Nat.le_refl _
    · intro apart
      refine Nat.le_trans ?_ ((syncRewards_bounds members _).2
        fun other inside => apart other (List.mem_cons_of_mem _ inside))
      have head := apart member List.mem_cons_self
      split
      · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      · rename_i unset
        simp [head (by simpa using unset)]

/-- The sync rewards do not raise a balance when no signer and no paid proposer sit at it. -/
private theorem syncRewards_le {reward proposerReward index : Nat} {chosen : ValidatorIndex} :
    ∀ (members : List (ValidatorIndex × Bool)) (balance : Nat),
      (∀ member ∈ members, member.2 = true → member.1.toNat ≠ index ∧ chosen.toNat ≠ index) →
      members.foldl (fun balance member =>
        if member.2 then balance + (if member.1.toNat = index then reward else 0) +
          (if chosen.toNat = index then proposerReward else 0)
        else if member.1.toNat = index then balance - reward else balance) balance ≤ balance :=
  fun members balance => (syncRewards_bounds (reward := reward)
    (proposerReward := proposerReward) (index := index) (chosen := chosen) members balance).1

/-- A member with a bit has another position, when no key with that bit is the key there. -/
theorem signers_elsewhere {pubkeys : Array Cryptography.Bls.BLSPubkey}
    {bits : Array Bool} {members : Array ValidatorIndex} {index : Nat} {validator : Validator}
    {bit : Bool} (membersOk : pubkeys.mapM (validatorIndexOfPubkey state) = .ok members)
    (found : state.validators.data[index]? = some validator)
    (unsigned : ∀ member ∈ (pubkeys.zip bits).toList, member.2 = bit →
      member.1 ≠ validator.pubkey) :
    ∀ member ∈ (members.zip bits).toList, member.2 = bit → member.1.toNat ≠ index := by
  intro member inside signed same
  have onList : pubkeys.toList.mapM (validatorIndexOfPubkey state) = .ok members.toList := by
    rw [← Array.toList_mapM, membersOk]
    rfl
  have length := mapM_ok_length onList
  rw [Array.toList_zip] at inside
  obtain ⟨k, bound, rfl⟩ := List.getElem_of_mem inside
  have small : k < pubkeys.toList.length ∧ k < bits.toList.length := by
    have := bound
    simp only [List.length_zip, Array.length_toList] at this length ⊢
    omega
  rw [List.getElem_zip] at signed same
  have image := mapM_ok_getElem onList k small.1
  -- The position of the member holds its key.
  unfold validatorIndexOfPubkey at image
  split at image
  · rename_i position located
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff] at image
    obtain ⟨there, keyed⟩ := Array.findIdx?_eq_some_iff_getElem.mp located
    rw [(Uint64.ofNatChecked_ok_iff.mp image).2] at same
    subst same
    rw [Array.getElem?_eq_getElem there, Option.some.injEq] at found
    subst found
    refine unsigned (pubkeys.toList[k], bits.toList[k]) ?_ signed (beq_iff_eq.mp keyed.1).symm
    have mem := List.getElem_mem (l := pubkeys.toList.zip bits.toList) (n := k)
      (by simp only [List.length_zip]; omega)
    rw [List.getElem_zip] at mem
    rwa [Array.toList_zip]
  · cases image

/-- No member of a sync committee takes the position of a validator that the committee lacks. -/
theorem signers_elsewhere_of_unseated {n : Nat}
    {pubkeys : Vector Cryptography.Bls.BLSPubkey n} {bits : Array Bool}
    {members : Array ValidatorIndex} {index : Nat} {validator : Validator}
    (membersOk : pubkeys.toArray.mapM (validatorIndexOfPubkey state) = .ok members)
    (found : state.validators.data[index]? = some validator)
    (unseated : validator.pubkey ∉ pubkeys.toList) :
    ∀ member ∈ (members.zip bits).toList, member.1.toNat ≠ index := by
  intro member inside
  refine signers_elsewhere (bit := member.2) membersOk found ?_ member inside rfl
  intro keyed onCommittee _ same
  apply unseated
  rw [Array.toList_zip] at onCommittee
  rw [← same, ← Vector.toList_toArray]
  exact (List.of_mem_zip onCommittee).1

/-- The sync aggregate lowers no balance of a validator that has no seat in the committee. -/
theorem balanceRises_processSyncAggregate_of_unseated
    -- From Altair to before PQ, a sync aggregate and the validator at a position.
    {altair : .altair ≤ fork ∧ fork < .pq} {aggregate : SyncAggregate preset} {index : Nat}
    {validator : Validator}
    -- The sync aggregate takes `state` to `after`.
    (computed : processSyncAggregate config checks state altair aggregate = .ok after)
    -- The validator at `index` is `validator`.
    (found : state.validators.data[index]? = some validator)
    -- Its key is not in the current sync committee.
    (unseated : validator.pubkey ∉ (state.currentSyncCommittee altair).value.pubkeys.toList) :
    -- Its balance does not fall.
    BalanceRises index state after := by
  obtain ⟨_, _, _, _, -, -, membersOk, -, balances⟩ := processSyncAggregate_balance computed
  intro earlier read
  obtain ⟨final, atFinal, value⟩ := balances index earlier read
  refine ⟨final, atFinal, UInt64.le_iff_toNat_le.mpr ?_⟩
  rw [value]
  -- No member sits at `index`, so no penalty reaches it.
  exact (syncRewards_bounds _ _).2 fun member inside _ =>
    signers_elsewhere_of_unseated membersOk found unseated member inside

/-- The sync aggregate raises no balance other than the proposer's, whose key never signs. -/
private theorem down_processSyncAggregate
    -- The fork is Altair or later.
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset} {proposer : ValidatorIndex} {index : Nat}
    {validator : Validator}
    -- The sync aggregate takes `state` to `after`.
    (computed : processSyncAggregate config checks state altair aggregate = .ok after)
    -- The proposer of `state` is `proposer`.
    (read : getBeaconProposerIndex state = .ok proposer)
    -- The proposer is not at `index`.
    (other : proposer.toNat ≠ index)
    -- The validator at `index` is `validator`.
    (found : state.validators.data[index]? = some validator)
    -- No member with a set bit has the key of the validator.
    (unsigned : ∀ member ∈ ((state.currentSyncCommittee altair).value.pubkeys.toArray.zip
      aggregate.syncCommitteeBits.bits.toArray).toList,
      member.2 = true → member.1 ≠ validator.pubkey) :
    -- The balance at `index` stays present and does not rise.
    BalanceDown index state after := by
  obtain ⟨_, _, members, chosen, -, -, membersOk, chosenOk, balances⟩ :=
    processSyncAggregate_balance computed
  have elsewhere := signers_elsewhere membersOk found unsigned
  intro earlier atIndex
  obtain ⟨final, atFinal, value⟩ := balances index earlier atIndex
  refine ⟨final, atFinal, UInt64.le_iff_toNat_le.mpr ?_⟩
  rw [value]
  refine syncRewards_le _ _ fun member inside signed => ⟨elsewhere member inside signed, ?_⟩
  rw [read, Except.ok.injEq] at chosenOk
  rw [← chosenOk ⟨member, inside, signed⟩]
  exact other

/-- A balance that stays and does not rise is not raised. -/
private theorem BalanceDown.balanceNotRaised {index : Nat} (down : BalanceDown index state after)
    (held : index < state.balances.data.size) : BalanceNotRaised index state after := by
  intro later found
  obtain ⟨final, atFinal, low⟩ := down _ (Array.getElem?_eq_getElem held)
  rw [found, Option.some.injEq] at atFinal
  subst atFinal
  exact ⟨_, Array.getElem?_eq_getElem held, low⟩

/-- A block keeps and does not raise the balance of a validator it does not credit, in each part. -/
theorem down_processBlock_parts
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) {index : Nat}
    -- The validator at `index` is `validator`.
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- The proposer of the block is not at `index`.
    (notProposer : block.proposerIndex.toNat ≠ index)
    -- From Altair, no member with a set bit has the key of the validator.
    (unsigned : ∀ altair : .altair ≤ fork ∧ fork < .pq,
      ∀ member ∈ ((state.currentSyncCommittee altair).value.pubkeys.toArray.zip
        (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray).toList,
        member.2 = true → member.1 ≠ validator.pubkey)
    -- Before Heze, no deposit of the block carries the key of the validator.
    (undeposited : ∀ before : fork < .hegota, ∀ deposit ∈ (block.body.deposits before).data,
      deposit.data.pubkey ≠ validator.pubkey) :
    -- The block runs in parts, and gives `after`.
    ∃ run : BlockRun config checks engine state block, after = run.result ∧
      -- The balance stays present and does not rise over the payload of the parent.
      BalanceDown index state run.input.parented ∧
      -- The balance stays present and does not rise over the operations.
      BalanceDown index run.input.parented run.operated ∧
      -- The balance stays present and does not rise over the rest of the block.
      BalanceDown index run.operated after := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  refine ⟨run, rfl, ?_⟩
  -- From Gloas the payload of the parent runs first, and keeps the fields and the keys.
  have paid : BalanceDown index state run.input.parented ∧ BlockFixed state run.input.parented ∧
      validatorKeys state <+: validatorKeys run.input.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · have paidOk := run.input.parentedOk gloas
      exact ⟨(down_processParentExecutionPayload paidOk).1,
        (down_processParentExecutionPayload (index := index) paidOk).2,
        (frame_processParentExecutionPayload paidOk).pubkeysPrefix⟩
    · rw [run.input.parentedBefore (Nat.lt_of_not_le gloas)]
      exact ⟨BalanceDown.refl _ _, BlockFixed.refl _, List.prefix_refl _⟩
  -- The header reads the proposer of the block, and the later steps keep it.
  have read := processBlockHeader_proposer run.input.headedOk
  have before : Kept index run.input.parented run.input.result := by
    refine (kept_processBlockHeader run.input.headedOk).trans (Kept.trans ?_
      ((kept_processRandao run.input.revealedOk).trans ?_))
    · by_cases bellatrix : .bellatrix ≤ fork
      · exact kept_processBlockExecution (run.input.executedOk bellatrix)
      · rw [run.input.executedBefore (Nat.lt_of_not_le bellatrix)]
        exact Kept.refl _ _
    · by_cases early : fork < .hegota
      · exact kept_processEth1Data (run.input.votedOk early)
      · rw [StateBeforeOperationsRun.result,
          run.input.votedSkipped (Nat.le_of_not_lt early)]
        exact Kept.refl _ _
  obtain ⟨now, atNow, sameKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix (paid.2.2.trans before.2.2) found
  have kept := before.trans (kept_processOperations apart run.operatedOk
    ((Steady.proposer apart before.2.1).trans read) notProposer atNow
    (by rw [sameKey]; exact undeposited))
  refine ⟨paid.1, kept.1, ?_⟩
  -- From Altair to Heze the sync aggregate reads the committee and proposer of the state before.
  by_cases altair : .altair ≤ fork ∧ fork < .pq
  · obtain ⟨final, atFinal, finalKey⟩ :=
      validators_getElem?_of_validatorKeys_prefix (paid.2.2.trans kept.2.2) found
    have committee : run.operated.currentSyncCommittee = state.currentSyncCommittee :=
      kept.2.1.1.2.2.trans paid.2.1.2.2.1
    refine down_processSyncAggregate (run.syncedOk altair)
      ((Steady.proposer apart kept.2.1).trans read) notProposer atFinal ?_
    rw [committee, finalKey]
    exact unsigned altair
  -- Before Altair and from PQ no sync aggregate runs, so the result is the operated state.
  · rw [show run.result = run.operated from run.syncedBefore altair]
    exact BalanceDown.refl _ _

/-- A block keeps the balance of a validator that it does not credit, and does not raise it. -/
private theorem down_processBlock
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) {index : Nat}
    -- The validator at `index` is `validator`.
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- The proposer of the block is not at `index`.
    (notProposer : block.proposerIndex.toNat ≠ index)
    -- From Altair, no member with a set bit has the key of the validator.
    (unsigned : ∀ altair : .altair ≤ fork ∧ fork < .pq,
      ∀ member ∈ ((state.currentSyncCommittee altair).value.pubkeys.toArray.zip
        (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray).toList,
        member.2 = true → member.1 ≠ validator.pubkey)
    -- Before Heze, no deposit of the block carries the key of the validator.
    (undeposited : ∀ before : fork < .hegota, ∀ deposit ∈ (block.body.deposits before).data,
      deposit.data.pubkey ≠ validator.pubkey) :
    -- The balance at `index` stays present and does not rise.
    BalanceDown index state after := by
  obtain ⟨_, rfl, paid, kept, synced⟩ :=
    down_processBlock_parts apart computed found notProposer unsigned undeposited
  exact paid.trans (kept.trans synced)

/-- At every fork, a block raises no balance of a validator that it does not credit. -/
theorem balanceNotRaised_processBlock
    -- As on mainnet and minimal, mixes span over lookahead + 2 epochs, so proposer reads agree.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {block : BeaconBlock preset fork}
    -- The block succeeds and takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) {index : Nat}
    -- The validator at `index` is `validator`.
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- The validator has a balance.
    (held : index < state.balances.data.size)
    -- The validator is not the proposer, who earns the attestation, slashing and sync rewards.
    (notProposer : block.proposerIndex.toNat ≠ index)
    -- From Altair and before PQ, no member that signs the sync aggregate has the validator's key.
    (unsigned : ∀ altair : .altair ≤ fork ∧ fork < .pq,
      ∀ member ∈ ((state.currentSyncCommittee altair).value.pubkeys.toArray.zip
        (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray).toList,
        -- A member with its bit set, which earns a reward, does not hold the key of the validator.
        member.2 = true → member.1 ≠ validator.pubkey)
    -- Before Heze, no deposit of the block carries the key of the validator.
    (undeposited : ∀ before : fork < .hegota, ∀ deposit ∈ (block.body.deposits before).data,
      -- Its key differs, since before Electra such a deposit would credit the validator at once.
      deposit.data.pubkey ≠ validator.pubkey) :
    -- The balance at `index` does not rise in the block.
    BalanceNotRaised index state after :=
  -- Every other step of a block lowers a balance or keeps it, at every fork.
  (down_processBlock apart computed found notProposer unsigned undeposited).balanceNotRaised held

/-- A block keeps a balance at the position of a validator that it does not credit. -/
theorem balance_lt_size_processBlock
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) {index : Nat}
    -- The validator at `index` is `validator`.
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- The position holds a balance before the block.
    (held : index < state.balances.data.size)
    -- The proposer of the block is not at `index`.
    (notProposer : block.proposerIndex.toNat ≠ index)
    -- From Altair, no member with a set bit has the key of the validator.
    (unsigned : ∀ altair : .altair ≤ fork ∧ fork < .pq,
      ∀ member ∈ ((state.currentSyncCommittee altair).value.pubkeys.toArray.zip
        (block.body.syncAggregate altair).syncCommitteeBits.bits.toArray).toList,
        member.2 = true → member.1 ≠ validator.pubkey)
    -- Before Heze, no deposit of the block carries the key of the validator.
    (undeposited : ∀ before : fork < .hegota, ∀ deposit ∈ (block.body.deposits before).data,
      deposit.data.pubkey ≠ validator.pubkey) :
    -- The position holds a balance after the block.
    index < after.balances.data.size := by
  obtain ⟨later, atLater, -⟩ :=
    down_processBlock apart computed found notProposer unsigned undeposited _
      (Array.getElem?_eq_getElem held)
  exact (Array.getElem?_eq_some_iff.mp atLater).1

/-! ## The inactivity scores -/

/-- A proposer slashing keeps the fields. -/
private theorem fixed_processProposerSlashing {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    FixedZ state after := by
  have slashed := slashValidator_of_processProposerSlashing computed
  exact fixed_slashValidator slashed

/-- An attester slashing keeps the fields. -/
private theorem fixed_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    FixedZ state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  exact foldlM_ok_invariant (fun step => FixedZ state step.1)
    (fun _ _ _ held ok => held.trans (fixed_slashIfSlashable ok))
    (show FixedZ state (state, false).1 from FixedZ.refl state) folded

/-- The requests of the execution layer keep the fields. -/
private theorem fixed_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    FixedZ state after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := computed
  exact (FixedZ.foldlM (fun _ _ _ ok => fixed_processDepositRequest ok) depositsOk).trans <|
    (FixedZ.foldlM (fun _ _ _ ok => fixed_processWithdrawalRequest ok) withdrawalsOk).trans
      (FixedZ.foldlM (fun _ _ _ ok => fixed_processConsolidationRequest ok) consolidationsOk)

/-- The operations of a block keep the fields, and write a score only as a zero. -/
private theorem fixedZ_processOperations {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    FixedZ state after := by
  obtain ⟨_, _, _, proposersOk, attestersOk, attestedOk, rest⟩ :=
    processOperations_folds_of FixedZ FixedZ.refl FixedZ.trans fixed_processDeposit
      fixed_processVoluntaryExit fixed_processBlsToExecutionChange
      fixed_processExecutionRequests computed
  exact (FixedZ.foldlM (fun _ _ _ ok => fixed_processProposerSlashing ok) proposersOk).trans <|
    (FixedZ.foldlM (fun _ _ _ ok => fixed_processAttesterSlashing ok) attestersOk).trans <|
    (FixedZ.foldlM (fun _ _ _ ok => fixed_processAttestation ok) attestedOk).trans rest

/-- The operations of a block keep the fields. -/
theorem fixed_processOperations {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    BlockFixed state after :=
  (fixedZ_processOperations computed).1

/-- A block keeps the inactivity score at each position of the registry before it.

This holds when the block succeeds.

Before Altair there are no scores.

A new validator takes the position at the end of the registry, so it moves no earlier score.

Each score after the block, at every position, was there before it, or is zero. -/
theorem scoresKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    (∀ index, index < state.validators.data.size → ScoreKept index state after) ∧
      ∀ (altair : .altair ≤ fork) (i : Nat) (v : UInt64),
        (after.inactivityScores altair).data[i]? = some v →
          (state.inactivityScores altair).data[i]? = some v ∨ v = 0 := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  -- The steps before the operations write no score but a zero, and keep the registry or grow it.
  have before : BlockScored state run.input.result ∧ ScoreZero state run.input.result :=
    (OperationsInput.of_run run.input).step_of (fun s t => BlockScored s t ∧ ScoreZero s t)
      (fun s => ⟨BlockScored.refl s, ScoreZero.refl s⟩)
      (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
      (fun _ ok => ⟨(fixedZ_processParentExecutionPayload (index := 0) ok).1.2.2.2.2.2,
        (fixedZ_processParentExecutionPayload (index := 0) ok).2⟩)
      (fun ok => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
        exact ⟨BlockScored.of_eq rfl rfl, ScoreZero.of_scores rfl⟩)
      (fun _ ok => ⟨(fixedZ_processBlockExecution (index := 0) ok).1.2.2.2.2.2,
        (fixedZ_processBlockExecution (index := 0) ok).2⟩)
      (fun ok => by
        obtain ⟨_, rfl⟩ := processRandao_eq ok
        exact ⟨BlockScored.of_eq rfl rfl, ScoreZero.of_scores rfl⟩)
      (fun _ ok => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
        rw [← rest]
        exact ⟨BlockScored.of_eq rfl rfl, ScoreZero.of_scores rfl⟩)
  refine ⟨fun index inside => ?_, fun later i v found => ?_⟩
  · -- From Altair the sync aggregate changes only the balances.
    have synced : BlockScored run.operated run.result :=
      run.syncedStep_of BlockScored BlockScored.refl fun _ synced => by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
        exact BlockScored.of_eq rfl rfl
    exact ((before.1.trans (fixed_processOperations run.operatedOk).2.2.2.2).trans synced).2 index
      inside
  · -- A new validator takes the score zero, and no other step writes a score.
    have synced : ScoreZero run.operated run.result :=
      run.syncedStep_of ScoreZero ScoreZero.refl fun _ synced => by
        obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
        exact ScoreZero.of_scores rfl
    exact (before.2.trans ((fixedZ_processOperations run.operatedOk).2.trans synced)) later i v
      found

/-- A block keeps the inactivity score at each position of the registry before it.

This holds when the block succeeds.

Before Altair there are no scores.

A new validator takes the position at the end of the registry, so it moves no earlier score. -/
theorem scoreKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) {index : Nat}
    (inside : index < state.validators.data.size) : ScoreKept index state after :=
  (scoresKept_processBlock computed).1 index inside

/-! ## The proposer through the steps of a block -/

/-- A proposer slashing keeps what the proposer of the slot reads. -/
private theorem steady_processProposerSlashing {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    Steady state after := by
  have slashed := slashValidator_of_processProposerSlashing computed
  exact steady_slashValidator slashed

/-- An attester slashing keeps what the proposer of the slot reads. -/
private theorem steady_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    Steady state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  exact foldlM_slashIfSlashable_rel Steady Steady.refl .trans
    (fun _ _ slashed => steady_slashValidator slashed) folded

/-- An attestation keeps what the proposer of the slot reads. -/
private theorem steady_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    Steady state after :=
  Steady.of_validators (fixed_processAttestation computed).1
    (congrArg (·.data) (processAttestation_registry computed).1)

/-- A deposit of a block keeps what the proposer of the slot reads. -/
private theorem steady_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    Steady state after :=
  Steady.of_parts (fixed_processDeposit computed).1 (activeStep_processDeposit computed)
    (effectiveKept_processDeposit computed) (frame_processDeposit computed).registryGrows

/-- The operations of a block keep the proposer of the slot and the current sync committee.

The mixes must span more than the seed lookahead plus two epochs. -/
theorem processOperations_proposer
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    getBeaconProposerIndex after = getBeaconProposerIndex state ∧
      after.currentSyncCommittee = state.currentSyncCommittee := by
  obtain ⟨_, _, _, proposersOk, attestersOk, attestedOk, rest⟩ :=
    processOperations_folds_of Steady Steady.refl Steady.trans steady_processDeposit
      (fun ok => (kept_processVoluntaryExit (index := 0) ok).2.1)
      (fun ok => (kept_processBlsToExecutionChange (index := 0) ok).2.1)
      (fun ok => (kept_processExecutionRequests (index := 0) ok).2.1) computed
  have steady : Steady state after :=
    (foldlM_ok_rel Steady Steady.refl Steady.trans
      (fun _ _ _ ok => steady_processProposerSlashing ok) proposersOk).trans <|
    (foldlM_ok_rel Steady Steady.refl Steady.trans
      (fun _ _ _ ok => steady_processAttesterSlashing ok) attestersOk).trans <|
    (foldlM_ok_rel Steady Steady.refl Steady.trans
      (fun _ _ _ ok => steady_processAttestation ok) attestedOk).trans rest
  exact ⟨Steady.proposer apart steady, steady.1.2.2⟩

/-- The steps of a block before its operations end at a state whose proposer is that of the block.

They keep the current sync committee, and keep each balance from rising.

The mixes must span more than the seed lookahead plus two epochs. -/
theorem operationsInput_proposer
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {block : BeaconBlock preset fork} {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input) :
    getBeaconProposerIndex input = .ok block.proposerIndex ∧
      input.currentSyncCommittee = state.currentSyncCommittee ∧
      ∀ index, BalanceDown index state input := by
  obtain ⟨run, rfl⟩ := started.exists_run
  -- From Gloas the payload of the parent runs first, and keeps the fields.
  have paid : (∀ index, BalanceDown index state run.parented) ∧
      BlockFixed state run.parented := by
    by_cases gloas : .glamsterdam ≤ fork
    · have paidOk := run.parentedOk gloas
      exact ⟨fun index => (down_processParentExecutionPayload (index := index) paidOk).1,
        (down_processParentExecutionPayload (index := 0) paidOk).2⟩
    · rw [run.parentedBefore (Nat.lt_of_not_le gloas)]
      exact ⟨fun index => BalanceDown.refl _ _, BlockFixed.refl _⟩
  -- The header reads the proposer of the block, and the later steps keep it.
  have read := processBlockHeader_proposer run.headedOk
  have before : ∀ index, Kept index run.parented run.result := by
    intro index
    refine (kept_processBlockHeader run.headedOk).trans (Kept.trans ?_
      ((kept_processRandao run.revealedOk).trans ?_))
    · by_cases bellatrix : .bellatrix ≤ fork
      · exact kept_processBlockExecution (run.executedOk bellatrix)
      · rw [run.executedBefore (Nat.lt_of_not_le bellatrix)]
        exact Kept.refl _ _
    · by_cases early : fork < .hegota
      · exact kept_processEth1Data (run.votedOk early)
      · rw [StateBeforeOperationsRun.result, run.votedSkipped (Nat.le_of_not_lt early)]
        exact Kept.refl _ _
  exact ⟨(Steady.proposer apart (before 0).2.1).trans read,
    (before 0).2.1.1.2.2.trans paid.2.2.2.1, fun index => (paid.1 index).trans (before index).1⟩

/-- A proposer slashing raises no balance other than the proposer's, and keeps the proposer.

The mixes must span more than the seed lookahead plus two epochs. -/
theorem processProposerSlashing_balanceDown {slashing : ProposerSlashing _}
    {proposer : ValidatorIndex}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (computed : processProposerSlashing config checks state slashing = .ok after)
    (read : getBeaconProposerIndex state = .ok proposer) {index : Nat}
    (other : proposer.toNat ≠ index) :
    BalanceDown index state after ∧ getBeaconProposerIndex after = getBeaconProposerIndex state :=
  have kept := kept_processProposerSlashing apart computed read other
  ⟨kept.1, Steady.proposer apart kept.2.1⟩

/-- An attester slashing raises no balance other than the proposer's, and keeps the proposer.

The mixes must span more than the seed lookahead plus two epochs. -/
theorem processAttesterSlashing_balanceDown {slashing : AttesterSlashing preset fork}
    {proposer : ValidatorIndex}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (computed : processAttesterSlashing config checks state slashing = .ok after)
    (read : getBeaconProposerIndex state = .ok proposer) {index : Nat}
    (other : proposer.toNat ≠ index) :
    BalanceDown index state after ∧ getBeaconProposerIndex after = getBeaconProposerIndex state :=
  have kept := kept_processAttesterSlashing apart computed read other
  ⟨kept.1, Steady.proposer apart kept.2.1⟩

/-- An attestation raises no balance other than the proposer's, and keeps the proposer.

The mixes must span more than the seed lookahead plus two epochs. -/
theorem processAttestation_balanceDown {attestation : Attestation preset fork} {parentSlot : Slot}
    {proposer : ValidatorIndex}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (computed : processAttestation config checks state parentSlot attestation = .ok after)
    (read : getBeaconProposerIndex state = .ok proposer) {index : Nat}
    (other : proposer.toNat ≠ index) :
    BalanceDown index state after ∧ getBeaconProposerIndex after = getBeaconProposerIndex state :=
  have kept := kept_processAttestation computed read other
  ⟨kept.1, Steady.proposer apart kept.2.1⟩

/-! ## What a slashing pays the proposer -/

/-- A slashing keeps the slot and the proposer of the slot.

The mixes must span more than the seed lookahead plus two epochs. -/
theorem slashValidator_slot_proposer {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    after.slot = state.slot ∧ getBeaconProposerIndex after = getBeaconProposerIndex state :=
  have steady := steady_slashValidator computed
  ⟨steady.1.1, Steady.proposer apart steady⟩

/-- A slashing with no whistleblower pays the proposer the whole whistleblower reward. -/
theorem balance_slashValidator_proposer {slashedIndex proposer : ValidatorIndex}
    {validator : Validator} {balance : Gwei}
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- Slashing the validator at `slashedIndex`, with no whistleblower, takes `state` to `after`.
    (computed : slashValidator config state slashedIndex none = .ok after)
    -- The proposer of the slot is read.
    (read : getBeaconProposerIndex state = .ok proposer)
    -- The slashed validator is `validator`.
    (found : getValidator state slashedIndex = .ok validator)
    -- The slashed validator is not the proposer.
    (other : slashedIndex.toNat ≠ proposer.toNat)
    -- The balance of the proposer before is `balance`.
    (held : state.balances.data[proposer.toNat]? = some balance) :
    -- The whistleblower reward of the slashed validator is `reward`.
    ∃ reward paid, whistleblowerReward preset fork validator = .ok reward ∧
      -- The balance of the proposer after is `paid`.
      after.balances.data[proposer.toNat]? = some paid ∧
      -- It is the balance before plus the whole reward.
      paid.toNat = balance.toNat + reward.toNat := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  -- The slashing reads the proposer of the slot, since the steps after that read keep it.
  have cancelled : Steady run.whistleblowerPaid after := by
    rw [done, run.result_writes]
    exact Steady.of_validators BlockFixed.of_eq rfl
  have same : run.proposer = proposer := by
    have kept := (Steady.proposer apart (steady_slashValidator computed)).trans read
    rw [Steady.proposer apart cancelled,
      getBeaconProposerIndex_increaseBalance run.whistleblowerPaidOk,
      getBeaconProposerIndex_increaseBalance run.raisedOk, run.proposerOk] at kept
    exact Except.ok.inj kept
  -- The penalty falls on the slashed validator, and the proposer earns its share, then the rest.
  have bound := proposerShare_le (run.proposerShare_ok found)
  obtain ⟨paid, paidAt, paidValue⟩ := run.balance_result found held
  refine ⟨_, paid, whistleblowerReward_eq_ok_iff.mpr ⟨run.rewardQuotient, rfl⟩,
    by rw [done]; exact paidAt, ?_⟩
  simp only [other, Option.getD_none, same, ↓reduceIte] at paidValue
  omega

end EthLib.Consensus
