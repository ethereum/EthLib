module

public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.Transition.EffectiveKept

/-!
# Proofs: when slashing one validator succeeds

Slashing a validator starts its exit, marks it slashed and adds to the slashed balance of the epoch.

It then debits the validator a first penalty and credits the whistleblower reward.

Each of those steps can fail on checked arithmetic or on a read outside the registry.

With the proposer as whistleblower, a room on the state excludes each failure except a zero divisor.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork}

/-- The quotients of the penalty and of the rewards of a slashing at a fork are not zero.

The quotient of the proposer reward counts only before Altair. -/
structure Preset.SlashingDivisorsPositive (preset : Preset) (fork : Fork) : Prop where
  /-- The first penalty divides the effective balance by this quotient. -/
  penalty : (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT ≠ 0
  /-- The whistleblower reward divides it by this quotient. -/
  reward : (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT ≠ 0
  /-- Before Altair, the proposer share divides that reward by this quotient. -/
  share : fork < .altair → preset.PROPOSER_REWARD_QUOTIENT ≠ 0

/-- Each divisor of a slashing is positive in the mainnet preset. -/
theorem Preset.slashingDivisorsPositive_mainnet (fork : Fork) :
    Preset.mainnet.SlashingDivisorsPositive fork := by
  constructor <;> cases fork <;> decide

/-- Each divisor of a slashing is positive in the minimal preset. -/
theorem Preset.slashingDivisorsPositive_minimal (fork : Fork) :
    Preset.minimal.SlashingDivisorsPositive fork := by
  constructor <;> cases fork <;> decide

/-- The room a state has for slashing one validator, with the proposer as whistleblower.

With divisors that are not zero, and `validator` at the index, it is enough for slashing to succeed.

It is not the least room that slashing needs. -/
structure SlashRoom (config : Config) (state : BeaconState preset fork) (validator : Validator)
    (index : ValidatorIndex) : Prop where
  /-- Starting the validator's exit succeeds. -/
  exit : ∃ exited, initiateValidatorExit config state index = .ok exited
  /-- The epoch has room for the slashings vector. -/
  window : (getCurrentEpoch state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat < 2 ^ 64
  /-- The slashings vector has a nonzero length. -/
  vector : preset.EPOCHS_PER_SLASHINGS_VECTOR ≠ 0
  /-- The slashed balance of the epoch has room for the effective balance. -/
  slashed : ∀ amount, readCircular state.slashings.elements (getCurrentEpoch state) = .ok amount →
    amount.toNat + validator.effectiveBalance.toNat < 2 ^ 64
  /-- From Altair, the whistleblower reward times the proposer weight fits in 64 bits. -/
  reward : .altair ≤ fork → (validator.effectiveBalance /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat * PROPOSER_WEIGHT.toNat < 2 ^ 64
  /-- The proposer lookup succeeds, and its balance has room for the effective balance. -/
  proposer : ∃ p b, getBeaconProposerIndex state = .ok p ∧ getBalance state p = .ok b ∧
    b.toNat + validator.effectiveBalance.toNat < 2 ^ 64
  /-- The validator has a balance. -/
  balance : ∃ b, getBalance state index = .ok b

/-- The first steps of a slashing succeed, so it goes on from the penalty.

The debit of any penalty succeeds too, and keeps the read of the proposer. -/
private theorem slashValidator_eq_from_penalty {config : Config}
    {state exited : BeaconState preset fork} {index : ValidatorIndex} {validator : Validator}
    {amount balance : Gwei}
    -- The slashed validator is `validator`.
    (found : getValidator state index = .ok validator)
    -- Its balance is `balance`.
    (balanceOk : getBalance state index = .ok balance)
    -- Starting its exit succeeds.
    (exitOk : initiateValidatorExit config state index = .ok exited)
    -- The epoch has room for the slashings vector.
    (window : (getCurrentEpoch state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat < 2 ^ 64)
    -- The slashed balance of the epoch is `amount`.
    (amountOk : readCircular state.slashings.elements (getCurrentEpoch state) = .ok amount)
    -- It has room for the effective balance.
    (room : amount.toNat + validator.effectiveBalance.toNat < 2 ^ 64) :
    -- Some state `marked` holds the validator marked as slashed, and its slashed balance.
    ∃ marked : BeaconState preset fork,
      -- Its balances are those of the state.
      marked.balances = state.balances ∧
      -- The debit of any penalty succeeds, and the read of the proposer is that of the state.
      (∀ penalty, ∃ lowered, decreaseBalance marked index penalty = .ok lowered ∧
        getBeaconProposerIndex lowered = getBeaconProposerIndex state) ∧
      -- For any whistleblower, the slashing is what follows on `marked`.
      ∀ whistleblowerIndex, slashValidator config state index whistleblowerIndex = do
        -- The validator pays the first penalty.
        let penalty ← liftArith (divChecked validator.effectiveBalance
          (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT)
        let lowered ← decreaseBalance marked index penalty
        -- The proposer earns its share of the reward, and the whistleblower the rest.
        let proposer ← getBeaconProposerIndex lowered
        let reward ← whistleblowerReward preset fork validator
        let share ← proposerShare preset fork reward
        let raised ← increaseBalance lowered proposer share
        let last ← increaseBalance raised (whistleblowerIndex.getD proposer) (reward - share)
        -- From Gloas the pending builder payments of the validator are cancelled.
        return if gloas : .glamsterdam ≤ fork then cancelProposerPayments last gloas index
          else last := by
  -- A buffer that has an entry is not empty.
  have : NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat := ⟨fun zero => by
    have empty : preset.EPOCHS_PER_SLASHINGS_VECTOR = 0 := UInt64.toNat_inj.mp zero
    simp [readCircular, empty] at amountOk⟩
  -- The exit keeps the balances, the slashed balances and the effective balance.
  obtain ⟨exitBalances, -, -, current, currentOk, sameEffective⟩ :=
    effectiveBalance_initiateValidatorExit found exitOk
  have inside : index.toNat < exited.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp currentOk)).1
  -- The withdrawable epoch fits, and the mark is written inside the registry.
  have windowOk := addChecked_of_lt window
  let marked := exited.putValidator index.toNat inside
    { current with
      slashed := true
      withdrawableEpoch := max current.withdrawableEpoch
        (getCurrentEpoch state + preset.EPOCHS_PER_SLASHINGS_VECTOR) }
  have markedOk : exited.setValidator index
      { current with
        slashed := true
        withdrawableEpoch := max current.withdrawableEpoch
          (getCurrentEpoch state + preset.EPOCHS_PER_SLASHINGS_VECTOR) } = .ok marked := by
    simp [BeaconState.setValidator, inside, marked]
  -- The slashed balance of the epoch has room for the effective balance.
  have amountOk' : readCircular marked.slashings.elements (getCurrentEpoch state) = .ok amount := by
    simpa [marked, BeaconState.putValidator, slashings_initiateValidatorExit exitOk] using amountOk
  have totalOk := addChecked_of_lt room
  obtain ⟨slashings, slashingsOk⟩ := writeCircularRooted_total marked.slashings
    (getCurrentEpoch state) (amount + validator.effectiveBalance)
  have balancesSame : ({ marked with slashings } : BeaconState preset fork).balances =
      state.balances := by
    simpa [marked, BeaconState.putValidator] using exitBalances
  refine ⟨{ marked with slashings }, balancesSame, fun penalty => ?_, fun whistleblowerIndex => ?_⟩
  · -- The debit reads the balance of the validator, which the steps before it keep.
    rw [getBalance_eq_ok_iff, ← balancesSame] at balanceOk
    have loweredOk := (decreaseBalance_eq_ok_iff (delta := penalty)).mpr
      ⟨(Array.getElem?_eq_some_iff.mp balanceOk).1, rfl⟩
    exact ⟨_, loweredOk, getBeaconProposerIndex_slashDebit (StepKeeps.refl state)
      (PayloadInputs.refl state) (EffectiveKept.refl state) exitOk currentOk markedOk loweredOk⟩
  -- The reward reads only the effective balance, which the exit keeps.
  have sameReward : whistleblowerReward preset fork current =
      whistleblowerReward preset fork validator := by
    rw [whistleblowerReward, whistleblowerReward, sameEffective]
  simp only [slashValidator, exitOk, currentOk, windowOk, markedOk, amountOk', liftArith,
    Except.mapError, ok_bind]
  simp only [sameEffective, totalOk, slashingsOk, sameReward, ok_bind]

/-- With positive divisors and room on the state, slashing a validator succeeds.

The proposer is the whistleblower. -/
theorem slashValidator_total_of_room {config : Config} {state : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (divisors : preset.SlashingDivisorsPositive fork)
    (found : getValidator state index = .ok validator)
    (room : SlashRoom config state validator index) :
    ∃ after, slashValidator config state index = .ok after := by
  have : NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat :=
    ⟨fun zero => room.vector (UInt64.toNat_inj.mp zero)⟩
  obtain ⟨exited, exitOk⟩ := room.exit
  obtain ⟨amount, amountOk⟩ := readCircular_total state.slashings.elements (getCurrentEpoch state)
  obtain ⟨balance, balanceOk⟩ := room.balance
  obtain ⟨marked, balancesSame, debit, steps⟩ := slashValidator_eq_from_penalty found balanceOk
    exitOk room.window amountOk (room.slashed amount amountOk)
  obtain ⟨lowered, loweredOk, proposerSame⟩ := debit
    (validator.effectiveBalance / (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT)
  -- The balance of the proposer after the debit is at most its balance in the state.
  obtain ⟨proposer, proposerBalance, proposerOk, proposerBalanceOk, proposerRoom⟩ := room.proposer
  rw [getBalance_eq_ok_iff, ← balancesSame] at proposerBalanceOk
  obtain ⟨debited, debitedAt, debitedValue⟩ := balance_decreaseBalance loweredOk proposerBalanceOk
  have debitedLe : debited.toNat ≤ proposerBalance.toNat := by
    split at debitedValue <;> omega
  -- The share of the proposer is at most the reward, which is at most the effective balance.
  let reward := validator.effectiveBalance / (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT
  have rewardOk : whistleblowerReward preset fork validator = .ok reward :=
    whistleblowerReward_eq_ok_iff.mpr ⟨divisors.reward, rfl⟩
  have rewardLe : reward.toNat ≤ validator.effectiveBalance.toNat := by
    rw [UInt64.toNat_div]
    exact Nat.div_le_self _ _
  obtain ⟨share, shareOk⟩ : ∃ share, proposerShare preset fork reward = .ok share := by
    simp only [proposerShare_eq_ok_iff]
    split
    · rename_i altair
      exact ⟨UInt64.ofNat (reward.toNat / 8), room.reward altair,
        UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) reward.toNat_lt)⟩
    · rename_i before
      exact ⟨reward / preset.PROPOSER_REWARD_QUOTIENT, divisors.share (Nat.lt_of_not_le before),
        UInt64.toNat_div _ _⟩
  have shareLe := proposerShare_le shareOk
  -- Both credits go to the proposer and sum to the reward.
  obtain ⟨proposerInside, debitedIs⟩ := Array.getElem?_eq_some_iff.mp debitedAt
  obtain ⟨raised, raisedOk⟩ : ∃ raised, increaseBalance lowered proposer share = .ok raised :=
    ⟨_, increaseBalance_eq_ok_iff.mpr ⟨proposerInside, by rw [debitedIs]; omega, rfl⟩⟩
  obtain ⟨credited, creditedAt, creditedValue⟩ := balance_increaseBalance raisedOk debitedAt
  obtain ⟨creditedInside, creditedIs⟩ := Array.getElem?_eq_some_iff.mp creditedAt
  have restValue : (reward - share).toNat = reward.toNat - share.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr shareLe)
  obtain ⟨last, lastOk⟩ : ∃ last, increaseBalance raised proposer (reward - share) = .ok last :=
    ⟨_, increaseBalance_eq_ok_iff.mpr ⟨creditedInside, by
      rw [creditedIs, creditedValue, restValue, ite_eq_left rfl]
      omega, rfl⟩⟩
  rw [steps]
  simp only [divChecked, divisors.penalty, ↓reduceIte, loweredOk, proposerSame,
    proposerOk, rewardOk, shareOk, raisedOk, Option.getD_none, lastOk, liftArith, Except.mapError,
    ok_bind]
  exact ⟨_, rfl⟩

/-- When a slashing reaches its divisions, it divides by zero exactly when a divisor is zero.

The premises cover the steps before the last division, for any whistleblower.

A later step can fail too, but with another error. -/
theorem slashValidator_eq_divisionByZero_iff_of_steps {config : Config}
    {state exited : BeaconState preset fork} {index proposer : ValidatorIndex}
    {validator : Validator} {amount balance : Gwei}
    {whistleblowerIndex : Option ValidatorIndex}
    -- The slashed validator is `validator`.
    (found : getValidator state index = .ok validator)
    -- Its balance is `balance`, so the debit succeeds.
    (balanceOk : getBalance state index = .ok balance)
    -- Starting its exit succeeds, so the churn quotient is not zero where the exit divides by it.
    (exitOk : initiateValidatorExit config state index = .ok exited)
    -- The epoch has room for the slashings vector.
    (window : (getCurrentEpoch state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat < 2 ^ 64)
    -- The slashed balance of the epoch is `amount`, so the slashings vector is not empty.
    (amountOk : readCircular state.slashings.elements (getCurrentEpoch state) = .ok amount)
    -- It has room for the effective balance.
    (room : amount.toNat + validator.effectiveBalance.toNat < 2 ^ 64)
    -- The proposer of the slot is `proposer`.
    (proposerOk : getBeaconProposerIndex state = .ok proposer) :
    -- The slashing fails with a division by zero exactly when a quotient below is zero.
    slashValidator config state index whistleblowerIndex = .error (.arith .divisionByZero) ↔
      -- The first penalty divides by its quotient.
      (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT = 0 ∨
        -- The whistleblower reward divides by its quotient.
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT = 0 ∨
        -- Before Altair, the proposer share divides by the quotient of the proposer reward.
        (fork < .altair ∧ preset.PROPOSER_REWARD_QUOTIENT = 0) := by
  obtain ⟨marked, -, debit, steps⟩ :=
    slashValidator_eq_from_penalty found balanceOk exitOk window amountOk room
  rw [steps]
  -- A zero penalty quotient gives the first failure.
  by_cases penalty : (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT = 0
  · simp [divChecked, penalty, liftArith, Except.mapError, bind, Except.bind]
  -- Otherwise the debit and the read of the proposer succeed.
  obtain ⟨lowered, loweredOk, proposerSame⟩ := debit
    (validator.effectiveBalance / (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT)
  simp only [divChecked, penalty, ↓reduceIte, loweredOk, proposerSame, proposerOk, liftArith,
    Except.mapError, ok_bind, false_or]
  -- Next comes the quotient of the reward.
  by_cases reward : (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT = 0
  · simp [whistleblowerReward, divChecked, reward, liftArith, Except.mapError, bind, Except.bind]
  rw [whistleblowerReward_eq_ok_iff.mpr ⟨reward, rfl⟩, ok_bind, bind_eq_error_iff,
    proposerShare_eq_divisionByZero_iff]
  simp only [reward, false_or, or_iff_left_iff_imp]
  -- After the share, only the two credits can fail, and neither divides.
  rintro ⟨_, -, failed⟩
  rcases bind_eq_error_iff.mp failed with failed | ⟨_, -, failed⟩
  · exact (increaseBalance_ne_divisionByZero failed).elim
  · rcases bind_eq_error_iff.mp failed with failed | ⟨_, -, failed⟩
    · exact (increaseBalance_ne_divisionByZero failed).elim
    · cases failed

/-- The steps from the operations of a block to the turn of an attester slashing keep three things.

They keep the frame, activity and the proposer read, which may fail on both states.

The turn is the state that the steps before that attester slashing reach. -/
theorem slashingTurn_kept {config : Config} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {state turn : BeaconState preset fork}
    {block : BeaconBlock preset fork} {j : Nat}
    (turned : SlashingTurn config checks engine state block j turn) :
    ∃ input, OperationsInput config checks engine state block input ∧ Frame input turn ∧
      StepKeeps input turn ∧ getBeaconProposerIndex turn = getBeaconProposerIndex input := by
  obtain ⟨input, proposed, started, proposersOk, attestersOk⟩ := turned
  rw [← Array.foldlM_toList] at proposersOk
  -- Each slashing keeps the frame, the payload inputs, activity and the effective balances.
  let Keeps (a b : BeaconState preset fork) : Prop :=
    Frame a b ∧ PayloadInputs a b ∧ StepKeeps a b ∧ EffectiveKept a b
  have trans {a b c : BeaconState preset fork} (one : Keeps a b) (two : Keeps b c) : Keeps a c :=
    ⟨one.1.trans two.1, one.2.1.trans two.2.1, one.2.2.1.trans two.2.2.1,
      EffectiveKept.trans one.2.2.2 two.2.2.2 one.2.2.1.1⟩
  have proposedKeeps : Keeps input proposed :=
    foldlM_ok_rel Keeps
      (fun s => ⟨Frame.refl s, PayloadInputs.refl s, StepKeeps.refl s, EffectiveKept.refl s⟩)
      trans (fun _ _ _ ok =>
      ⟨(frame_processProposerSlashing ok).toFrame, payloadInputs_processProposerSlashing ok,
        stepKeeps_processProposerSlashing ok, effectiveKept_proposerSlashing ok⟩) proposersOk
  have turnKeeps : Keeps input turn :=
    foldlM_ok_invariant (Keeps input) (fun _ _ _ before ok => trans before
      ⟨(frame_processAttesterSlashing ok).toFrame, payloadInputs_processAttesterSlashing ok,
        stepKeeps_processAttesterSlashing ok, effectiveKept_attesterSlashing ok⟩)
      proposedKeeps attestersOk
  -- Those four things fix the proposer.
  exact ⟨input, started, turnKeeps.1, turnKeeps.2.2.1,
    getBeaconProposerIndex_of_kept turnKeeps.2.2.1 turnKeeps.2.1 turnKeeps.2.2.2⟩

/-- The state that a block reaches among its attester slashings has the keys before the block. -/
theorem SlashingTurn.validatorKeys_eq {config : Config}
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {state turn : BeaconState preset fork} {block : BeaconBlock preset fork} {j : Nat}
    -- The block reaches `turn` after its proposer slashings and first `j` attester slashings.
    (turned : SlashingTurn config checks engine state block j turn) :
    -- `turn` has the keys of `state`.
    validatorKeys turn = validatorKeys state := by
  obtain ⟨input, proposed, started, proposersOk, slashingsOk⟩ := turned
  rw [← Array.foldlM_toList] at proposersOk
  have frame := (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
    proposersOk).trans
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processAttesterSlashing ok) slashingsOk)
  have sizes := SameSizes.trans
    (foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
      (fun _ _ _ ok => sameSizes_processProposerSlashing ok) proposersOk)
    (foldlM_ok_rel SameSizes SameSizes.refl SameSizes.trans
      (fun _ _ _ ok => sameSizes_processAttesterSlashing ok) slashingsOk)
  exact (validatorKeys_eq_of_prefix_size frame.pubkeysPrefix sizes.1).trans
    (validatorKeys_eq_of_prefix_size (frame_operationsInput started).pubkeysPrefix
      started.validators_size_eq)

end EthLib.Consensus
