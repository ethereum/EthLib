module

public import EthLib.Consensus.Proofs.Transition.AttesterSlashingEpoch
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
public import EthLib.Consensus.Proofs.Transition.Totality.SlashValidator
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Transition.BuilderRequests

/-!
# Proofs: PQ attester and proposer slashing acceptance

An attester slashing of valid attestations slashes its slashable common voters in order.

From Glamsterdam, pre-state room for all slashed voters lets the attester slashing succeed.

From PQ, one double vote or double proposal with verifying leanXMSS checks is slashed.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Base.Uint64 Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state s after : BeaconState preset fork} {index other : ValidatorIndex} {validator : Validator}
  {bound : Nat}

/-! ## Common helpers -/

private theorem ensure_pos {ε : Type} {condition : Prop} [Decidable condition] {error : ε}
    (holds : condition) : ensure condition error = .ok () :=
  ite_eq_left holds

private theorem ok_bind {ε α β : Type} (a : α) (next : α → Except ε β) :
    (Except.ok a >>= next) = next a :=
  rfl

private theorem liftAccessor_eq_ok {α : Type} (a : α) : liftAccessor (.ok a) = .ok a :=
  rfl

private theorem liftSsz_eq_ok {α : Type} (a : α) : liftSsz (.ok a) = .ok a :=
  rfl

private theorem slashValidatorRun_fields (run : SlashValidatorRun config s index none) :
    run.result.validators = run.marked.validators ∧
      run.result.earliestExitEpoch = run.marked.earliestExitEpoch ∧
      run.result.exitBalanceToConsume = run.marked.exitBalanceToConsume ∧
      run.result.slashings = run.slashings := by
  obtain ⟨_, lowered⟩ := decreaseBalance_eq_ok_iff.mp run.loweredOk
  have whole := run.result_writes.trans (congrArg run.writes.apply
    ((increaseBalance_frame run.lastOk).trans
      (congrArg (fun t : BeaconState preset fork => { t with balances := run.last.balances })
        ((increaseBalance_frame run.raisedOk).trans
          (congrArg (fun t : BeaconState preset fork => { t with balances := run.raised.balances })
            lowered)))))
  exact ⟨congrArg (·.validators) whole, congrArg (·.earliestExitEpoch) whole,
    congrArg (·.exitBalanceToConsume) whole, congrArg (·.slashings) whole⟩

private theorem getValidator_slashValidator_of_ne
    (ok : slashValidator config s index = .ok after) (distinct : other ≠ index) :
    getValidator after other = getValidator s other := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  rw [getValidator_of_validators_eq (slashValidatorRun_fields run).1,
    getValidator_setValidator_of_ne run.markedOk distinct]
  obtain ⟨_, _, ⟨_, same⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok run.exitedOk
  · rw [same]
  · rw [getValidator_setValidator_of_ne set distinct]
    exact getValidator_of_validators_eq (exitQueue_validators_removed queue).1 other

private theorem getCurrentEpoch_slashValidator (ok : slashValidator config s index = .ok after) :
    getCurrentEpoch after = getCurrentEpoch s :=
  congrArg (computeEpochAtSlot preset) (payloadInputs_slashValidator ok).slot

private theorem slashIfSlashable_eq_of_getValidator {flag : Bool}
    (found : getValidator s index = .ok validator) :
    slashIfSlashable config (s, flag) index =
      if isSlashableValidator validator (getCurrentEpoch s) = true then
        (liftAccessor (slashValidator config s index) >>= fun after => pure (after, true))
      else pure (s, flag) := by
  delta slashIfSlashable
  dsimp only
  rw [found, liftAccessor_eq_ok, ok_bind]

/-! ## Multi-voter attester slashing fold -/

private theorem fold_slashIfSlashable_eq {marks : ValidatorIndex → Bool} :
    ∀ (indices : List ValidatorIndex) (s : BeaconState preset fork) (flag : Bool),
      indices.Pairwise (· < ·) → getCurrentEpoch s = getCurrentEpoch state →
      (∀ index ∈ indices, ∃ validator, getValidator s index = .ok validator ∧
        marks index = isSlashableValidator validator (getCurrentEpoch state)) →
      indices.foldlM (slashIfSlashable config) (s, flag) =
        (liftAccessor ((indices.filter marks).foldlM (fun s index => slashValidator config s index)
          s) >>= fun after => pure (after, flag || indices.any marks))
  | [], s, flag, _, _, _ => by
    simp only [List.filter_nil, List.foldlM_nil, List.any_nil, Bool.or_false]
    rfl
  | index :: rest, s, flag, sorted, epoch, read => by
    obtain ⟨above, sorted⟩ := List.pairwise_cons.mp sorted
    obtain ⟨validator, found, marked⟩ := read index List.mem_cons_self
    have later := fun other member => read other (List.mem_cons_of_mem index member)
    rw [← epoch] at marked
    by_cases slashable : isSlashableValidator validator (getCurrentEpoch s) = true
    · rw [slashable] at marked
      rw [List.foldlM_cons, slashIfSlashable_eq_of_getValidator found, ite_eq_left slashable,
        List.filter_cons_of_pos marked, List.foldlM_cons, List.any_cons, marked, Bool.true_or,
        Bool.or_true]
      cases ok : slashValidator config s index with
      | error _ => rfl
      | ok after =>
        have step := fold_slashIfSlashable_eq rest after true sorted
          ((getCurrentEpoch_slashValidator ok).trans epoch) fun other member => by
            obtain ⟨record, kept, mark⟩ := later other member
            have distinct : other ≠ index := by
              rintro rfl
              exact absurd (UInt64.lt_iff_toNat_lt.mp (above other member)) (Nat.lt_irrefl _)
            exact ⟨record, (getValidator_slashValidator_of_ne ok distinct).trans kept, mark⟩
        rw [Bool.true_or] at step
        exact step
    · have unmarked : ¬marks index = true := fun set => slashable (marked ▸ set)
      rw [List.foldlM_cons, slashIfSlashable_eq_of_getValidator found, ite_eq_right slashable,
        List.filter_cons_of_neg unmarked, List.any_cons, Bool.eq_false_iff.mpr unmarked,
        Bool.false_or]
      exact fold_slashIfSlashable_eq rest s flag sorted epoch later

/-- An attester slashing of two valid attestations equals the fold over slashable common voters.

Voters already slashed, not yet active, or withdrawable are skipped.

No room is assumed, so both sides fail together on arithmetic or missing state. -/
theorem processAttesterSlashing_eq_foldlM_slashValidator
    {slashing : AttesterSlashing preset fork} {marks : ValidatorIndex → Bool}
    (conflict :
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    (valid1 : isValidIndexedAttestation config checks state slashing.attestation1 = .ok true)
    (valid2 : isValidIndexedAttestation config checks state slashing.attestation2 = .ok true)
    (marked : ∀ index ∈ slashingIndices slashing, ∃ validator,
      getValidator state index = .ok validator ∧
        marks index = isSlashableValidator validator (getCurrentEpoch state))
    (some : ∃ index ∈ slashingIndices slashing, marks index = true) :
    processAttesterSlashing config checks state slashing =
      liftAccessor (((slashingIndices slashing).filter marks).foldlM
        (fun s index => slashValidator config s index) state) := by
  delta processAttesterSlashing
  dsimp only
  rw [ensure_pos conflict, ok_bind, valid1, ok_bind, ensure_pos rfl, ok_bind, valid2, ok_bind,
    ensure_pos rfl, ok_bind,
    fold_slashIfSlashable_eq (slashingIndices slashing) state false (sortedSet_sorted _) rfl
      marked, Bool.false_or, List.any_eq_true.mpr some]
  cases ((slashingIndices slashing).filter marks).foldlM
    (fun s index => slashValidator config s index) state <;> rfl

/-! ## Multi-voter room and totality -/

private def owedExitCost (preset : Preset) (validator : Validator) : Nat :=
  if validator.exitEpoch = FAR_FUTURE_EPOCH then
    validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1
  else 0

private theorem sum_filter_map {α : Type} (test : α → Prop) [DecidablePred test]
    (value : α → Nat) :
    ∀ items : List α, ((items.filter fun item => decide (test item)).map value).sum =
      (items.map fun item => if test item then value item else 0).sum
  | [] => rfl
  | item :: items => by
    have rest := sum_filter_map test value items
    by_cases passes : test item <;> simp [passes, rest]

private theorem exitCost_eq_sum_owed (s : BeaconState preset fork) :
    exitCost preset s = (s.validators.data.toList.map (owedExitCost preset)).sum :=
  sum_filter_map (fun validator : Validator => validator.exitEpoch = FAR_FUTURE_EPOCH)
    (fun validator => validator.effectiveBalance.toNat /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) s.validators.data.toList

private theorem exitCost_setValidator {record : Validator} {cost : Nat}
    (found : getValidator s index = .ok validator)
    (set : s.setValidator index record = .ok after) (owes : owedExitCost preset record = cost) :
    exitCost preset after + owedExitCost preset validator = exitCost preset s + cost := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  obtain ⟨_, stored⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)
  have moved := sum_set_add (l := s.validators.data.toList.map (owedExitCost preset))
    (i := index.toNat) (by simpa using inside) (owedExitCost preset record)
  rw [exitCost_eq_sum_owed, exitCost_eq_sum_owed, ← owes, ← stored]
  simpa [BeaconState.putValidator, RootedForkList.data_set, List.map_set] using moved

private theorem exitsBelow_setValidator {record : Validator} {later : Nat}
    (set : s.setValidator index record = .ok after) (exits : ExitsBelow s later)
    (fits : record.exitEpoch ≠ FAR_FUTURE_EPOCH → record.exitEpoch.toNat ≤ later) :
    ExitsBelow after later := by
  obtain ⟨_, rfl⟩ := setValidator_ok set
  intro entry member finite
  simp only [BeaconState.putValidator, RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact exits entry old finite
  · exact fits finite

private theorem owedExitCost_le_exitCost (found : getValidator s index = .ok validator) :
    owedExitCost preset validator ≤ exitCost preset s := by
  rw [exitCost_eq_sum_owed]
  exact List.le_sum_of_mem (List.mem_map_of_mem
    (Array.mem_toList_iff.mpr (mem_of_getValidator found)))

private theorem churnQueue_le {earliest first churn left amount epoch rest : UInt64} {unit : Nat}
    (placed : churnQueue earliest first churn left amount = .ok (epoch, rest))
    (positive : 0 < unit) (least : unit ≤ churn.toNat) (earliestLe : earliest.toNat ≤ bound)
    (firstLe : first.toNat ≤ bound) :
    epoch.toNat ≤ bound + (amount.toNat / unit + 1) ∧
      rest.toNat ≤ max left.toNat churn.toNat := by
  obtain ⟨reached, spent, last⟩ := churnQueue_spend placed
  have top : (max earliest first).toNat = max earliest.toNat first.toNat := by
    rw [UInt64.max_def]
    split <;> rename_i order <;> simp only [UInt64.le_iff_toNat_le] at order <;> omega
  have available : (if earliest < max earliest first then churn else left).toNat ≤
      max left.toNat churn.toNat := by
    by_cases opened : earliest < max earliest first
    · rw [ite_eq_left opened]
      exact Nat.le_max_right _ _
    · rw [ite_eq_right opened]
      exact Nat.le_max_left _ _
  have reached := UInt64.le_iff_toNat_le.mp reached
  generalize max earliest first = opening at *
  generalize (if earliest < opening then churn else left).toNat = found at *
  have epochs : epoch.toNat - opening.toNat ≤ amount.toNat / unit + 1 ∧
      rest.toNat ≤ max left.toNat churn.toNat := by
    rcases last with rfl | below
    · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at spent
      exact ⟨by rw [Nat.sub_self]; exact Nat.zero_le _, by omega⟩
    · exact ⟨epochs_le_div_add_one positive least (by rw [spent]; exact Nat.le_add_left _ _)
        below, by omega⟩
  generalize amount.toNat / unit = steps at epochs ⊢
  exact ⟨by omega, epochs.2⟩

private theorem effectiveAt_of_getValidator (found : getValidator s index = .ok validator) :
    effectiveAt ⟨fork, s⟩ index.toNat = validator.effectiveBalance.toNat := by
  simp only [effectiveAt, getValidator_eq_ok_iff.mp found, Option.map_some, Option.getD_some]

/-- Pre-state room sufficient for slashing every validator in `indices` in order.

What a validator owes the exit queue sums to `exitCost`. -/
structure SlashingFoldRoom (config : Config) (electra : Fork.pectra ≤ fork)
    (s : BeaconState preset fork) (bound : Nat) (indices : List ValidatorIndex) : Prop where
  within : s.RegistryWithinLimit
  summed : effectiveBalanceSum s < 2 ^ 64
  inside : ∀ index ∈ indices, index.toNat < s.validators.data.size
  sizes : s.balances.data.size = s.validators.data.size
  first : (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ bound
  queue : (s.earliestExitEpoch electra).toNat ≤ bound
  exits : ExitsBelow s bound
  carried : max (s.exitBalanceToConsume electra).toNat (exitChurnCeiling config s) +
    3 * exitChurnCeiling config s < 2 ^ 64
  room : bound + exitCost preset s + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1
  window : (getCurrentEpoch s).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat < 2 ^ 64
  slashed : ∃ amount, readCircular s.slashings.elements (getCurrentEpoch s) = .ok amount ∧
    amount.toNat + (indices.map fun index => effectiveAt ⟨fork, s⟩ index.toNat).sum < 2 ^ 64
  proposer : ∃ proposer balance, getBeaconProposerIndex s = .ok proposer ∧
    getBalance s proposer = .ok balance ∧
    balance.toNat + (indices.map fun index => effectiveAt ⟨fork, s⟩ index.toNat).sum < 2 ^ 64
  reward : ∀ index ∈ indices, effectiveAt ⟨fork, s⟩ index.toNat /
    (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat * PROPOSER_WEIGHT.toNat < 2 ^ 64

private theorem initiateValidatorExit_room_kept (gloas : Fork.glamsterdam ≤ fork)
    (electra : Fork.pectra ≤ fork)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    {indices : List ValidatorIndex} (room : SlashingFoldRoom config electra s bound indices)
    (ok : initiateValidatorExit config s index = .ok after) :
    ∃ later, bound ≤ later ∧ (after.earliestExitEpoch electra).toNat ≤ later ∧
      ExitsBelow after later ∧ later + exitCost preset after ≤ bound + exitCost preset s ∧
      (after.exitBalanceToConsume electra).toNat ≤
        max (s.exitBalanceToConsume electra).toNat (exitChurnCeiling config s) := by
  obtain ⟨validator, found, ⟨-, rfl⟩ | ⟨far, queued, exitEpoch, _, queueOk, -, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · exact ⟨bound, Nat.le_refl _, room.queue, room.exits, Nat.le_refl _, Nat.le_max_left _ _⟩
  have first := room.first
  have room' := room.room
  have opened : exitQueue config _ validator.effectiveBalance = .ok (queued, exitEpoch) := queueOk
  delta exitQueue at opened
  rw [dite_eq_left electra] at opened
  obtain ⟨run, done⟩ := computeExitEpochAndUpdateChurn_steps opened
  obtain ⟨queuedEq, epochEq⟩ := Prod.mk.inj done
  have registry := (exitQueue_validators_removed queueOk).1
  have earliest : queued.earliestExitEpoch electra = exitEpoch := by rw [queuedEq, epochEq]
  have left : queued.exitBalanceToConsume electra = run.left := by rw [queuedEq]
  have found' := (getValidator_of_validators_eq registry index).trans found
  have churnOk : getExitChurnLimit config (removeValidatorPqRegistration s index) =
      .ok run.perEpochChurn :=
    (show exitChurnLimit config _ = getExitChurnLimit config _ from
      ite_eq_left gloas).symm.trans run.perEpochChurnOk
  obtain ⟨total, totalOk, -, churn⟩ := getExitChurnLimit_ok_iff.mp churnOk
  obtain ⟨lower, upper⟩ := roundToIncrement_share_bounds (config := config) total
    config.CHURN_LIMIT_QUOTIENT_GLOAS increment minimum
  rw [← churn] at lower upper
  have totalLe : total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (effectiveBalanceSum s) := (getTotalActiveBalance_bounds totalOk).2
  have ceiling : exitChurnCeiling config s = config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
      effectiveBalanceSum s + preset.EFFECTIVE_BALANCE_INCREMENT.toNat := rfl
  have opens : run.firstEpoch.toNat = (getCurrentEpoch s).toNat + 1 +
      preset.MAX_SEED_LOOKAHEAD.toNat := (computeActivationExitEpoch_ok_iff.mp run.firstEpochOk).2
  have placed : churnQueue (s.earliestExitEpoch electra) run.firstEpoch run.perEpochChurn
      (s.exitBalanceToConsume electra) validator.effectiveBalance = .ok (run.epoch, run.left) :=
    run.placed
  obtain ⟨epochLe, leftLe⟩ := churnQueue_le (bound := bound) placed
    (UInt64.lt_iff_toNat_lt.mp increment) lower room.queue (by omega)
  have owes : owedExitCost preset validator = _ := ite_eq_left far
  rw [← epochEq, ← owes] at epochLe
  have least := owedExitCost_le_exitCost found
  have far' : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have reached : exitEpoch ≠ FAR_FUTURE_EPOCH := fun same => by
    rw [same] at epochLe
    omega
  have moved := exitCost_setValidator found' set (ite_eq_right reached)
  have same : exitCost preset queued = exitCost preset s := by
    delta exitCost
    rw [registry]
  have below := exitsBelow_setValidator set (later := bound + owedExitCost preset validator)
    (fun entry member finite => Nat.le_trans (room.exits entry (registry ▸ member) finite)
      (Nat.le_add_right _ _)) fun _ => epochLe
  obtain ⟨_, rfl⟩ := setValidator_ok set
  refine ⟨_, Nat.le_add_right _ _, ?_, below, by omega, ?_⟩
  · change (queued.earliestExitEpoch electra).toNat ≤ _
    rw [earliest]
    exact epochLe
  · change (queued.exitBalanceToConsume electra).toNat ≤ _
    rw [left]
    omega

private theorem slashingFoldRoom_step (gloas : Fork.glamsterdam ≤ fork)
    (electra : Fork.pectra ≤ fork)
    (quotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    (vector : preset.EPOCHS_PER_SLASHINGS_VECTOR ≠ 0) {rest : List ValidatorIndex}
    (room : SlashingFoldRoom config electra s bound (index :: rest)) :
    ∃ after later, slashValidator config s index = .ok after ∧
      SlashingFoldRoom config electra after later rest ∧ slashedFlag after index = .ok true ∧
      ∀ other, slashedFlag s other = .ok true → slashedFlag after other = .ok true := by
  have fusaka : Fork.fusaka ≤ fork := Nat.le_trans (by decide) gloas
  have inside := room.inside index List.mem_cons_self
  have tail := fun other member => List.mem_cons_of_mem index (a := other) (l := rest) member
  have found : getValidator s index = .ok s.validators.data[index.toNat] :=
    getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem inside)
  generalize s.validators.data[index.toNat] = validator at found
  have own := effectiveAt_of_getValidator found
  obtain ⟨amount, amountOk, amountFits⟩ := room.slashed
  obtain ⟨proposer, balance, proposerOk, balanceOk, balanceFits⟩ := room.proposer
  rw [List.map_cons, List.sum_cons, own] at amountFits balanceFits
  have carried := room.carried
  have fits := room.reward index List.mem_cons_self
  rw [own, ← UInt64.toNat_div] at fits
  obtain ⟨after, ok⟩ := slashValidator_total_of_room found
    ⟨initiateValidatorExit_total_of_electra electra (by rw [ite_eq_left gloas]; exact quotient)
      room.within room.summed increment minimum maximum inside room.first room.queue room.exits
      (by omega) room.room, room.window, vector,
      fun other read => by
        rw [amountOk, Except.ok.injEq] at read
        rw [← read]
        omega,
      fun _ => fits, ⟨proposer, balance, proposerOk, balanceOk, by omega⟩,
      ⟨_, getBalance_eq_ok_iff.mpr (Array.getElem?_eq_getElem (by rw [room.sizes]; exact inside))⟩⟩
  have sizes := sameSizes_slashValidator ok
  have epoch := getCurrentEpoch_slashValidator ok
  have kept := effectiveKept_slash ok
  have summed := effectiveBalanceSum_eq_of_effectiveKept sizes.1 kept
  have ceiling : exitChurnCeiling config after = exitChurnCeiling config s := by
    delta exitChurnCeiling
    rw [summed]
  have stakes : (rest.map fun other => effectiveAt ⟨fork, after⟩ other.toNat) =
      rest.map fun other => effectiveAt ⟨fork, s⟩ other.toNat :=
    List.map_congr_left fun other member => kept other.toNat (room.inside other (tail other member))
  obtain ⟨run, done⟩ := slashValidator_ok ok
  obtain ⟨validators, earliest, left, slashings⟩ := slashValidatorRun_fields run
  rw [← done] at validators earliest left slashings
  obtain ⟨later, grows, queueLe, exitsLe, potential, leftLe⟩ :=
    initiateValidatorExit_room_kept gloas electra increment minimum room run.exitedOk
  have moved := exitCost_setValidator (cost := owedExitCost preset run.validator) run.validatorOk
    run.markedOk rfl
  have below := exitsBelow_setValidator run.markedOk exitsLe
    (exitsLe run.validator (mem_of_getValidator run.validatorOk))
  have cost : exitCost preset after = exitCost preset run.marked := by
    delta exitCost
    rw [validators]
  obtain ⟨_, marked⟩ := setValidator_ok run.markedOk
  have before : readCircular run.marked.slashings.elements (getCurrentEpoch s) =
      .ok run.slashed := run.slashedOk
  rw [marked] at earliest left before
  change readCircular run.exited.slashings.elements _ = _ at before
  rw [slashings_initiateValidatorExit run.exitedOk, amountOk, Except.ok.injEq] at before
  obtain ⟨_, _, _, _, exitedFound, effective⟩ :=
    effectiveBalance_initiateValidatorExit found run.exitedOk
  rw [run.validatorOk, Except.ok.injEq] at exitedFound
  have written := writeCircularRooted_elements run.marked.slashings (getCurrentEpoch s) run.total
  rw [run.slashingsOk] at written
  have totalEq := (addChecked_ok_iff.mp run.totalOk).2
  rw [← before, exitedFound, effective] at totalEq
  rw [show run.exited.exitBalanceToConsume = _ from left.symm] at leftLe
  rw [show run.exited.earliestExitEpoch = _ from earliest.symm] at queueLe
  obtain ⟨payee, share, payeeOk, shareOk, paid⟩ := balance_slashValidator found ok
  have payeeEq := (payeeOk fusaka).symm.trans proposerOk
  rw [Except.ok.injEq] at payeeEq
  subst payeeEq
  obtain ⟨credited, creditedOk, creditedEq⟩ := paid payee.toNat balance
    (getBalance_eq_ok_iff.mp balanceOk)
  have shareLe := proposerShare_le shareOk
  have rewardLe : (validator.effectiveBalance /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat ≤
      validator.effectiveBalance.toNat := by
    rw [UInt64.toNat_div]
    exact Nat.div_le_self _ _
  simp only [Option.getD_none, ite_true] at creditedEq
  have creditedLe : credited.toNat ≤ balance.toNat + validator.effectiveBalance.toNat := by
    by_cases same : index.toNat = payee.toNat
    · rw [ite_eq_left same] at creditedEq
      omega
    · rw [ite_eq_right same] at creditedEq
      omega
  have flags := slashValidator_slashedFlag ok
  have room' := room.room
  refine ⟨after, later, ok,
    ⟨by
        change after.validators.data.size ≤ _
        rw [sizes.1]
        exact room.within,
      summed ▸ room.summed,
      fun other member => by
        rw [sizes.1]
        exact room.inside other (tail other member),
      by rw [sizes.1, sizes.2]; exact room.sizes,
      by rw [epoch]; exact Nat.le_trans room.first grows, queueLe,
      fun entry member => below entry (validators ▸ member),
      by rw [ceiling]; omega, by omega, by rw [epoch]; exact room.window,
      ⟨run.total, by rw [epoch, slashings]; exact readCircular_writeCircular written.symm,
        by rw [stakes]; omega⟩,
      ⟨payee, credited, (getBeaconProposerIndex_of_kept (stepKeeps_slashValidator ok)
        (payloadInputs_slashValidator ok) kept).trans proposerOk,
        getBalance_eq_ok_iff.mpr creditedOk, by rw [stakes]; omega⟩,
      fun other member => by
        rw [kept other.toNat (room.inside other (tail other member))]
        exact room.reward other (tail other member)⟩,
    flags.1, fun other set => ?_⟩
  by_cases same : other = index
  · rw [same]
    exact flags.1
  · rw [slashedFlag_eq_of_slashed (flags.2 other.toNat fun equal =>
      same (UInt64.toNat_inj.mp equal))]
    exact set

private theorem slashingFoldRoom_fold_ok (gloas : Fork.glamsterdam ≤ fork)
    (electra : Fork.pectra ≤ fork)
    (quotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    (vector : preset.EPOCHS_PER_SLASHINGS_VECTOR ≠ 0) :
    ∀ (indices : List ValidatorIndex) (s : BeaconState preset fork) (bound : Nat),
      SlashingFoldRoom config electra s bound indices →
      ∃ after, indices.foldlM (fun s index => slashValidator config s index) s = .ok after ∧
        (∀ index ∈ indices, slashedFlag after index = .ok true) ∧
        ∀ other, slashedFlag s other = .ok true → slashedFlag after other = .ok true
  | [], s, _, _ => ⟨s, rfl, fun _ member => absurd member List.not_mem_nil, fun _ set => set⟩
  | index :: rest, s, _, room => by
    obtain ⟨middle, later, ok, next, flag, keeps⟩ :=
      slashingFoldRoom_step gloas electra quotient increment minimum maximum vector room
    obtain ⟨after, folded, flags, kept⟩ :=
      slashingFoldRoom_fold_ok gloas electra quotient increment minimum maximum vector rest
        middle later next
    refine ⟨after, ?_, fun other member => ?_, fun other set => kept other (keeps other set)⟩
    · rw [List.foldlM_cons, ok]
      exact folded
    · rcases List.mem_cons.mp member with rfl | tail
      · exact kept _ flag
      · exact flags other tail

/-- From Glamsterdam, an attester slashing of valid attestations succeeds under pre-state room.

Every marked slashable common voter ends with its slashed flag set. -/
theorem processAttesterSlashing_ok_of_room (gloas : Fork.glamsterdam ≤ fork)
    {slashing : AttesterSlashing preset fork} {marks : ValidatorIndex → Bool}
    (conflict :
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    (valid1 : isValidIndexedAttestation config checks state slashing.attestation1 = .ok true)
    (valid2 : isValidIndexedAttestation config checks state slashing.attestation2 = .ok true)
    (marked : ∀ index ∈ slashingIndices slashing, ∃ validator,
      getValidator state index = .ok validator ∧
        marks index = isSlashableValidator validator (getCurrentEpoch state))
    (some : ∃ index ∈ slashingIndices slashing, marks index = true)
    (bound : Nat) (quotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ bound)
    (queue : (state.earliestExitEpoch (Nat.le_trans (by decide) gloas)).toNat ≤ bound)
    (exits : ExitsBelow state bound)
    (room : bound + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1)
    (carried : max (state.exitBalanceToConsume (Nat.le_trans (by decide) gloas)).toNat
        (exitChurnCeiling config state) +
      3 * exitChurnCeiling config state < 2 ^ 64)
    (window : (getCurrentEpoch state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat < 2 ^ 64)
    (vector : preset.EPOCHS_PER_SLASHINGS_VECTOR ≠ 0)
    (slashed : ∀ amount,
      readCircular state.slashings.elements (getCurrentEpoch state) = .ok amount →
      amount.toNat + (((slashingIndices slashing).filter marks).map fun index =>
        effectiveAt ⟨fork, state⟩ index.toNat).sum < 2 ^ 64)
    (proposer : ∃ proposer balance, getBeaconProposerIndex state = .ok proposer ∧
      getBalance state proposer = .ok balance ∧
      balance.toNat + (((slashingIndices slashing).filter marks).map fun index =>
        effectiveAt ⟨fork, state⟩ index.toNat).sum < 2 ^ 64)
    (reward : ∀ index ∈ (slashingIndices slashing).filter marks,
      effectiveAt ⟨fork, state⟩ index.toNat /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat * PROPOSER_WEIGHT.toNat <
          2 ^ 64)
    (sizes : state.balances.data.size = state.validators.data.size) :
    ∃ after, processAttesterSlashing config checks state slashing = .ok after ∧
      ∀ index ∈ (slashingIndices slashing).filter marks, slashedFlag after index = .ok true := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) gloas
  have equation :=
    processAttesterSlashing_eq_foldlM_slashValidator conflict valid1 valid2 marked some
  have : NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat :=
    ⟨fun zero => vector (UInt64.toNat_inj.mp (by simpa using zero))⟩
  obtain ⟨amount, amountOk⟩ := readCircular_total state.slashings.elements (getCurrentEpoch state)
  obtain ⟨after, folded, flags, -⟩ := slashingFoldRoom_fold_ok gloas electra quotient increment
    minimum maximum vector ((slashingIndices slashing).filter marks) state bound
    ⟨within, summed, fun index member => by
        obtain ⟨_, found, -⟩ := marked index (List.mem_filter.mp member).1
        obtain ⟨inside, -⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)
        exact inside, sizes, first, queue, exits, carried, room, window,
      ⟨amount, amountOk, slashed amount amountOk⟩, proposer, reward⟩
  exact ⟨after, by rw [equation, folded]; rfl, flags⟩

/-! ## Single-voter attester slashing and proposer slashing from PQ -/

private theorem shaped_of_single {attestation : IndexedAttestation preset fork}
    {index : ValidatorIndex} (single : attestation.attestingIndices.data.toList = [index])
    (bounded : 1 ≤ maxAttesters preset fork) : indicesWellShaped attestation = true := by
  cases shape : indicesWellShaped attestation with
  | true => rfl
  | false =>
    rcases indicesWellShaped_eq_false_iff.mp shape with empty | unsorted | ⟨-, over⟩
    · rw [single] at empty
      exact absurd empty (List.cons_ne_nil _ _)
    · rw [single] at unsorted
      exact absurd (sortedSet_eq_self (List.pairwise_singleton _ _)).symm unsorted
    · rw [single] at over
      exact absurd bounded (Nat.not_le_of_lt over)

private theorem inRange_of_single {indices : List ValidatorIndex} {index : ValidatorIndex}
    (single : indices = [index]) (found : getValidator state index = .ok validator) :
    ∀ other ∈ indices, other.toNat < state.validators.data.size := by
  subst single
  intro other member
  rw [List.mem_singleton.mp member]
  exact (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1

private theorem keys_of_single {indices : List ValidatorIndex} {index : ValidatorIndex}
    (single : indices = [index]) (found : getValidator state index = .ok validator) :
    (indices.toArray.filterMap fun other =>
        state.validators.data[other.toNat]?.map (·.xmssPubkey)) = #[validator.xmssPubkey] := by
  subst single
  simp [getValidator_eq_ok_iff.mp found]

private theorem slashingIndices_of_single {slashing : AttesterSlashing preset fork}
    {index : ValidatorIndex}
    (first : slashing.attestation1.attestingIndices.data.toList = [index])
    (second : slashing.attestation2.attestingIndices.data.toList = [index]) :
    slashingIndices slashing = [index] := by
  delta slashingIndices
  rw [first, second]
  simp only [List.filter_cons, List.mem_singleton, decide_true, ite_true, List.filter_nil]
  exact sortedSet_eq_self (List.pairwise_singleton _ _)

/-- From PQ, an attester slashing of one validator with aggregate proofs slashes that validator. -/
theorem processAttesterSlashing_eq_slashValidator_of_single_pq (pq : Fork.pq ≤ fork)
    {slashing : AttesterSlashing preset fork} {domain1 domain2 : Domain} {root1 root2 : Root}
    (first : slashing.attestation1.attestingIndices.data.toList = [index])
    (second : slashing.attestation2.attestingIndices.data.toList = [index])
    (conflict :
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    (found : getValidator state index = .ok validator)
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true)
    (domained1 : computeDomain config DOMAIN_BEACON_ATTESTER
      (state.forkVersions.versionAt slashing.attestation1.data.target.epoch)
      state.genesisValidatorsRoot = .ok domain1)
    (rooted1 : computeSigningRoot slashing.attestation1.data domain1 = .ok root1)
    (domained2 : computeDomain config DOMAIN_BEACON_ATTESTER
      (state.forkVersions.versionAt slashing.attestation2.data.target.epoch)
      state.genesisValidatorsRoot = .ok domain2)
    (rooted2 : computeSigningRoot slashing.attestation2.data domain2 = .ok root2)
    (proved1 : checks.xmss.verifyAggregates
      #[{ pubkeys := #[validator.xmssPubkey], message := root1 }]
      ⟨(slashing.attestation1.proof pq).data⟩ = true)
    (proved2 : checks.xmss.verifyAggregates
      #[{ pubkeys := #[validator.xmssPubkey], message := root2 }]
      ⟨(slashing.attestation2.proof pq).data⟩ = true)
    (bounded : 1 ≤ maxAttesters preset fork) :
    processAttesterSlashing config checks state slashing =
      liftAccessor (slashValidator config state index) := by
  have valid1 : isValidIndexedAttestation config checks state slashing.attestation1 = .ok true := by
    rw [isValidIndexedAttestation_of_pq_le_eq pq (shaped_of_single first bounded)
      (inRange_of_single first found) domained1 rooted1, keys_of_single first found, proved1]
  have valid2 : isValidIndexedAttestation config checks state slashing.attestation2 = .ok true := by
    rw [isValidIndexedAttestation_of_pq_le_eq pq (shaped_of_single second bounded)
      (inRange_of_single second found) domained2 rooted2, keys_of_single second found, proved2]
  have indices := slashingIndices_of_single first second
  have eq := processAttesterSlashing_eq_foldlM_slashValidator (marks := fun _ => true) conflict
    valid1 valid2
    (fun other member => by
      rw [indices, List.mem_singleton] at member
      subst member
      exact ⟨validator, found, slashable.symm⟩)
    ⟨index, by rw [indices]; exact List.mem_singleton_self _, rfl⟩
  rw [indices] at eq
  simp only [List.filter_cons_of_pos, List.filter_nil, List.foldlM_cons, List.foldlM_nil] at eq
  rw [eq]
  cases slashValidator config state index <;> rfl

/-- From PQ, an attester slashing of one validator with `SlashRoom` succeeds and sets its flag. -/
theorem processAttesterSlashing_ok_of_single_pq (pq : Fork.pq ≤ fork)
    {slashing : AttesterSlashing preset fork} {domain1 domain2 : Domain} {root1 root2 : Root}
    (first : slashing.attestation1.attestingIndices.data.toList = [index])
    (second : slashing.attestation2.attestingIndices.data.toList = [index])
    (conflict :
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    (found : getValidator state index = .ok validator)
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true)
    (domained1 : computeDomain config DOMAIN_BEACON_ATTESTER
      (state.forkVersions.versionAt slashing.attestation1.data.target.epoch)
      state.genesisValidatorsRoot = .ok domain1)
    (rooted1 : computeSigningRoot slashing.attestation1.data domain1 = .ok root1)
    (domained2 : computeDomain config DOMAIN_BEACON_ATTESTER
      (state.forkVersions.versionAt slashing.attestation2.data.target.epoch)
      state.genesisValidatorsRoot = .ok domain2)
    (rooted2 : computeSigningRoot slashing.attestation2.data domain2 = .ok root2)
    (proved1 : checks.xmss.verifyAggregates
      #[{ pubkeys := #[validator.xmssPubkey], message := root1 }]
      ⟨(slashing.attestation1.proof pq).data⟩ = true)
    (proved2 : checks.xmss.verifyAggregates
      #[{ pubkeys := #[validator.xmssPubkey], message := root2 }]
      ⟨(slashing.attestation2.proof pq).data⟩ = true)
    (bounded : 1 ≤ maxAttesters preset fork) (room : SlashRoom config state validator index) :
    ∃ after, processAttesterSlashing config checks state slashing = .ok after ∧
      slashedFlag after index = .ok true := by
  have same := processAttesterSlashing_eq_slashValidator_of_single_pq pq first second conflict
    found slashable domained1 rooted1 domained2 rooted2 proved1 proved2 bounded
  obtain ⟨after, slashed⟩ := slashValidator_total_of_room found room
  exact ⟨after, by rw [same, slashed, liftAccessor_ok], (slashValidator_slashedFlag slashed).1⟩

/-- From PQ, a signed header whose leanXMSS signature verifies passes the header check. -/
theorem checkHeaderSignature_of_xmss (pq : Fork.pq ≤ fork)
    {signed : SignedBeaconBlockHeader fork} {domain : Domain} {root : Root}
    (domained : getDomain config state DOMAIN_BEACON_PROPOSER
      (some (computeEpochAtSlot preset signed.message.slot)) = .ok domain)
    (rooted : computeSigningRoot signed.message domain = .ok root)
    (signs : checks.xmss.verify validator.xmssPubkey root (signed.xmssSignature pq) = true) :
    checkHeaderSignature config checks state validator.pubkey validator.xmssPubkey signed =
      .ok () := by
  delta checkHeaderSignature
  rw [domained, liftAccessor_eq_ok, ok_bind, rooted, liftSsz_eq_ok, ok_bind]
  apply ensure_pos
  have notBefore : ¬fork < .pq := Nat.not_lt.mpr pq
  delta SignatureChecks.verifyAt
  rw [dite_eq_right notBefore]
  exact signs

/-- From PQ, a proposer slashing by two verifying leanXMSS signatures slashes the proposer. -/
theorem processProposerSlashing_eq_slashValidator_of_pq (pq : Fork.pq ≤ fork)
    {slashing : ProposerSlashing fork} {domain1 domain2 : Domain} {root1 root2 : Root}
    (sameSlot : slashing.signedHeader1.message.slot = slashing.signedHeader2.message.slot)
    (sameProposer : slashing.signedHeader1.message.proposerIndex =
      slashing.signedHeader2.message.proposerIndex)
    (distinct : slashing.signedHeader1.message ≠ slashing.signedHeader2.message)
    (found : getValidator state slashing.signedHeader1.message.proposerIndex = .ok validator)
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true)
    (domained1 : getDomain config state DOMAIN_BEACON_PROPOSER
      (some (computeEpochAtSlot preset slashing.signedHeader1.message.slot)) = .ok domain1)
    (rooted1 : computeSigningRoot slashing.signedHeader1.message domain1 = .ok root1)
    (domained2 : getDomain config state DOMAIN_BEACON_PROPOSER
      (some (computeEpochAtSlot preset slashing.signedHeader2.message.slot)) = .ok domain2)
    (rooted2 : computeSigningRoot slashing.signedHeader2.message domain2 = .ok root2)
    (signed1 : checks.xmss.verify validator.xmssPubkey root1
      (slashing.signedHeader1.xmssSignature pq) = true)
    (signed2 : checks.xmss.verify validator.xmssPubkey root2
      (slashing.signedHeader2.xmssSignature pq) = true) :
    processProposerSlashing config checks state slashing =
      liftAccessor (slashValidator config state slashing.signedHeader1.message.proposerIndex) := by
  delta processProposerSlashing
  dsimp only
  rw [ensure_pos sameSlot, ok_bind, ensure_pos sameProposer, ok_bind, ensure_pos distinct, ok_bind,
    found, liftAccessor_eq_ok, ok_bind, ensure_pos slashable, ok_bind,
    checkHeaderSignature_of_xmss pq domained1 rooted1 signed1, ok_bind,
    checkHeaderSignature_of_xmss pq domained2 rooted2 signed2, ok_bind]

/-- From PQ, a proposer slashing with `SlashRoom` succeeds and sets the proposer's slashed flag. -/
theorem processProposerSlashing_ok_of_pq (pq : Fork.pq ≤ fork)
    {slashing : ProposerSlashing fork} {domain1 domain2 : Domain} {root1 root2 : Root}
    (sameSlot : slashing.signedHeader1.message.slot = slashing.signedHeader2.message.slot)
    (sameProposer : slashing.signedHeader1.message.proposerIndex =
      slashing.signedHeader2.message.proposerIndex)
    (distinct : slashing.signedHeader1.message ≠ slashing.signedHeader2.message)
    (found : getValidator state slashing.signedHeader1.message.proposerIndex = .ok validator)
    (slashable : isSlashableValidator validator (getCurrentEpoch state) = true)
    (domained1 : getDomain config state DOMAIN_BEACON_PROPOSER
      (some (computeEpochAtSlot preset slashing.signedHeader1.message.slot)) = .ok domain1)
    (rooted1 : computeSigningRoot slashing.signedHeader1.message domain1 = .ok root1)
    (domained2 : getDomain config state DOMAIN_BEACON_PROPOSER
      (some (computeEpochAtSlot preset slashing.signedHeader2.message.slot)) = .ok domain2)
    (rooted2 : computeSigningRoot slashing.signedHeader2.message domain2 = .ok root2)
    (signed1 : checks.xmss.verify validator.xmssPubkey root1
      (slashing.signedHeader1.xmssSignature pq) = true)
    (signed2 : checks.xmss.verify validator.xmssPubkey root2
      (slashing.signedHeader2.xmssSignature pq) = true)
    (room : SlashRoom config state validator slashing.signedHeader1.message.proposerIndex) :
    ∃ after, processProposerSlashing config checks state slashing = .ok after ∧
      slashedFlag after slashing.signedHeader1.message.proposerIndex = .ok true := by
  have same := processProposerSlashing_eq_slashValidator_of_pq pq sameSlot sameProposer distinct
    found slashable domained1 rooted1 domained2 rooted2 signed1 signed2
  obtain ⟨after, slashed⟩ := slashValidator_total_of_room found room
  exact ⟨after, by rw [same, slashed, liftAccessor_ok], (slashValidator_slashedFlag slashed).1⟩

end EthLib.Consensus
