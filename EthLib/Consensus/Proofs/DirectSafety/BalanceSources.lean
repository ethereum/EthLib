module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.Requests
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Batteries.Data.UInt

/-!
# Bounds for the sources of balance drift

These contracts use the amounts computed by the transition, not arbitrary accounting caps.

Epoch-interval bounds sum the per-call amounts, including queues inherited at the first state.

Deposits to withdrawn validators bypass the Electra churn and are accounted separately.

Consolidations count both their debit and credit even though their net balance change is zero.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Positive changes are summed per index, so a transfer cannot cancel a loss elsewhere. -/
def balanceCredits {fork : Fork} (s t : BeaconState preset fork) : Nat :=
  ∑ i ∈ Finset.range t.balances.data.size,
    (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)

/-- Negative changes are summed per index, as for the credits. -/
def balanceDebits {fork : Fork} (s t : BeaconState preset fork) : Nat :=
  ∑ i ∈ Finset.range s.balances.data.size,
    (actualBalanceAt ⟨fork, s⟩ i - actualBalanceAt ⟨fork, t⟩ i)

/-- Raising one balance credits exactly the amount and debits nothing. -/
theorem credits_increase {fork : Fork} {s t : BeaconState preset fork}
    {i : ValidatorIndex} {amount : Gwei}
    (ok : increaseBalance s i amount = .ok t) :
    balanceCredits s t = amount.toNat ∧ balanceDebits s t = 0 := by
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  have point (j : Nat) :
      actualBalanceAt ⟨fork, s.putBalance i.toNat inside (s.balances.data[i.toNat] + amount)⟩ j =
        actualBalanceAt ⟨fork, s⟩ j + if j = i.toNat then amount.toNat else 0 := by
    by_cases same : j = i.toNat
    · subst j
      simp [actualBalanceAt, BeaconState.putBalance, inside, toNat_add_of_lt fits]
    · simp [actualBalanceAt, BeaconState.putBalance, same, Ne.symm same]
  have size : (s.putBalance i.toNat inside
      (s.balances.data[i.toNat] + amount)).balances.data.size =
        s.balances.data.size := by simp [BeaconState.putBalance]
  simp [balanceCredits, balanceDebits, size, point, Finset.sum_ite_eq', inside]

/-- Lowering one balance credits nothing and debits at most the amount. -/
theorem debits_decrease {fork : Fork} {s t : BeaconState preset fork}
    {i : ValidatorIndex} {amount : Gwei}
    (ok : decreaseBalance s i amount = .ok t) :
    balanceCredits s t = 0 ∧ balanceDebits s t ≤ amount.toNat := by
  obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  have point (j : Nat) :
      actualBalanceAt ⟨fork, s.putBalance i.toNat inside
        (saturatingSub s.balances.data[i.toNat] amount)⟩ j =
        actualBalanceAt ⟨fork, s⟩ j - if j = i.toNat then amount.toNat else 0 := by
    by_cases same : j = i.toNat
    · subst j
      simp [actualBalanceAt, BeaconState.putBalance, inside, toNat_saturatingSub]
    · simp [actualBalanceAt, BeaconState.putBalance, same, Ne.symm same]
  have size : (s.putBalance i.toNat inside
      (saturatingSub s.balances.data[i.toNat] amount)).balances.data.size =
        s.balances.data.size := by simp [BeaconState.putBalance]
  constructor
  · simp [balanceCredits, size, point]
  · unfold balanceDebits
    simp only [point]
    calc
      _ ≤ ∑ j ∈ Finset.range s.balances.data.size,
          if j = i.toNat then amount.toNat else 0 := by
        apply Finset.sum_le_sum
        intro j _
        omega
      _ = amount.toNat := by simp [Finset.sum_ite_eq', inside]

/-- The credits from a first state to a third are at most those through a second state. -/
theorem credits_triangle {fork : Fork} (s u t : BeaconState preset fork)
    (size : t.balances.data.size = u.balances.data.size) :
    balanceCredits s t ≤ balanceCredits s u + balanceCredits u t := by
  unfold balanceCredits
  rw [← size, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  omega

/-- The debits from a first state to a third are at most those through a second state. -/
theorem debits_triangle {fork : Fork} (s u t : BeaconState preset fork)
    (size : s.balances.data.size = u.balances.data.size) :
    balanceDebits s t ≤ balanceDebits s u + balanceDebits u t := by
  unfold balanceDebits
  rw [← size, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  omega

private theorem credits_triangle_growing {fork : Fork} (s u t : BeaconState preset fork)
    (size : u.balances.data.size ≤ t.balances.data.size) :
    balanceCredits s t ≤ balanceCredits s u + balanceCredits u t := by
  -- Indices beyond the intermediate array contribute zero to its credits.
  have extend : (∑ i ∈ Finset.range t.balances.data.size,
      (actualBalanceAt ⟨fork, u⟩ i - actualBalanceAt ⟨fork, s⟩ i)) = balanceCredits s u := by
    symm
    apply Finset.sum_subset (Finset.range_mono size)
    intro i _ outside
    simp only [Finset.mem_range, not_lt] at outside
    simp [actualBalanceAt, Array.getElem?_eq_none outside]
  unfold balanceCredits at *
  rw [← extend, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  omega

private theorem debits_triangle_growing {fork : Fork} (s u t : BeaconState preset fork)
    (size : s.balances.data.size ≤ u.balances.data.size) :
    balanceDebits s t ≤ balanceDebits s u + balanceDebits u t := by
  have upper : (∑ i ∈ Finset.range s.balances.data.size,
      (actualBalanceAt ⟨fork, u⟩ i - actualBalanceAt ⟨fork, t⟩ i)) ≤ balanceDebits u t := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono size)
    intros
    omega
  unfold balanceDebits at *
  have point : (∑ i ∈ Finset.range s.balances.data.size,
      (actualBalanceAt ⟨fork, s⟩ i - actualBalanceAt ⟨fork, t⟩ i)) ≤
        (∑ i ∈ Finset.range s.balances.data.size,
          (actualBalanceAt ⟨fork, s⟩ i - actualBalanceAt ⟨fork, u⟩ i)) +
        (∑ i ∈ Finset.range s.balances.data.size,
          (actualBalanceAt ⟨fork, u⟩ i - actualBalanceAt ⟨fork, t⟩ i)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    omega
  omega

/-- Rewards and ordinary penalties are kept separate from the inactivity pass. -/
def rewardPasses (config : Config) {fork : Fork} (s : BeaconState preset fork) :
    Except TransitionError (List (Array Gwei × Array Gwei)) := do
  if getCurrentEpoch s = GENESIS_EPOCH then return []
  if altair : .altair ≤ fork then
    (List.finRange PARTICIPATION_FLAG_WEIGHTS.length).mapM (getFlagIndexDeltas s altair)
  else
    let early := Nat.lt_of_not_le altair
    return [← getSourceDeltas config s early, ← getTargetDeltas config s early,
      ← getHeadDeltas config s early, ← getInclusionDelayDeltas config s early]

/-- Both recipient credits are included, also when proposer and whistleblower coincide. -/
theorem initial_slashing_bounds
    -- The states before and after, the slashed index, the optional whistleblower and a validator.
    {fork : Fork} (s t : BeaconState preset fork)
    (i : ValidatorIndex) (whistleblower : Option ValidatorIndex) (v : Validator)
    -- The validator at index `i` of `s` is `v`.
    (found : getValidator s i = .ok v)
    -- Slashing that validator on `s` succeeds with the state `t`.
    (ok : slashValidator config s i whistleblower = .ok t) :
    -- The balances fall in all by at most the effective balance of `v` over the penalty quotient.
    balanceDebits s t ≤ v.effectiveBalance.toNat /
      (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
    -- They rise in all by at most that effective balance over the whistleblower reward quotient.
    balanceCredits s t ≤ v.effectiveBalance.toNat /
      (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
  obtain ⟨run, final⟩ := slashValidator_ok ok
  have exitFacts : run.exited.balances = s.balances ∧
      run.validator.effectiveBalance = v.effectiveBalance := by
    obtain ⟨balances, -, -, e, eFound, effective⟩ :=
      effectiveBalance_initiateValidatorExit found run.exitedOk
    rw [run.validatorOk, Except.ok.injEq] at eFound
    subst eFound
    exact ⟨balances, effective⟩
  have markedBalance : run.marked.balances = s.balances := by
    obtain ⟨_, marked⟩ := setValidator_ok run.markedOk
    rw [marked]
    exact exitFacts.1
  have shareLe : run.reward.toNat ≤
      (run.validator.effectiveBalance /
        (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat :=
    proposerShare_le run.rewardOk
  have lo := debits_decrease run.loweredOk
  have up := credits_increase run.raisedOk
  have tail := credits_increase run.whistleblowerPaidOk
  have firstCredits :=
    credits_triangle { run.marked with slashings := run.slashings } run.lowered run.raised
      (sameSizes_increaseBalance run.raisedOk).2
  have firstDebits :=
    debits_triangle { run.marked with slashings := run.slashings } run.lowered run.raised
      (sameSizes_decreaseBalance run.loweredOk).2.symm
  have secondCredits :=
    credits_triangle { run.marked with slashings := run.slashings } run.raised run.whistleblowerPaid
      (sameSizes_increaseBalance run.whistleblowerPaidOk).2
  have secondDebits :=
    debits_triangle { run.marked with slashings := run.slashings } run.raised run.whistleblowerPaid
      ((sameSizes_increaseBalance run.raisedOk).2.trans
        (sameSizes_decreaseBalance run.loweredOk).2).symm
  have leftReward : (run.validator.effectiveBalance /
      (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT - run.reward).toNat =
        (run.validator.effectiveBalance /
          (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat -
            run.reward.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr shareLe)
  have bound : balanceDebits { run.marked with slashings := run.slashings } run.whistleblowerPaid ≤
      (run.validator.effectiveBalance /
        (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT).toNat ∧
      balanceCredits { run.marked with slashings := run.slashings } run.whistleblowerPaid ≤
      (run.validator.effectiveBalance /
        (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat := by
    dsimp only at firstCredits firstDebits secondCredits secondDebits ⊢
    omega
  have finalBalance : t.balances = run.whistleblowerPaid.balances := by
    rw [final, run.balances_result]
  simpa only [balanceDebits, balanceCredits, actualBalanceAt, finalBalance, markedBalance,
    UInt64.toNat_div, exitFacts.2] using bound

/-- Sum only due penalties, with the fork's actual rounding and adjusted slashing balance. -/
def delayedSlashingLimit {fork : Fork} (s : BeaconState preset fork) :
    Except TransitionError Nat := do
  let total ← liftAccessor (getTotalActiveBalance s)
  let slashed ← slashingsSum s
  let adjusted := min (slashed.toNat *
    (EthLib.Consensus.parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat) total.toNat
  let increment := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  return (s.validators.data.toList.map fun v =>
    if SlashingPenaltyDue preset (getCurrentEpoch s) v then
      if .pectra ≤ fork then
        adjusted / (total.toNat / increment) * (v.effectiveBalance.toNat / increment)
      else v.effectiveBalance.toNat / increment * adjusted / total.toNat * increment
    else 0).sum

/-- No penalty is charged merely because a validator has effective stake. -/
theorem delayed_slashing_bounds {fork : Fork} (s t : BeaconState preset fork)
    (indexable : s.RegistryIndexable)
    (ok : processSlashings s = .ok t) :
    ∃ limit, delayedSlashingLimit s = .ok limit ∧
      balanceCredits s t = 0 ∧ balanceDebits s t ≤ limit := by
  have sumLookup (xs : List Nat) (n : Nat) :
      (∑ i ∈ Finset.range n, xs[i]?.getD 0) ≤ xs.sum := by
    induction xs generalizing n with
    | nil => simp
    | cons x xs ih =>
      cases n with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ']
        simpa [Nat.add_comm] using Nat.add_le_add_right (ih n) x
  have aggregate (penalty : Validator → Nat)
      (point : ∀ i, actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i -
        ((s.validators.data[i]?).map penalty).getD 0) :
      balanceCredits s t = 0 ∧
      balanceDebits s t ≤ (s.validators.data.toList.map penalty).sum := by
    constructor
    · simp [balanceCredits, point]
    · calc
        balanceDebits s t ≤ ∑ i ∈ Finset.range s.balances.data.size,
            ((s.validators.data[i]?).map penalty).getD 0 := by
          unfold balanceDebits
          apply Finset.sum_le_sum
          intro i _
          rw [point]
          omega
        _ ≤ _ := by
          simpa using sumLookup (s.validators.data.toList.map penalty) s.balances.data.size
  have pointOf (penalty : Validator → Nat)
      (each : ∀ i, (i < s.validators.data.size → ∃ v,
        s.validators.data[i]? = some v ∧
        t.balances.data[i]?.map UInt64.toNat = s.balances.data[i]?.map
          (fun b => b.toNat - penalty v)) ∧
        (s.validators.data.size ≤ i → t.balances.data[i]? = s.balances.data[i]?)) :
      ∀ i, actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, s⟩ i -
        ((s.validators.data[i]?).map penalty).getD 0 := by
    intro i
    -- The slashing pass leaves balances beyond the registry unchanged.
    by_cases inside : i < s.validators.data.size
    · obtain ⟨v, found, h⟩ := (each i).1 inside
      unfold actualBalanceAt
      rw [h, found]
      cases s.balances.data[i]? <;> simp
    · simp [actualBalanceAt, (each i).2 (Nat.le_of_not_gt inside),
        Array.getElem?_eq_none (Nat.le_of_not_gt inside)]
  by_cases electra : .pectra ≤ fork
  · obtain ⟨total, slashed, totalOk, slashedOk, _, each⟩ :=
      processSlashings_balances_toNat_of_electra electra indexable ok
    let penalty (v : Validator) : Nat :=
      if SlashingPenaltyDue preset (getCurrentEpoch s) v then
        min (slashed.toNat *
          (EthLib.Consensus.parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat)
          total.toNat / (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
            (v.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      else 0
    refine ⟨(s.validators.data.toList.map penalty).sum, ?_,
      aggregate penalty (pointOf penalty each)⟩
    simp [delayedSlashingLimit, liftAccessor, totalOk, slashedOk, electra, penalty,
      bind, Except.bind, pure, Except.pure, Except.mapError]
  · obtain ⟨total, slashed, totalOk, slashedOk, _, each⟩ :=
      processSlashings_balances_toNat_of_lt_electra (Nat.lt_of_not_le electra) ok
    let penalty (v : Validator) : Nat :=
      if SlashingPenaltyDue preset (getCurrentEpoch s) v then
        v.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          min (slashed.toNat *
            (EthLib.Consensus.parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat)
            total.toNat / total.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      else 0
    refine ⟨(s.validators.data.toList.map penalty).sum, ?_,
      aggregate penalty (pointOf penalty each)⟩
    simp [delayedSlashingLimit, liftAccessor, totalOk, slashedOk, electra, penalty,
      bind, Except.bind, pure, Except.pure, Except.mapError]

theorem sync_reward_bounds {fork : Fork} (s t : BeaconState preset fork)
    (reward proposerReward : Gwei) (proposer : Except AccessorError ValidatorIndex)
    (member : ValidatorIndex × Bool)
    (ok : applySyncReward reward proposerReward proposer s member = .ok t) :
    balanceCredits s t ≤ (if member.2 then reward.toNat + proposerReward.toNat else 0) ∧
    balanceDebits s t ≤ (if member.2 then 0 else reward.toNat) := by
  cases signed : member.2
  · have bounds := debits_decrease ((applySyncReward_ok_iff_of_unsigned signed).mp ok)
    simpa using bounds
  · obtain ⟨run, rfl⟩ := applySyncReward_ok_of_signed signed ok
    -- The arithmetic must see the result and the state after the share as one term.
    unfold SignedSyncRewardRun.result
    have firstBounds := credits_increase run.raisedOk
    have lastBounds := credits_increase run.paidOk
    have credits := credits_triangle s run.raised run.paid (sameSizes_increaseBalance run.paidOk).2
    have debits :=
      debits_triangle s run.raised run.paid (sameSizes_increaseBalance run.raisedOk).2.symm
    simp only [↓reduceIte]
    omega

/-- Recompute the proposer credit from the newly set participation flags. -/
def attestationCredit (config : Config) {fork : Fork} (s : BeaconState preset fork)
    (att : Attestation preset fork) (parent : Slot) : Except TransitionError Nat := do
  if altair : .altair ≤ fork then
    let earned ← liftAccessor
      (getAttestationParticipationFlagIndices s att.data (s.slot - att.data.slot) parent)
    let participation := if att.data.target.epoch == getCurrentEpoch s then
        s.currentEpochParticipation altair else s.previousEpochParticipation altair
    let total ← liftAccessor (getTotalActiveBalance s)
    let attesters ← liftAccessor (getAttestingIndices config s att)
    let (_, numerator) ← attesters.foldlM (addAttesterFlags s total earned) (participation, 0)
    let denominator :=
      (WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR / PROPOSER_WEIGHT
    return (numerator / denominator).toNat
  else return 0

/-- An attestation debits nothing, and credits at most its proposer reward.

The reward is the checked numerator divided by the protocol denominator, at every fork. -/
theorem attestation_proposer_bound {fork : Fork} (s t : BeaconState preset fork)
    (att : Attestation preset fork) (parent : Slot)
    (ok : processAttestation config checks s parent att = .ok t) :
    ∃ credit, attestationCredit config s att parent = .ok credit ∧
      balanceDebits s t = 0 ∧ balanceCredits s t ≤ credit := by
  by_cases altair : .altair ≤ fork
  · rw [processAttestation_of_altair altair] at ok
    -- The proposer reward is the last write to the balances; from Gloas a payment follows.
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    have same : run.result.balances = run.raised.balances := congrArg (·.balances) run.result_writes
    refine ⟨(run.numerator /
      ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR / PROPOSER_WEIGHT)).toNat,
      ?_, ?_⟩
    · simp only [attestationCredit, altair, ↓reduceDIte, liftAccessor, run.earnedOk, run.totalOk,
        run.attestersOk, Except.mapError, bind, Except.bind, run.foldedOk]
      rfl
    · have bounds := credits_increase run.raisedOk
      have kept : (setEpochParticipation s
          (att.data.target.epoch == getCurrentEpoch s) run.updated).balances = s.balances := by
        rw [setEpochParticipation_eq]
      simpa only [balanceCredits, balanceDebits, actualBalanceAt, kept, same]
        using And.intro bounds.2 bounds.1.le
  · obtain ⟨_, _, _, _, _, recorded, _⟩ :=
      processAttestation_records (Nat.lt_of_not_le altair) ok
    have kept : t.balances = s.balances := by
      have h := recordPendingAttestation_ok recorded
      split at h <;> have eq := congrArg (fun x => x.balances) h.2 <;> exact eq
    refine ⟨0, by simp [attestationCredit, altair, pure, Except.pure], ?_⟩
    simp [balanceDebits, balanceCredits, actualBalanceAt, kept]

/-- The amount is an input, so top-ups are not silently bounded by activation churn. -/
theorem deposit_credit_bound {fork : Fork} (s t : BeaconState preset fork)
    («matches» : BalancesMatch s)
    (deposit : PendingDeposit) (ok : applyPendingDeposit config checks s deposit = .ok t) :
    balanceDebits s t = 0 ∧ balanceCredits s t ≤ deposit.amount.toNat := by
  have append {t : BeaconState preset fork}
      (balances : t.balances.data = s.balances.data.push deposit.amount) :
      balanceDebits s t = 0 ∧ balanceCredits s t ≤ deposit.amount.toNat := by
    -- Matching lengths makes a new validator append, rather than overwrite, a balance.
    have old (j : Nat) (hj : j < s.balances.data.size) :
        actualBalanceAt ⟨fork, t⟩ j = actualBalanceAt ⟨fork, s⟩ j := by
      simp [actualBalanceAt, balances, Array.getElem?_push, hj, Nat.ne_of_lt hj]
    constructor
    · apply Finset.sum_eq_zero
      intro j hj
      simp [old j (Finset.mem_range.mp hj)]
    · unfold balanceCredits
      have size : t.balances.data.size = s.balances.data.size + 1 := by
        simp [balances]
      rw [size, Finset.sum_range_succ]
      have zero : (∑ j ∈ Finset.range s.balances.data.size,
          (actualBalanceAt ⟨fork, t⟩ j - actualBalanceAt ⟨fork, s⟩ j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [old j (Finset.mem_range.mp hj)]
      rw [zero]
      simp [actualBalanceAt, balances]
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, added⟩ | ⟨_, ok⟩
  · simp [balanceCredits, balanceDebits]
  · have bounds := credits_increase added
    exact ⟨bounds.2, bounds.1.le⟩
  · exact append (addValidatorToRegistry_push ok «matches»).2

/-- Deposits retained or postponed by the real pass are not charged in this interval. -/
def consumedDeposits {fork : Fork} (s t : BeaconState preset fork) (electra : .pectra ≤ fork) :
    Nat :=
  ((s.pendingDeposits electra).data.toList.map fun d => d.amount.toNat).sum -
    ((t.pendingDeposits electra).data.toList.map fun d => d.amount.toNat).sum

/-- The pending-deposit pass raises the balances at no more positions than it may read. -/
theorem pending_deposit_rises
    -- The states before and after the pass.
    {fork : Fork} (s t : BeaconState preset fork)
    -- The state `s` has one balance for each validator.
    («matches» : BalancesMatch s)
    -- The fork is Electra or later, so the state holds pending deposits.
    (electra : .pectra ≤ fork)
    -- The pass of pending deposits on `s` succeeds with the state `t`.
    (ok : processPendingDeposits config checks s electra = .ok t) :
    -- No balance falls.
    balanceDebits s t = 0 ∧
      -- The balances rise in all by at most the amount that leaves the pending deposits.
      balanceCredits s t ≤ consumedDeposits s t electra ∧
      -- The positions whose balance rises number at most the limit of pending deposits per epoch.
      ((Finset.range t.balances.data.size).filter fun i =>
        actualBalanceAt ⟨fork, s⟩ i < actualBalanceAt ⟨fork, t⟩ i).card ≤
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
  have fold (ds : List PendingDeposit) (s t : BeaconState preset fork)
      (hm : BalancesMatch s)
      (ok : ds.foldlM (applyPendingDeposit config checks) s = .ok t) :
      balanceDebits s t = 0 ∧
        balanceCredits s t ≤ (ds.map fun d => d.amount.toNat).sum ∧
        s.balances.data.size ≤ t.balances.data.size ∧
        ((Finset.range t.balances.data.size).filter fun i =>
          actualBalanceAt ⟨fork, s⟩ i < actualBalanceAt ⟨fork, t⟩ i).card ≤ ds.length := by
    induction ds generalizing s with
    | nil =>
      cases ok
      simp [balanceCredits, balanceDebits]
    | cons d ds ih =>
      simp only [List.foldlM_cons, bind_ok_iff] at ok
      obtain ⟨u, first, last⟩ := ok
      have hu := (applyPendingDeposit_kept first).1 hm
      have sizes : s.balances.data.size ≤ u.balances.data.size := by
        rcases applyPendingDeposit_cases first with rfl | ⟨_, first⟩ | ⟨_, first⟩
        · exact Nat.le_refl _
        · exact (sameSizes_increaseBalance first).2.ge
        · rw [(addValidatorToRegistry_push first hm).2, Array.size_push]
          omega
      -- One deposit leaves every balance but one where it was or lowers it.
      have single : ∃ j, ∀ i, i ≠ j →
          actualBalanceAt ⟨fork, u⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i := by
        rcases applyPendingDeposit_cases first with rfl | ⟨index, raised⟩ | ⟨_, added⟩
        · exact ⟨0, fun _ _ => Nat.le_refl _⟩
        · refine ⟨index.toNat, fun i apart => ?_⟩
          have kept := actualBalanceAt_increaseBalance raised i
          simp only [apart.symm, ↓reduceIte] at kept
          omega
        · refine ⟨s.balances.data.size, fun i apart => ?_⟩
          have balances := (addValidatorToRegistry_push added hm).2
          simp [actualBalanceAt, balances, Array.getElem?_push, apart]
      have a := deposit_credit_bound s u hm d first
      have b := ih u hu last
      have credits := credits_triangle_growing s u t b.2.2.1
      have debits := debits_triangle_growing s u t sizes
      obtain ⟨j, kept⟩ := single
      have subset : ((Finset.range t.balances.data.size).filter fun i =>
          actualBalanceAt ⟨fork, s⟩ i < actualBalanceAt ⟨fork, t⟩ i) ⊆
          insert j ((Finset.range t.balances.data.size).filter fun i =>
            actualBalanceAt ⟨fork, u⟩ i < actualBalanceAt ⟨fork, t⟩ i) := by
        intro i member
        rw [Finset.mem_filter] at member
        rw [Finset.mem_insert, Finset.mem_filter]
        by_cases rise : actualBalanceAt ⟨fork, u⟩ i < actualBalanceAt ⟨fork, t⟩ i
        · exact .inr ⟨member.1, rise⟩
        · left
          by_contra apart
          have := kept i apart
          omega
      have count := (Finset.card_le_card subset).trans (Finset.card_insert_le _ _)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      exact ⟨by omega, by omega, sizes.trans b.2.2.1, by omega⟩
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied ok
  have bounds := fold run.applied s run.next «matches» run.applies
  have amounts := (run.perm.map (fun d => d.amount.toNat)).sum_eq
  -- Postponed deposits return to the queue, so only applied amounts are consumed.
  have consumed : consumedDeposits s run.result electra =
      (run.applied.map fun d => d.amount.toNat).sum := by
    unfold consumedDeposits
    rw [run.split]
    change _ - (run.pending.data.toList.map _).sum = _
    rw [run.pushed]
    simp only [List.map_append, List.sum_append] at amounts ⊢
    omega
  rw [consumed]
  exact ⟨bounds.1, bounds.2.1, bounds.2.2.2.trans (run.appliedSublist.length_le.trans run.bounded)⟩

/-- This covers top-ups and withdrawn-key exceptions without charging an unprocessed queue. -/
theorem pending_deposit_bound {fork : Fork} (s t : BeaconState preset fork)
    («matches» : BalancesMatch s)
    (electra : .pectra ≤ fork)
    (ok : processPendingDeposits config checks s electra = .ok t) :
    balanceDebits s t = 0 ∧ balanceCredits s t ≤ consumedDeposits s t electra :=
  ⟨(pending_deposit_rises s t «matches» electra ok).1,
    (pending_deposit_rises s t «matches» electra ok).2.1⟩

/-- The real pass removes a prefix; slashed entries are dropped without a transfer. -/
def consumedConsolidations {fork : Fork} (s t : BeaconState preset fork)
    (electra : .pectra ≤ fork) : Nat :=
  (((s.pendingConsolidations electra).data.toList.take
    ((s.pendingConsolidations electra).data.size - (t.pendingConsolidations electra).data.size)).map
      fun c => match s.validators.data[c.sourceIndex.toNat]? with
        | none => 0
        | some v => if v.slashed then 0 else v.effectiveBalance.toNat).sum

/-- The pass moves at most the effective balance of each consumed, unslashed source.

Its credits and its debits are each at most that amount. -/
theorem consolidation_transfer_bound {fork : Fork} (s t : BeaconState preset fork)
    (electra : .pectra ≤ fork) (ok : processPendingConsolidations s electra = .ok t) :
    balanceCredits s t ≤ consumedConsolidations s t electra ∧
    balanceDebits s t ≤ consumedConsolidations s t electra := by
  let cost (s : BeaconState preset fork) (c : PendingConsolidation) : Nat :=
    match s.validators.data[c.sourceIndex.toNat]? with
    | none => 0
    | some v => if v.slashed then 0 else v.effectiveBalance.toNat
  have pass (cs : List PendingConsolidation) (epoch : Epoch)
      (s t : BeaconState preset fork) (read : Nat)
      (ok : passPendingConsolidations epoch s cs = .ok (t, read)) :
      read ≤ cs.length ∧ t.balances.data.size = s.balances.data.size ∧
      balanceCredits s t ≤ ((cs.take read).map (cost s)).sum ∧
      balanceDebits s t ≤ ((cs.take read).map (cost s)).sum := by
    induction cs generalizing s read with
    | nil =>
      cases ok
      simp [balanceCredits, balanceDebits]
    | cons c cs ih =>
      simp only [passPendingConsolidations, bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨v, found, ok⟩ := ok
      have found' : s.validators.data[c.sourceIndex.toNat]? = some v := by
        unfold getValidator at found
        split at found <;> cases found
        assumption
      split at ok
      · rename_i slashed
        simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
        obtain ⟨⟨u, n⟩, rest, rfl, rfl⟩ := ok
        have later := ih s n rest
        have head : cost s c = 0 := by simp [cost, found', slashed]
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, head, Nat.zero_add]
        exact ⟨Nat.succ_le_succ later.1, later.2⟩
      · rename_i notSlashed
        split at ok
        · cases ok
          simp [balanceCredits, balanceDebits]
        · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure,
            Except.ok.injEq, Prod.mk.injEq] at ok
          obtain ⟨balance, readBalance, lowered, lower, raised, raise,
            ⟨u, n⟩, rest, rfl, rfl⟩ := ok
          have later := ih raised n rest
          dsimp only at later
          have kept := (increaseBalance_validators raise).trans (decreaseBalance_validators lower)
          -- Transfers keep the registry, so every later cost uses the original effective balance.
          have costs : cost raised = cost s := by simp only [cost, kept]
          rw [costs] at later
          have lo := debits_decrease lower
          have up := credits_increase raise
          have size1 := (sameSizes_decreaseBalance lower).2
          have size2 := (sameSizes_increaseBalance raise).2
          have firstCredits := credits_triangle s lowered raised size2
          have firstDebits := debits_triangle s lowered raised size1.symm
          have nextCredits := credits_triangle s raised u later.2.1
          have nextDebits := debits_triangle s raised u (size2.trans size1).symm
          have cap : (min balance v.effectiveBalance).toNat ≤ v.effectiveBalance.toNat := by
            rw [UInt64.toNat_min]
            exact Nat.min_le_right _ _
          have head : cost s c = v.effectiveBalance.toNat := by
            simp [cost, found', notSlashed]
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, head]
          exact ⟨by simpa using Nat.succ_le_succ later.1,
            later.2.1.trans (size2.trans size1), by omega, by omega⟩
  obtain ⟨-, passed, read, left, pass', queue, rfl⟩ := processPendingConsolidations_eq ok
  have facts := pass _ _ s passed read pass'
  have count : (s.pendingConsolidations electra).data.size - left.data.size = read := by
    have le := facts.1
    simp only [Array.length_toList] at le
    rw [queue, Array.size_extract]
    omega
  refine ⟨?_, ?_⟩
  · simpa only [consumedConsolidations, count, balanceCredits, actualBalanceAt]
      using facts.2.2.1
  · simpa only [consumedConsolidations, count, balanceDebits, actualBalanceAt]
      using facts.2.2.2

/-- Withdrawals debit at most their amounts, and credit nothing.

From Gloas a withdrawal to a builder lowers the balance of the builder, so it debits nothing. -/
theorem withdrawal_debit_bound {fork : Fork} (s t : BeaconState preset fork)
    (withdrawals : Array Withdrawal) (ok : applyWithdrawals s withdrawals = .ok t) :
    balanceCredits s t = 0 ∧ balanceDebits s t ≤
      ((withdrawals.toList.filter fun w =>
        !(decide (.glamsterdam ≤ fork) && isBuilderIndex w.validatorIndex)).map
          fun w => w.amount.toNat).sum := by
  have one {s t : BeaconState preset fork} (w : Withdrawal)
      (ok : applyWithdrawal s w = .ok t) :
      balanceCredits s t = 0 ∧ balanceDebits s t ≤
        if !(decide (.glamsterdam ≤ fork) && isBuilderIndex w.validatorIndex) then
          w.amount.toNat else 0 := by
    obtain ⟨_, ⟨named, _, rfl⟩ | ⟨other, lowered⟩⟩ := applyWithdrawal_cases ok
    · simp [balanceCredits, balanceDebits, actualBalanceAt, BeaconState.putBuilder]
    · have kept : (!(decide (.glamsterdam ≤ fork) && isBuilderIndex w.validatorIndex)) = true := by
        by_cases gloas : .glamsterdam ≤ fork <;> simp_all
      simp only [kept, ↓reduceIte]
      exact debits_decrease lowered
  have fold (ws : List Withdrawal) (s t : BeaconState preset fork)
      (ok : ws.foldlM applyWithdrawal s = .ok t) :
      balanceCredits s t = 0 ∧
        balanceDebits s t ≤ ((ws.filter fun w =>
          !(decide (.glamsterdam ≤ fork) && isBuilderIndex w.validatorIndex)).map
            fun w => w.amount.toNat).sum ∧
        t.balances.data.size = s.balances.data.size := by
    induction ws generalizing s with
    | nil =>
      cases ok
      simp [balanceCredits, balanceDebits]
    | cons w ws ih =>
      simp only [List.foldlM_cons, bind_ok_iff] at ok
      obtain ⟨u, first, last⟩ := ok
      have a := one w first
      have b := ih u last
      have sizes := (sameSizes_applyWithdrawal first).2
      have credits := credits_triangle s u t b.2.2
      have debits := debits_triangle s u t sizes.symm
      refine ⟨by omega, ?_, b.2.2.trans sizes⟩
      rw [List.filter_cons]
      split <;> rename_i kept
      · simp only [kept, ↓reduceIte] at a
        simp only [List.map_cons, List.sum_cons]
        omega
      · simp only [kept, Bool.false_eq_true, ↓reduceIte] at a
        omega
  exact (fold withdrawals.toList s t (by simpa [applyWithdrawals,
    ← Array.foldlM_toList] using ok)).imp_right And.left

theorem excess_queue_debit {fork : Fork} (s t : BeaconState preset fork)
    (electra : .pectra ≤ fork) (i : ValidatorIndex) (balance : Gwei)
    (read : getBalance s i = .ok balance)
    (ok : queueExcessActiveBalance s electra i = .ok t) :
    balanceCredits s t = 0 ∧ balanceDebits s t ≤
      (balance.toNat - preset.MIN_ACTIVATION_BALANCE.toNat) := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps ok
  -- The balance that the run reads is the balance given.
  obtain rfl : run.balance = balance := Except.ok.inj (run.balanceOk.symm.trans read)
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  · have decreased : decreaseBalance s i
        (run.balance - preset.MIN_ACTIVATION_BALANCE) = .ok run.lowered := by
      simp only [decreaseBalance, read, bind, Except.bind]
      have eq : saturatingSub run.balance (run.balance - preset.MIN_ACTIVATION_BALANCE) =
          preset.MIN_ACTIVATION_BALANCE := by
        apply UInt64.toNat_inj.mp
        rw [toNat_saturatingSub, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)]
        have := UInt64.lt_iff_toNat_lt.mp above
        omega
      simpa [eq] using run.loweredOk above
    have bounds := debits_decrease decreased
    have balances : run.result.balances = run.lowered.balances := by
      rw [run.balances_result, ite_eq_left above]
    simpa [balanceCredits, balanceDebits, actualBalanceAt, balances,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)] using bounds
  · have balances : run.result.balances = s.balances := by
      rw [run.balances_result, ite_eq_right above]
    simp [balanceCredits, balanceDebits, actualBalanceAt, balances]

/-- The crossing queues balance instead of losing it; the debit is counted before later credits. -/
theorem electra_upgrade_debit (s : BeaconState preset .dencun) (t : BeaconState preset .pectra)
    (ok : upgradeToElectra config s = .ok t) :
    (∑ i ∈ Finset.range t.balances.data.size,
      (actualBalanceAt ⟨.pectra, t⟩ i - actualBalanceAt ⟨.dencun, s⟩ i)) = 0 ∧
    (∑ i ∈ Finset.range s.balances.data.size,
      (actualBalanceAt ⟨.dencun, s⟩ i - actualBalanceAt ⟨.pectra, t⟩ i)) ≤
      ((t.pendingDeposits (by decide)).data.toList.map fun d => d.amount.toNat).sum := by
  let queued (s : BeaconState preset .pectra) :=
    ((s.pendingDeposits (by decide)).data.toList.map fun d => d.amount.toNat).sum
  let bound (s t : BeaconState preset .pectra) :=
    t.balances.data.size = s.balances.data.size ∧ balanceCredits s t = 0 ∧
      balanceDebits s t + queued s ≤ queued t
  -- Each upgrade pass pays for its debit by appending the same amount to the queue.
  have excess (s t : BeaconState preset .pectra) (i : ValidatorIndex)
      (ok : queueExcessActiveBalance s (by decide) i = .ok t) : bound s t := by
    obtain ⟨run, _⟩ := queueExcessActiveBalance_steps ok
    have bounds := excess_queue_debit s t (by decide) i run.balance run.balanceOk ok
    obtain ⟨_, added, queue, amount⟩ := queueExcessActiveBalance_balance run.balanceOk ok
    have sum : queued t = queued s + (added.map fun d => d.amount.toNat).sum := by
      simp only [queued, queue, List.map_append, List.sum_append]
    have minimum : (min run.balance preset.MIN_ACTIVATION_BALANCE).toNat ≤
        preset.MIN_ACTIVATION_BALANCE.toNat := by
      rw [UInt64.toNat_min]
      exact Nat.min_le_right _ _
    exact ⟨(sameSizes_queueExcessActiveBalance ok).2, bounds.1, by omega⟩
  have pre (s t : BeaconState preset .pectra) (i : ValidatorIndex)
      (ok : queuePreActivation s (by decide) i = .ok t) : bound s t := by
    simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨v, _, b, read, pending, appended, u, setBalance, w, setValidator, rfl⟩ := ok
    have decreased : decreaseBalance s i b = .ok u := by
      simpa [decreaseBalance, read, bind, Except.bind, saturatingSub] using setBalance
    have bounds := debits_decrease decreased
    have size := (sameSizes_decreaseBalance decreased).2
    obtain ⟨_, rfl⟩ := setValidator_ok setValidator
    have sum : (pending.data.toList.map fun d => d.amount.toNat).sum = queued s + b.toNat := by
      rw [appendWithinLimit_data appended]
      simp [queued]
    refine ⟨size, bounds.1, ?_⟩
    change balanceDebits s u + queued s ≤ _
    change balanceDebits s u + queued s ≤
      (pending.data.toList.map fun d => d.amount.toNat).sum
    omega
  have compound (s t : BeaconState preset .pectra) (i : Nat)
      (ok : queueCompoundingExcess s (by decide) i = .ok t) : bound s t := by
    rcases queueCompoundingExcess_cases ok with rfl | ⟨_, -, -, queueOk⟩
    · simp [bound, balanceCredits, balanceDebits]
    · exact excess s t _ queueOk
  have fold {α : Type} (f : BeaconState preset .pectra → α →
      Except TransitionError (BeaconState preset .pectra))
      (step : ∀ s t a, f s a = .ok t → bound s t)
      (xs : List α) (s t : BeaconState preset .pectra)
      (ok : xs.foldlM f s = .ok t) : bound s t := by
    induction xs generalizing s with
    | nil => cases ok; simp [bound, balanceCredits, balanceDebits]
    | cons x xs ih =>
      simp only [List.foldlM_cons, bind_ok_iff] at ok
      obtain ⟨u, first, last⟩ := ok
      have a := step s u x first
      have b := ih u last
      have credits := credits_triangle s u t b.1
      have debits := debits_triangle s u t a.1.symm
      exact ⟨b.1.trans a.1, by omega, by omega⟩
  simp only [upgradeToElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨activationExit, _, earliestExit, _, exitChurn, _, consolidationChurn, _,
    u, first, last⟩ := ok
  have firstBound := fold _ pre _ _ u first
  have lastBound := fold _ compound _ u t last
  have trans {s u t : BeaconState preset .pectra} (a : bound s u) (b : bound u t) :
      bound s t := by
    have credits := credits_triangle s u t b.1
    have debits := debits_triangle s u t a.1.symm
    exact ⟨b.1.trans a.1, by omega, by omega⟩
  have combined := trans firstBound lastBound
  have before : ¬ Fork.pectra ≤ Fork.dencun := by decide
  simpa [bound, queued, balanceCredits, balanceDebits, actualBalanceAt,
    carryFields, carryList, before] using combined.2

end EthLib.Consensus
