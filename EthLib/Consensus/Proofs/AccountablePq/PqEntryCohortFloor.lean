module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryExits
public import EthLib.Consensus.Proofs.AccountablePq.PqEntryScore
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.SlashFloor
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.SeatDebits
public import EthLib.Consensus.Proofs.Transition.EligibilityGrant
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Transition.BlockCredits
import EthLib.Consensus.Proofs.Transition.EffectiveFall
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# A floor on the effective balances of the exiting keys, through the PQ entry

The floor starts from the least effective balance of the keys active and not exiting at `x`.

A key activated in the window enters at or above it, since activation needs a full reserve.

Over the window a key loses its flag and inactivity penalties, at most a fixed rate of its stake.

The rate reads the stake floor of the window, and the start score at `x` plus the bias per epoch.

A queued partial withdrawal can cut a balance to the activation balance in one epoch.

That epoch is charged at the largest effective balance, and only the last such epoch counts.

Before PQ a key also pays sync committee penalties, a fixed amount per seat and per slot.

The seats of the current and the next committees are read at `x`, and later ones are all seats.

The hysteresis of the effective balances then costs at most one increment and the downward band.

Take 34 million ETH staked, a stake floor near 30 million, one seat per key and a zero score.

Then a floor of 32 ETH at `x` keeps 30.6 ETH after 100 epochs, and a floor of 16 ETH keeps 14.6 ETH.

With a start score of 10,000, those are 29.9 ETH and 14.1 ETH.

The two committees read at `x` cover 257 to 512 epochs, by the position of `x` in its period.

Beyond them every seat counts, about 0.45 ETH per epoch, so the floor then falls fast.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The least capped stake of a key that is active, unslashed and not exiting at `x`.

Each such key counts the least of its effective balance and its balance plus the downward band.

The cap is `MAX_EFFECTIVE_BALANCE`, a reserve that every key holds when it activates. -/
def activeFloor (x : ForkedBeaconState preset) : Nat :=
  (x.state.validators.data.toList.zipIdx.map fun (v, i) =>
      if isActiveValidator v (getCurrentEpoch x.state) && !v.slashed &&
          v.exitEpoch == FAR_FUTURE_EPOCH then
        min v.effectiveBalance.toNat (actualBalanceAt x i + preset.downwardBand)
      else preset.MAX_EFFECTIVE_BALANCE.toNat).foldr min preset.MAX_EFFECTIVE_BALANCE.toNat

/-- The most seats that one key holds in a sync committee. -/
def maxSeats (committee : SyncCommittee preset) : Nat :=
  let keys := committee.pubkeys.toList
  (keys.map keys.count).foldr max 0

/-- The sync seats of one key over the slots of the window.

The committees of the current and the next period are read at `x`.

Later periods, and a state outside the sync committee forks, count every seat. -/
def syncSeatSlots (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  let n := driftHorizon x high
  let period := preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat
  -- The epochs left in the current period, then those of the next period.
  let first := min n (period - (getCurrentEpoch x.state).toNat % period)
  let second := min (n - first) period
  let all := preset.SYNC_COMMITTEE_SIZE.toNat
  let seats := if during : .altair ≤ x.fork ∧ x.fork < .pq then
      (maxSeats (x.state.currentSyncCommittee during).value,
        maxSeats (x.state.nextSyncCommittee during).value)
    else (all, all)
  preset.SLOTS_PER_EPOCH.toNat * (first * seats.1 + second * seats.2 + (n - first - second) * all)

/-- The loss of one key over the window that slashing does not cause.

The flag and inactivity penalties are taken at the start floor plus the downward band. -/
noncomputable def cohortKeyLoss (config : Config) (x : ForkedBeaconState preset) (high : Nat) :
    Nat :=
  let n := driftHorizon x high
  let score := startInactivityScore config x
  let lower := stakeFloorAtWith config true x high
  let sync := syncSeatSlots x high *
    Models.Network.PinTerms.syncEnvelope preset (stakeCeilingAtWith config true x high (n + 1))
  -- The penalties of a key at the floor plus the downward band, at each epoch.
  ((List.range n).map fun t =>
      epochPenalty preset config score (activeFloor x + preset.downwardBand) (lower t) t).sum +
    -- One epoch at the largest effective balance plus the sync debits.
    --
    -- It covers the epoch of a queued partial withdrawal.
    epochPenalty preset config score (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + sync)
      (lower (n - 1)) (n - 1) +
    -- The sync penalties, and one Gwei of rounding per epoch.
    sync + n

/-- The floor on the effective balance of an exiting key, through the PQ entry.

It is zero when the loss exceeds the start floor. -/
noncomputable def cohortFloor (config : Config) (x : ForkedBeaconState preset) (high : Nat) :
    Nat :=
  activeFloor x + 1 - preset.EFFECTIVE_BALANCE_INCREMENT.toNat - preset.downwardBand -
    cohortKeyLoss config x high

/-- The floor on the effective balance of an exiting key is positive.

It is a condition at `x`.

Take 34 million ETH staked, a stake floor near 30 million, one seat per key and a zero score.

After 100 epochs, a floor of 32 ETH at `x` keeps 30.6 ETH, and a floor of 16 ETH keeps 14.6 ETH.

A key with two seats loses a further 0.09 ETH per 100 epochs.

The seats are read at `x` only for two sync periods, 257 to 512 epochs on mainnet.

Past them every seat counts, about 0.45 ETH per epoch, so a longer window makes it fail. -/
def CohortFloorPositive (config : Config) (x : ForkedBeaconState preset) (high : Nat) : Prop :=
  0 < cohortFloor config x high

/-! ## The floor at the start -/

/-- A fold of `min` is at most its start value and at most each element. -/
private theorem foldr_min_le {l : List Nat} {c : Nat} :
    l.foldr min c ≤ c ∧ ∀ y ∈ l, l.foldr min c ≤ y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨(min_le_right _ _).trans ih.1, min_le_left _ _,
      fun y mem => (min_le_right _ _).trans (ih.2 y mem)⟩

/-- The floor at the start is at most `MAX_EFFECTIVE_BALANCE`. -/
theorem activeFloor_le_cap (x : ForkedBeaconState preset) :
    activeFloor x ≤ preset.MAX_EFFECTIVE_BALANCE.toNat :=
  foldr_min_le.1

/-- The floor at the start is at most the capped stake of a key active, unslashed and staying.

That stake is the least of its effective balance and its balance plus the downward band. -/
theorem activeFloor_le_of_active {x : ForkedBeaconState preset} {i : Nat} {v : Validator}
    (found : x.state.validators.data[i]? = some v)
    (active : isActiveValidator v (getCurrentEpoch x.state) = true) (unslashed : v.slashed = false)
    (staying : v.exitEpoch = FAR_FUTURE_EPOCH) :
    activeFloor x ≤ v.effectiveBalance.toNat ∧
      activeFloor x ≤ actualBalanceAt x i + preset.downwardBand := by
  have inside : (v, i) ∈ x.state.validators.data.toList.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simpa using found
  unfold activeFloor
  have le := (foldr_min_le (c := preset.MAX_EFFECTIVE_BALANCE.toNat)).2 _
    (List.mem_map_of_mem (f := fun (p : Validator × Nat) =>
      if isActiveValidator p.1 (getCurrentEpoch x.state) && !p.1.slashed &&
          p.1.exitEpoch == FAR_FUTURE_EPOCH then
        min p.1.effectiveBalance.toNat (actualBalanceAt x p.2 + preset.downwardBand)
      else preset.MAX_EFFECTIVE_BALANCE.toNat) inside)
  simp only [active, unslashed, staying, Bool.not_false, Bool.and_self, beq_self_eq_true,
    ↓reduceIte] at le
  exact ⟨le.trans (min_le_left _ _), le.trans (min_le_right _ _)⟩

/-! ## The seats of one key -/

/-- A fold of `max` is at least each element, and at most a bound of every element. -/
private theorem foldr_max_le {l : List Nat} :
    (∀ y ∈ l, y ≤ l.foldr max 0) ∧ ∀ b, (∀ y ∈ l, y ≤ b) → l.foldr max 0 ≤ b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨le_max_left _ _, fun y mem => (ih.1 y mem).trans (le_max_right _ _)⟩,
      fun b ⟨ha, hl⟩ => max_le ha (ih.2 b hl)⟩

/-- Each key holds at most the most seats of a sync committee. -/
theorem count_le_maxSeats (committee : SyncCommittee preset) (key : Cryptography.Bls.BLSPubkey) :
    committee.pubkeys.toList.count key ≤ maxSeats committee := by
  by_cases mem : key ∈ committee.pubkeys.toList
  · exact foldr_max_le.1 _ (List.mem_map_of_mem mem)
  · rw [List.count_eq_zero_of_not_mem mem]
    exact Nat.zero_le _

/-- The most seats of one key are at most the seats of the committee. -/
theorem maxSeats_le_size (committee : SyncCommittee preset) :
    maxSeats committee ≤ preset.SYNC_COMMITTEE_SIZE.toNat := by
  refine foldr_max_le.2 _ fun y mem => ?_
  obtain ⟨key, -, rfl⟩ := List.mem_map.mp mem
  exact (List.count_le_length).trans (by simp)

/-- The seat slots of one key are at most every seat at every slot of the window. -/
theorem syncSeatSlots_le (x : ForkedBeaconState preset) (high : Nat) :
    syncSeatSlots x high ≤ preset.SLOTS_PER_EPOCH.toNat *
      (driftHorizon x high * preset.SYNC_COMMITTEE_SIZE.toNat) := by
  unfold syncSeatSlots
  dsimp only
  apply Nat.mul_le_mul_left
  split
  · rename_i during
    have h1 := maxSeats_le_size (x.state.currentSyncCommittee during).value
    have h2 := maxSeats_le_size (x.state.nextSyncCommittee during).value
    have m1 := Nat.mul_le_mul_left
      (min (driftHorizon x high) (preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
        (getCurrentEpoch x.state).toNat % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat)) h1
    have m2 := Nat.mul_le_mul_left
      (min (driftHorizon x high - min (driftHorizon x high)
        (preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
          (getCurrentEpoch x.state).toNat % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat))
        preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) h2
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add m1 m2) _) ?_
    rw [← Nat.add_mul, ← Nat.add_mul]
    apply Nat.mul_le_mul_right
    omega
  · rw [← Nat.add_mul, ← Nat.add_mul]
    apply Nat.mul_le_mul_right
    omega

/-! ## The penalty of one epoch -/

/-- A quotient of a sum is at most the sum of the quotients plus one. -/
private theorem add_div_le (x y c : Nat) : (x + y) / c ≤ x / c + y / c + 1 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  rw [Nat.add_div hc]
  split <;> omega

/-- Two rounded rates grow by at most the growth of their argument plus one.

Otherwise they keep all but one of their argument. -/
private theorem two_rates_sub (a b c d W Δ : Nat) :
    a * (W + Δ) / b + (W + Δ) * c / d ≤ a * W / b + W * c / d + Δ + 1 ∨
      W ≤ a * W / b + W * c / d + 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    -- With one rate at zero, the other rate is the whole sum.
    by_cases slow : c < d
    · refine .inl ?_
      have split : (W + Δ) * c / d ≤ W * c / d + Δ * c / d + 1 := by
        rw [Nat.add_mul]
        exact add_div_le _ _ _
      have part : Δ * c / d ≤ Δ := Nat.div_le_of_le_mul (by nlinarith)
      simp only [Nat.div_zero, Nat.zero_add]
      omega
    · refine .inr ?_
      have : W ≤ W * c / d := Nat.le_div_iff_mul_le hd |>.mpr
        (Nat.mul_le_mul_left _ (Nat.le_of_not_lt slow))
      simp only [Nat.div_zero, Nat.zero_add]
      omega
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · by_cases slow : a < b
    · refine .inl ?_
      have split : a * (W + Δ) / b ≤ a * W / b + a * Δ / b + 1 := by
        rw [Nat.mul_add]
        exact add_div_le _ _ _
      have part : a * Δ / b ≤ Δ := Nat.div_le_of_le_mul (by nlinarith)
      simp only [Nat.div_zero, Nat.add_zero]
      omega
    · refine .inr ?_
      have : W ≤ a * W / b := Nat.le_div_iff_mul_le hb |>.mpr
        (by rw [Nat.mul_comm a]; exact Nat.mul_le_mul_left _ (Nat.le_of_not_lt slow))
      simp only [Nat.div_zero, Nat.add_zero]
      omega
  -- Both divisors are positive: compare the sum of the rates with one.
  by_cases slow : a * d + c * b < b * d
  · refine .inl ?_
    have split1 : a * (W + Δ) / b ≤ a * W / b + a * Δ / b + 1 := by
      rw [Nat.mul_add]
      exact add_div_le _ _ _
    have split2 : (W + Δ) * c / d ≤ W * c / d + Δ * c / d + 1 := by
      rw [Nat.add_mul]
      exact add_div_le _ _ _
    rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
    · simp
    -- The two rates of the growth `Δ` sum to less than `Δ`.
    have q1 : b * (a * Δ / b) ≤ a * Δ := Nat.mul_div_le _ _
    have q2 : d * (Δ * c / d) ≤ Δ * c := Nat.mul_div_le _ _
    have sum : b * d * (a * Δ / b + Δ * c / d) < b * d * Δ := by
      have e1 : b * d * (a * Δ / b + Δ * c / d) =
          d * (b * (a * Δ / b)) + b * (d * (Δ * c / d)) := by ring
      have e2 := Nat.mul_le_mul_left d q1
      have e3 := Nat.mul_le_mul_left b q2
      have e4 : d * (a * Δ) + b * (Δ * c) = Δ * (a * d + c * b) := by ring
      have e5 : Δ * (a * d + c * b) < Δ * (b * d) := Nat.mul_lt_mul_of_pos_left slow hΔ
      have e6 : Δ * (b * d) = b * d * Δ := by ring
      omega
    have lt := Nat.lt_of_mul_lt_mul_left sum
    omega
  · refine .inr ?_
    -- The rates sum to at least one, so they lose at most the two roundings.
    have r1 : a * W < b * (a * W / b) + b := by
      have := Nat.lt_mul_div_succ (a * W) hb
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    have r2 : W * c < d * (W * c / d) + d := by
      have := Nat.lt_mul_div_succ (W * c) hd
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    have m1 := Nat.mul_lt_mul_of_pos_left r1 hd
    have m2 := Nat.mul_lt_mul_of_pos_left r2 hb
    have big : b * d * W ≤ W * (a * d + c * b) := by
      rw [Nat.mul_comm (b * d)]
      exact Nat.mul_le_mul_left _ (Nat.le_of_not_lt slow)
    have key : b * d * W < b * d * (a * W / b + W * c / d + 2) := by
      have e1 : W * (a * d + c * b) = d * (a * W) + b * (W * c) := by ring
      have e2 : b * d * (a * W / b + W * c / d + 2) =
          d * (b * (a * W / b) + b) + b * (d * (W * c / d) + d) := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_left key
    omega

/-- A key above the floor keeps at least what a key at the floor keeps, less one Gwei. -/
theorem epochPenalty_sub {score lower t K c D : Nat} (hc : K ≤ c) :
    K - epochPenalty preset config score (K + D) lower t - 1 ≤
      c - epochPenalty preset config score (c + D) lower t := by
  obtain ⟨Δ, rfl⟩ := Nat.exists_eq_add_of_le hc
  have := two_rates_sub ((3 + BASE_REWARDS_PER_EPOCH.toNat) * preset.BASE_REWARD_FACTOR.toNat)
    (BASE_REWARDS_PER_EPOCH.toNat * lower.sqrt)
    (score + config.INACTIVITY_SCORE_BIAS.toNat * (t + 1)) (inactivityPenaltyDivisor preset config)
    (K + D) Δ
  unfold epochPenalty
  rw [show K + Δ + D = K + D + Δ by omega]
  omega

/-- The penalty grows with the weight, the epoch and the score, and falls with a positive floor. -/
theorem epochPenalty_mono {score score' w w' l l' t t' : Nat} (hscore : score ≤ score')
    (weight : w ≤ w') (lower : l' ≤ l) (pos : 0 < l') (epoch : t ≤ t') :
    epochPenalty preset config score w l t ≤ epochPenalty preset config score' w' l' t' := by
  unfold epochPenalty
  have root : 0 < l'.sqrt := Nat.sqrt_pos.mpr pos
  refine Nat.add_le_add (Nat.div_le_div (Nat.mul_le_mul_left _ weight)
    (Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt lower)) (Nat.mul_ne_zero (by decide) root.ne')) ?_
  refine Nat.div_le_div_right (Nat.mul_le_mul weight (Nat.add_le_add hscore ?_))
  exact Nat.mul_le_mul_left _ (by omega)

/-- A quotient is at most another when the cross products compare, for positive divisors. -/
private theorem div_le_div_cross {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (cross : a * d ≤ c * b) : a / b ≤ c / d := by
  rw [Nat.le_div_iff_mul_le hd]
  refine Nat.le_of_mul_le_mul_right ?_ hb
  calc a / b * d * b = (b * (a / b)) * d := by ring
    _ ≤ a * d := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
    _ ≤ c * b := cross

/-- The pass of one key fits the penalty of its epoch at its effective balance.

The pass reads a total active balance at least the floor `lower`, which is positive.

The score of the key at the pass, plus the bias, is within the score of the penalty. -/
theorem passPenaltyRate_le_epochPenalty {z : ForkedBeaconState preset} {i : Nat}
    {total : Gwei} (totalOk : getTotalActiveBalance z.state = .ok total) {score lower t : Nat}
    (floor : lower ≤ total.toNat) (positive : 0 < lower)
    (divisor : 0 < inactivityPenaltyDivisor preset config)
    (scored : (if altair : .altair ≤ z.fork then
        (((z.state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0) +
      config.INACTIVITY_SCORE_BIAS.toNat ≤ score + config.INACTIVITY_SCORE_BIAS.toNat * (t + 1)) :
    Models.Network.PinDrift.Internal.passPenaltyRate config z i ≤
      epochPenalty preset config score (effectiveAt z i) lower t := by
  have quotient : inactivityPenaltyDivisor preset config ≤ config.INACTIVITY_SCORE_BIAS.toNat *
      (EthLib.Consensus.parameters preset z.fork).INACTIVITY_PENALTY_QUOTIENT.toNat := by
    unfold inactivityPenaltyDivisor
    apply Nat.mul_le_mul_left
    simp only [EthLib.Consensus.parameters]
    split_ifs <;> omega
  have rootPos : 0 < lower.sqrt := Nat.sqrt_pos.mpr positive
  have roots : lower.sqrt ≤ total.toNat.sqrt := Nat.sqrt_le_sqrt floor
  unfold Models.Network.PinDrift.Internal.passPenaltyRate epochPenalty
  dsimp only
  rw [← getTotalActiveBalance_toNat totalOk]
  refine Nat.add_le_add ?_ ?_
  · -- The flag penalties take at most `40 / 64` of the base rate, within `7 / 4` of it.
    refine div_le_div_cross (Nat.mul_pos (by decide) (rootPos.trans_le roots))
      (Nat.mul_pos (by decide) rootPos) ?_
    simp only [TIMELY_SOURCE_WEIGHT, TIMELY_TARGET_WEIGHT, WEIGHT_DENOMINATOR,
      BASE_REWARDS_PER_EPOCH, UInt64.reduceToNat]
    have := Nat.mul_le_mul_left (preset.BASE_REWARD_FACTOR.toNat *
      effectiveAt z i) roots
    calc (14 + 26) * preset.BASE_REWARD_FACTOR.toNat * effectiveAt z i * (4 * lower.sqrt)
        = 160 * (preset.BASE_REWARD_FACTOR.toNat * effectiveAt z i * lower.sqrt) := by ring
      _ ≤ 448 * (preset.BASE_REWARD_FACTOR.toNat * effectiveAt z i * total.toNat.sqrt) := by
        omega
      _ = (3 + 4) * preset.BASE_REWARD_FACTOR.toNat * effectiveAt z i *
          (64 * total.toNat.sqrt) := by ring
  · -- The inactivity penalty reads a smaller score over a larger divisor.
    exact Nat.div_le_div (Nat.mul_le_mul_left _ scored) quotient divisor.ne'

/-! ## A queued partial withdrawal leaves the activation balance -/

/-- An amount that leaves the activation balance in the balance left keeps it in the balance.

The withdrawal leaves the total of a validator unchanged, or it leaves its balance at least that.
-/
private theorem appendWithdrawal_reset {fork : Fork} {state : BeaconState preset fork}
    {index : ValidatorIndex} {balance : Nat}
    (found : ((state.balances.data[index.toNat]?).map (·.toNat)).getD 0 = balance)
    {prior withdrawals after : Array Withdrawal} {next next' : WithdrawalIndex}
    {target : ValidatorIndex} {address : ExecutionAddress} {amount left : Gwei}
    (leftOk : getBalanceAfterWithdrawals state target (prior ++ withdrawals) = .ok left)
    (small : amount.toNat + preset.MIN_ACTIVATION_BALANCE.toNat ≤ left.toNat)
    (computed : appendWithdrawal withdrawals next target address amount = .ok (after, next')) :
    withdrawnFrom (prior ++ after) index = withdrawnFrom (prior ++ withdrawals) index ∨
      preset.MIN_ACTIVATION_BALANCE.toNat + withdrawnFrom (prior ++ after) index ≤
        balance := by
  simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at computed
  obtain ⟨_, _, rfl, rfl⟩ := computed
  rw [Array.append_push, withdrawnFrom_push]
  split
  · rename_i same
    subst same
    obtain ⟨_, read, sum⟩ := getBalanceAfterWithdrawals_ok leftOk
    rw [read, Option.map_some, Option.getD_some] at found
    subst found
    refine .inr ?_
    dsimp only
    omega
  · exact .inl (by simp)

/-- The loop of the queued partial withdrawals leaves the activation balance to a validator it pays.

The total of the validator stays at that of the prior withdrawals.

Otherwise the balance less the total stays at least `MIN_ACTIVATION_BALANCE`. -/
private theorem getPendingPartialWithdrawals_loop_reset {fork : Fork}
    {state : BeaconState preset fork} {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat}
    {index : ValidatorIndex} {balance : Nat}
    -- The balance of the validator at `index` is `balance`, or 0 when it has none.
    (found : ((state.balances.data[index.toNat]?).map (·.toNat)).getD 0 = balance) :
    -- For each rest of the queue, withdrawals so far, next index and count of processed entries:
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- The withdrawals so far pay it nothing, or leave it at least `MIN_ACTIVATION_BALANCE`.
    (withdrawnFrom (prior ++ withdrawals) index = withdrawnFrom prior index ∨
      preset.MIN_ACTIVATION_BALANCE.toNat + withdrawnFrom (prior ++ withdrawals) index ≤
        balance) →
    -- The loop gives `result`.
    getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next processed =
      .ok result →
    -- The result pays it nothing more, or leaves it at least `MIN_ACTIVATION_BALANCE`.
    withdrawnFrom (prior ++ result.withdrawals) index = withdrawnFrom prior index ∨
      preset.MIN_ACTIVATION_BALANCE.toNat + withdrawnFrom (prior ++ result.withdrawals) index ≤
        balance
  | [], _, _, _, _, holds, computed => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds
  | pending :: rest, _, _, _, _, holds, computed => by
    simp only [getPendingPartialWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact holds
    · simp only [bind_ok_iff] at computed
      obtain ⟨_, _, left, leftOk, computed⟩ := computed
      split at computed
      · rename_i eligible
        simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, rest'⟩ := computed
        simp only [isEligibleForPartialWithdrawals, Bool.and_eq_true, decide_eq_true_eq]
          at eligible
        -- The amount is at most the balance left less `MIN_ACTIVATION_BALANCE`.
        have small : (min (left - preset.MIN_ACTIVATION_BALANCE) pending.amount).toNat +
            preset.MIN_ACTIVATION_BALANCE.toNat ≤ left.toNat := by
          have lt := UInt64.lt_iff_toNat_lt.mp eligible.2
          have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt eligible.2)
          have le : (min (left - preset.MIN_ACTIVATION_BALANCE) pending.amount).toNat ≤
              (left - preset.MIN_ACTIVATION_BALANCE).toNat := by
            rw [UInt64.min_def]
            split
            · exact Nat.le_refl _
            · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp ‹_›))
          omega
        refine getPendingPartialWithdrawals_loop_reset found rest _ _ _ ?_ rest'
        rcases appendWithdrawal_reset found (liftAccessor_ok.mp leftOk) small appendedOk with
          same | reset
        · rwa [same]
        · exact .inr reset
      · exact getPendingPartialWithdrawals_loop_reset found rest _ _ _ holds computed

/-- A validator that the queued partial withdrawals pay keeps `MIN_ACTIVATION_BALANCE`.

The prior withdrawals do not pay the validator.

Either the queue pays it nothing, or its balance less what the queue pays is at least that. -/
theorem getPendingPartialWithdrawals_reset {fork : Fork} {state : BeaconState preset fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {next : WithdrawalIndex} {prior : Array Withdrawal} {result : WithdrawalsPart}
    -- The queue, after the withdrawals `prior`, gives `result`.
    (computed : getPendingPartialWithdrawals state electra next prior = .ok result)
    {index : ValidatorIndex} {balance : Nat}
    -- The balance of the validator at `index` is `balance`, or 0 when it has none.
    (found : ((state.balances.data[index.toNat]?).map (·.toNat)).getD 0 = balance)
    -- The withdrawals `prior` pay it nothing.
    (apart : withdrawnFrom prior index = 0) :
    -- The result pays it nothing, or leaves it at least `MIN_ACTIVATION_BALANCE`.
    withdrawnFrom result.withdrawals index = 0 ∨
      preset.MIN_ACTIVATION_BALANCE.toNat + withdrawnFrom result.withdrawals index ≤ balance := by
  unfold getPendingPartialWithdrawals at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  have holds := getPendingPartialWithdrawals_loop_reset (prior := prior) found _ _ _ _
    (.inl (by simp)) computed
  -- The prior withdrawals pay nothing to the validator.
  have split : ∀ r : Array Withdrawal,
      withdrawnFrom (prior ++ r) index = withdrawnFrom r index := by
    intro r
    unfold withdrawnFrom at apart ⊢
    simp only [Array.toList_append, List.filter_append, List.map_append, List.sum_append]
    omega
  rw [split, apart] at holds
  exact holds

/-- Before Gloas, a validator that the queue pays keeps the least of the reserve and its cap.

The reserve is `MIN_ACTIVATION_BALANCE`, and the validator is not yet withdrawable.

Either the queue pays it nothing, or its balance less the payload's withdrawals is at least that.
-/
theorem getExpectedWithdrawals_reset {fork : Fork} {state : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    -- The fork is before Gloas.
    (before : fork < .glamsterdam)
    -- The state expects the withdrawals `expected`.
    (computed : getExpectedWithdrawals state capella = .ok expected) {index : ValidatorIndex}
    -- The validator at `index` is `validator`.
    {validator : Validator} (found : state.validators.data[index.toNat]? = some validator)
    -- It is not yet withdrawable.
    (alive : getCurrentEpoch state < validator.withdrawableEpoch) {balance : Gwei}
    -- Its balance is `balance`.
    (held : state.balances.data[index.toNat]? = some balance) :
    -- The queue, none before Electra, pays `partials` and reads the entries that `expected` counts.
    ∃ partials next,
      (if electra : .pectra ≤ fork then
        getPendingPartialWithdrawals state electra (state.nextWithdrawalIndex capella) #[]
      else
        .ok
          { withdrawals := #[]
            withdrawalIndex := state.nextWithdrawalIndex capella
            processedCount := 0 }) =
        .ok
          { withdrawals := partials
            withdrawalIndex := next
            processedCount := expected.processedPartialWithdrawalsCount.toNat } ∧
      -- The queue pays it nothing, or its balance less all expected withdrawals keeps the floor.
      (withdrawnFrom partials index = 0 ∨
        -- The floor is the lesser of `MIN_ACTIVATION_BALANCE` and its cap.
        min preset.MIN_ACTIVATION_BALANCE.toNat
            (maxEffectiveBalanceAtFork preset fork validator).toNat ≤
          balance.toNat - withdrawnFrom expected.withdrawals index) := by
  obtain ⟨partials, next, partialsOk, floor⟩ :=
    getExpectedWithdrawals_sweep_floor before computed found alive held
  refine ⟨partials, next, partialsOk, ?_⟩
  by_cases electra : .pectra ≤ fork
  · simp only [electra, ↓reduceDIte] at partialsOk
    rcases getPendingPartialWithdrawals_reset partialsOk (index := index)
        (balance := balance.toNat) (by simp [held]) (by simp [withdrawnFrom]) with
      zero | reset
    · exact .inl zero
    · dsimp only at reset
      refine .inr (le_trans ?_ floor)
      exact min_le_min (by omega) (Nat.le_refl _)
  · simp only [electra, ↓reduceDIte] at partialsOk
    simp only [Except.ok.injEq, WithdrawalsPart.mk.injEq] at partialsOk
    exact .inl (by rw [← partialsOk.1]; simp [withdrawnFrom])

/-- From Gloas, a validator that the queue pays keeps the least of the reserve and its cap.

The registry has at most `2^40` keys, so the withdrawals of builders name no validator.

Either the queue pays it nothing, or its balance less the payload's withdrawals is at least that.
-/
theorem getExpectedWithdrawals_reset_gloas {fork : Fork} {state : BeaconState preset fork}
    -- The fork is Capella or later.
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The state expects the withdrawals `expected`.
    (computed : getExpectedWithdrawals state capella = .ok expected)
    -- The registry has at most `2^40` validators.
    (small : state.validators.data.size ≤ 2 ^ 40) {index : ValidatorIndex}
    -- The validator at `index` is `validator`.
    {validator : Validator} (found : state.validators.data[index.toNat]? = some validator)
    -- It is not yet withdrawable.
    (alive : getCurrentEpoch state < validator.withdrawableEpoch) {balance : Gwei}
    -- Its balance is `balance`.
    (held : state.balances.data[index.toNat]? = some balance) :
    -- The withdrawals of builders come first and give `builders`.
    ∃ builders next count partials next' count',
      getBuilderWithdrawals state gloas (state.nextWithdrawalIndex capella) #[] =
        .ok { withdrawals := builders, withdrawalIndex := next, processedCount := count } ∧
      -- The queue, after `builders`, pays `partials`.
      getPendingPartialWithdrawals state (Nat.le_trans (by decide) gloas) next builders =
        .ok { withdrawals := partials, withdrawalIndex := next', processedCount := count' } ∧
      -- The queue pays it nothing, or its balance less all expected withdrawals keeps the floor.
      (withdrawnFrom partials index = 0 ∨
        -- The floor is the lesser of `MIN_ACTIVATION_BALANCE` and its cap.
        min preset.MIN_ACTIVATION_BALANCE.toNat
            (maxEffectiveBalanceAtFork preset fork validator).toNat ≤
          balance.toNat - withdrawnFrom expected.withdrawals index) := by
  obtain ⟨builders, next, count, partials, next', count', buildersOk, partialsOk, floor⟩ :=
    getExpectedWithdrawals_sweep_floor_builders gloas computed small found alive held
  refine ⟨builders, next, count, partials, next', count', buildersOk, partialsOk, ?_⟩
  have notBuilder : isBuilderIndex index = false := isBuilderIndex_eq_false_of_lt (by
    have := (Array.getElem?_eq_some_iff.mp found).1
    omega)
  -- The withdrawals of builders name no validator.
  have builderOnly : AllBuilders builders := fun withdrawal member => by
    obtain ⟨_, -, named, -⟩ := getBuilderWithdrawals_pays buildersOk withdrawal member
    rw [named]
    exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
  rcases getPendingPartialWithdrawals_reset partialsOk (index := index)
      (balance := balance.toNat) (by simp [held])
      (withdrawnFrom_of_allBuilders builderOnly notBuilder) with zero | reset
  · exact .inl zero
  · dsimp only at reset
    refine .inr (le_trans ?_ floor)
    exact min_le_min (by omega) (Nat.le_refl _)

/-- Before Gloas, a withdrawal event that charges a queued payment to a key leaves the reserve.

The key keeps the least of `MIN_ACTIVATION_BALANCE` and its cap after the event. -/
theorem floorPartialDebit_reset {fork : Fork} {s : BeaconState preset fork}
    (early : fork < .glamsterdam) (capella : .shapella ≤ fork)
    (expected : ExpectedWithdrawals) (computed : getExpectedWithdrawals s capella = .ok expected)
    (event : BalanceEvent preset) (source : event.source = .withdrawals)
    (before : event.before = ⟨fork, s⟩)
    (paid : ∀ i : ValidatorIndex, actualBalanceAt event.after i.toNat =
      actualBalanceAt event.before i.toNat - withdrawnFrom expected.withdrawals i)
    (i : ValidatorIndex) (v : Validator) (found : s.validators.data[i.toNat]? = some v)
    (alive : getCurrentEpoch s < v.withdrawableEpoch) (matched : BalancesMatch s) :
    Apriori.Internal.floorPartialDebit i event = 0 ∨
      min preset.MIN_ACTIVATION_BALANCE.toNat (maxEffectiveBalanceAtFork preset fork v).toNat ≤
        actualBalanceAt event.after i.toNat := by
  rcases event with ⟨tag, start, finish, debit, credit⟩
  dsimp only at before
  subst start
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have insideBalance : i.toNat < s.balances.data.size := by rw [matched]; exact inside
  have held : s.balances.data[i.toNat]? = some s.balances.data[i.toNat] :=
    Array.getElem?_eq_some_iff.mpr ⟨insideBalance, rfl⟩
  obtain ⟨partials, next, partialOk, reset⟩ :=
    getExpectedWithdrawals_reset early computed found alive held
  have actual : actualBalanceAt ⟨fork, s⟩ i.toNat = s.balances.data[i.toNat].toNat := by
    simp [actualBalanceAt, held]
  have partialPaid : Apriori.Internal.floorPartialDebit i ⟨tag, ⟨fork, s⟩, finish, debit, credit⟩ =
      withdrawnFrom partials i := by
    unfold Apriori.Internal.floorPartialDebit
    dsimp only at source ⊢
    have noGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
    simp only [source, noGloas, ↓reduceIte, ↓reduceDIte]
    by_cases electra : .pectra ≤ fork
    · simp only [electra, ↓reduceDIte] at partialOk ⊢
      rw [partialOk]
    · simp only [electra, ↓reduceDIte, Except.ok.injEq, WithdrawalsPart.mk.injEq] at partialOk
      simp [electra, ← partialOk.1, withdrawnFrom]
  rw [paid, actual, partialPaid]
  exact reset

/-- From Gloas, a withdrawal event that charges a queued payment to a key leaves the reserve.

The key keeps the least of `MIN_ACTIVATION_BALANCE` and its cap after the event.

The registry has at most `2^40` keys. -/
theorem floorPartialDebit_reset_gloas {fork : Fork} {s : BeaconState preset fork}
    (gloas : .glamsterdam ≤ fork) (capella : .shapella ≤ fork)
    (expected : ExpectedWithdrawals) (computed : getExpectedWithdrawals s capella = .ok expected)
    (event : BalanceEvent preset) (source : event.source = .withdrawals)
    (before : event.before = ⟨fork, s⟩)
    (paid : ∀ i : ValidatorIndex, isBuilderIndex i = false →
      actualBalanceAt event.after i.toNat =
        actualBalanceAt event.before i.toNat - withdrawnFrom expected.withdrawals i)
    (i : ValidatorIndex) (v : Validator) (found : s.validators.data[i.toNat]? = some v)
    (alive : getCurrentEpoch s < v.withdrawableEpoch) (matched : BalancesMatch s)
    (small : s.validators.data.size ≤ 2 ^ 40) :
    Apriori.Internal.floorPartialDebit i event = 0 ∨
      min preset.MIN_ACTIVATION_BALANCE.toNat (maxEffectiveBalanceAtFork preset fork v).toNat ≤
        actualBalanceAt event.after i.toNat := by
  rcases event with ⟨tag, start, finish, debit, credit⟩
  dsimp only at before
  subst start
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  -- After a parent without its payload, the event charges nothing.
  by_cases full : isParentBlockFull s gloas = true
  swap
  · refine .inl ?_
    unfold Apriori.Internal.floorPartialDebit
    dsimp only at source ⊢
    simp [source, electra, gloas, full]
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have insideBalance : i.toNat < s.balances.data.size := by rw [matched]; exact inside
  have held : s.balances.data[i.toNat]? = some s.balances.data[i.toNat] :=
    Array.getElem?_eq_some_iff.mpr ⟨insideBalance, rfl⟩
  obtain ⟨builders, index, _, partials, _, _, buildersOk, partialOk, reset⟩ :=
    getExpectedWithdrawals_reset_gloas gloas computed small found alive held
  have actual : actualBalanceAt ⟨fork, s⟩ i.toNat = s.balances.data[i.toNat].toNat := by
    simp [actualBalanceAt, held]
  have partialPaid : Apriori.Internal.floorPartialDebit i ⟨tag, ⟨fork, s⟩, finish, debit, credit⟩ =
      withdrawnFrom partials i := by
    unfold Apriori.Internal.floorPartialDebit
    dsimp only at source ⊢
    simp only [source, electra, gloas, full, ↓reduceIte, ↓reduceDIte]
    rw [buildersOk]
    dsimp only
    rw [partialOk]
  have notBuilder := isBuilderIndex_eq_false_of_lt (Nat.lt_of_lt_of_le inside small)
  rw [paid i notBuilder, actual, partialPaid]
  exact reset

/-- A queued payment to a key leaves `MIN_ACTIVATION_BALANCE` in the balance before its event.

The key is not a builder index, so the withdrawals of builders do not pay it.

Either the event pays the key nothing from the queue, or its balance covers both. -/
theorem floorPartialDebit_reset_event (i : ValidatorIndex) (event : BalanceEvent preset)
    (notBuilder : isBuilderIndex i = false) :
    Apriori.Internal.floorPartialDebit i event = 0 ∨
      preset.MIN_ACTIVATION_BALANCE.toNat + Apriori.Internal.floorPartialDebit i event ≤
        actualBalanceAt event.before i.toNat := by
  unfold Apriori.Internal.floorPartialDebit
  split
  · split
    · rename_i electra
      split
      · rename_i gloas
        split
        · split
          · rename_i builders index count buildersOk
            split
            · rename_i partials next count' partialsOk
              -- The withdrawals of builders name no validator.
              have builderOnly : AllBuilders builders := fun withdrawal member => by
                obtain ⟨_, -, named, -⟩ := getBuilderWithdrawals_pays buildersOk withdrawal member
                rw [named]
                exact isBuilderIndex_convertBuilderIndexToValidatorIndex _
              exact getPendingPartialWithdrawals_reset partialsOk rfl
                (withdrawnFrom_of_allBuilders builderOnly notBuilder)
            · exact .inl rfl
          · exact .inl rfl
        · exact .inl rfl
      · split
        · rename_i partials next count partialsOk
          exact getPendingPartialWithdrawals_reset partialsOk rfl (by simp [withdrawnFrom])
        · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

/-- A withdrawal event of a step that pays a key from the queue leaves it its reserve.

The key keeps the least of `MIN_ACTIVATION_BALANCE` and its cap before the event.

The key is not a builder index, and the step does not cross into PQ. -/
theorem withdrawal_site_reset {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (caps : CapOrder preset)
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed x.fork y.fork) (holds : Invariant x.state)
    {events : List (BalanceEvent preset)} (replayed : step.balanceEvents = .ok events)
    (event : BalanceEvent preset) (member : event ∈ events)
    (source : event.source = .withdrawals) (i : ValidatorIndex) (v w : Validator)
    (initial : x.state.validators.data[i.toNat]? = some v)
    (final : y.state.validators.data[i.toNat]? = some w)
    (high : Nat) (epoch : (getCurrentEpoch event.before.state).toNat ≤ high + 1)
    (retained : high + 1 < w.exitEpoch.toNat ∨
      (high + 1 < v.withdrawableEpoch.toNat ∧
        0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat))
    (notBuilder : isBuilderIndex i = false) :
    ∃ u, event.before.state.validators.data[i.toNat]? = some u ∧
      maxEffectiveBalanceAtFork preset x.fork v ≤
        maxEffectiveBalanceAtFork preset event.before.fork u ∧
      (Apriori.Internal.floorPartialDebit i event = 0 ∨
        min preset.MIN_ACTIVATION_BALANCE.toNat
            (maxEffectiveBalanceAtFork preset event.before.fork u).toNat ≤
          actualBalanceAt event.after i.toNat) := by
  obtain ⟨u, found, cap, floor⟩ := Apriori.Internal.withdrawal_site_floor step caps small within
    holds replayed event member source i v w initial final high epoch retained
  refine ⟨u, found, cap, ?_⟩
  rcases floorPartialDebit_reset_event i event notBuilder with zero | reset
  · exact .inl zero
  · exact .inr (le_trans (min_le_min (by omega) (Nat.le_refl _)) floor)

open Apriori.Internal in
/-- A block that pays a key from the queue leaves it its reserve, less its later debits.

The reserve is the least of `MIN_ACTIVATION_BALANCE` and the key's cap at the start of the block.

The later debits are those of the events after the last queued payment to the key.

The key ends the block unslashed, with an exit beyond the window, and is not a builder index. -/
theorem block_reset_floor {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, s⟩ = false}
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    (small : .glamsterdam ≤ fork → t.validators.data.size ≤ 2 ^ 40)
    (holds : Invariant s) (caps : CapOrder preset)
    {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events)
    (i : ValidatorIndex) (v w : Validator) (initial : s.validators.data[i.toNat]? = some v)
    (final : t.validators.data[i.toNat]? = some w) (unslashed : w.slashed = false) (high : Nat)
    (endEpoch : (getCurrentEpoch t).toNat ≤ high + 1) (retained : high + 1 < w.exitEpoch.toNat)
    (capped : effectiveAt ⟨fork, s⟩ i.toNat ≤ (maxEffectiveBalanceAtFork preset fork v).toNat)
    (positive : 0 < (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat)
    (notBuilder : isBuilderIndex i = false)
    {pre post : List (BalanceEvent preset)} {reset : BalanceEvent preset}
    (split : events = pre ++ reset :: post) (paid : 0 < floorPartialDebit i reset)
    (later : (post.map (floorPartialDebit i)).sum = 0) :
    min preset.MIN_ACTIVATION_BALANCE.toNat (maxEffectiveBalanceAtFork preset fork v).toNat ≤
      actualBalanceAt ⟨fork, t⟩ i.toNat + (post.map (floorPenaltyDebit i.toNat)).sum := by
  let step := Step.block engine signed due ok
  have member : reset ∈ events := by rw [split]; simp
  have facts := step.balanceEvents_sites_any_fork (.refl fork) holds caps.compounding replayed
  have epochs : ∀ e ∈ events, (getCurrentEpoch e.before.state).toNat ≤ high + 1 := fun e mem =>
    (facts e mem).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans endEpoch
  -- The paying event is a withdrawal event, and it leaves the reserve.
  have source : reset.source = .withdrawals := by
    by_contra other
    simp [floorPartialDebit, other] at paid
  obtain ⟨u, -, cap, zero | floor⟩ := withdrawal_site_reset step caps small (.refl fork) holds
    replayed reset member source i v w initial final high (epochs reset member) (.inl retained)
    notBuilder
  · omega
  have low : min preset.MIN_ACTIVATION_BALANCE.toNat
      (maxEffectiveBalanceAtFork preset fork v).toNat ≤ actualBalanceAt reset.after i.toNat :=
    le_trans (min_le_min (Nat.le_refl _) (UInt64.le_iff_toNat_le.mp cap)) floor
  -- The events of the block form one chain of balances, from its start to its end.
  obtain ⟨p, first, second, path, parts, -, -, finish, linked, empty', start', finish', linked',
    -⟩ := step.balanceChain replayed
  have point : p = ⟨fork, s⟩ := by
    simp only [step, Step.balancePath] at path
    rcases path with ⟨_, rfl⟩ | impossible
    · rfl
    · simp at impossible
  subst p
  have chain : events.IsChain (fun e e' =>
      actualBalanceAt e.after i.toNat = actualBalanceAt e'.before i.toNat) := by
    rw [parts]
    exact (linked.imp (fun _ _ h => h i.toNat)).append
      (linked'.imp (fun _ _ h => h i.toNat))
      (fun e member e' member' => (finish e member i.toNat).trans
        (start' e' member' i.toNat).symm)
  have ends : ∀ e ∈ events.getLast?,
      actualBalanceAt e.after i.toNat = actualBalanceAt ⟨fork, t⟩ i.toNat := by
    rw [parts]
    cases second with
    | nil => simpa using fun e member => (finish e member i.toNat).trans (empty' rfl i.toNat).symm
    | cons e rest => simpa using fun e member => finish' e member i.toNat
  have tail : (reset :: post).IsChain (fun e e' =>
      actualBalanceAt e.after i.toNat = actualBalanceAt e'.before i.toNat) := by
    rw [split] at chain
    exact chain.right_of_append
  cases post with
  | nil =>
    -- The paying event is the last event of the block.
    have last := ends reset (by rw [split]; simp)
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    omega
  | cons first rest =>
    -- The events after the paying one keep the reserve, less their debits.
    have count := floorSlash_step_bound step caps (.refl fork) holds replayed i.toNat v w initial
      final
    have sub : (first :: rest).Sublist events := by
      rw [split]
      exact (List.sublist_cons_self reset _).trans (List.sublist_append_right pre _)
    have quiet : (first :: rest).countP (floorSlash i.toNat) = 0 := by
      have : (first :: rest).countP (floorSlash i.toNat) ≤ events.countP (floorSlash i.toNat) :=
        sub.countP_le
      simp only [unslashed, Bool.false_eq_true, ↓reduceIte] at count
      omega
    obtain ⟨final', done, -, finish'', debt, -, used⟩ :=
      (FloorTrace.nil (low := min preset.MIN_ACTIVATION_BALANCE.toNat
          (maxEffectiveBalanceAtFork preset fork v).toNat) (base := 0)
        (quotient := (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat)
        (a := ⟨actualBalanceAt reset.after i.toNat, 0, effectiveAt ⟨fork, s⟩ i.toNat,
          Option.none⟩)).step_events
        step caps small (.refl fork) holds replayed i v w initial final high epochs
        (fun e member pending => by
          have bound := (facts e member).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pending
          dsimp only at bound
          omega) retained
        (fun e member crossing => by
          have bound := (facts e member).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 crossing
          obtain ⟨before, after⟩ := bound
          dsimp only at before after
          exact Nat.not_le_of_lt before after)
        sub tail.tail
        (fun e member => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at member
          subst member
          exact (List.isChain_cons_cons.mp tail).1)
        (by simp [quiet])
        (max_le (min_le_right _ _) capped)
        (fun e member source c prior balance kept first =>
          prior.block_event holds caps replayed e (sub.subset member) source i v initial
            balance first (by simp only [kept]; exact Nat.le_refl _) positive (Nat.le_refl _))
    have marked : final'.slashedHigh = none := by
      cases flag : final'.slashedHigh with
      | none => rfl
      | some _ => simp [flag, quiet] at used
    have floor := done.balance_floor_general (by dsimp only; omega)
    rw [marked] at floor
    have lastAt := finish'' _ (List.getLast?_eq_some_getLast (by simp))
    have endAt := ends ((first :: rest).getLast (by simp)) (by
      rw [split, List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_eq_some_getLast (by simp)]
      simp)
    dsimp only at debt floor
    simp only [Option.elim] at floor
    omega

/-! ## The potential of one key -/

/-- One epoch keeps the balance of a key capped at `K`, less the penalty at `K` plus the band.

It also loses its other debits `S`, and one Gwei of rounding.

The epoch keeps the balance capped at `cap`, less its pass `P` and its debits `S`.

The pass is at most the penalty at the effective balance `E`.

That balance is within the band above the balance, and at most the cap. -/
theorem epoch_potential_step {pen : Nat → Nat} (mono : Monotone pen) {K D : Nat}
    (sub : ∀ c, K ≤ c → K - pen (K + D) - 1 ≤ c - pen (c + D))
    {b b' cap E P S : Nat} (hcap : K ≤ cap) (hE : E ≤ b + D) (hEcap : E ≤ cap)
    (seg : min b cap ≤ b' + P + S) (hP : P ≤ pen E) :
    min b K ≤ min b' K + (pen (K + D) + 1 + S) := by
  by_cases small : b ≤ K
  · -- Below `K` the pass is at most the penalty at `K` plus the band.
    have e1 : min b cap = b := min_eq_left (small.trans hcap)
    have e2 : min b K = b := min_eq_left small
    have le : pen E ≤ pen (K + D) := mono (by omega)
    rw [e1] at seg
    rw [e2]
    rcases le_total b' K with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega
  · -- Above `K` the key keeps at least what a key at `K` keeps.
    have big : K ≤ min b cap := le_min (by omega) hcap
    have e2 : min b K = K := min_eq_right (by omega)
    have le : pen E ≤ pen (min b cap + D) := mono (by
      rcases le_total b cap with h | h
      · rw [min_eq_left h]; exact hE
      · rw [min_eq_right h]; omega)
    have keep := sub _ big
    rw [e2]
    rcases le_total b' K with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega

/-- An epoch that resets the balance to at least `K` keeps `K`, less its pass and its debits. -/
theorem epoch_edge_step {K r b' P S edge : Nat} (reset : K ≤ r) (seg : r ≤ b' + P + S)
    (hP : P ≤ edge) : K ≤ min b' K + edge + S := by
  rcases le_total b' K with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

/-- A chain of epochs keeps the capped balance at the start, less the losses and one edge.

Each epoch loses at most its loss, or restarts at the start less the edge and its loss.

Only the last restart counts, so the edge is paid once. -/
theorem potential_chain (b loss : Nat → Nat) (K edge n : Nat)
    (step : ∀ j < n, min (b j) K ≤ min (b (j + 1)) K + loss j ∨
      min (b 0) K ≤ min (b (j + 1)) K + edge + loss j) :
    min (b 0) K ≤ min (b n) K + ((List.range n).map loss).sum + edge := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j lt => step j (by omega))
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rcases step n (by omega) with h | h <;> omega

/-! ## The loss of one key over the window -/

/-- A sum over a range splits into its parts. -/
private theorem sum_range_split (f g : Nat → Nat) (m : Nat) :
    ((List.range m).map fun j => f j + 1 + g j).sum =
      ((List.range m).map f).sum + m + ((List.range m).map g).sum := by
  induction m with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ih]
    omega

/-- A sum over a range grows with the range. -/
private theorem sum_range_mono (f : Nat → Nat) {m n : Nat} (le : m ≤ n) :
    ((List.range m).map f).sum ≤ ((List.range n).map f).sum := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

/-- The losses of a chain of window epochs fit the loss of one key.

Each epoch `j` loses the penalty at the floor plus the band, one Gwei, and its debits `S j`.

The debits fit the sync penalties, and the edge fits the epoch at the largest effective balance.

The chain has at most as many epochs as the window. -/
theorem chain_le_cohortKeyLoss (x : ForkedBeaconState preset) (high : Nat) {m : Nat}
    (within : m ≤ driftHorizon x high) (S : Nat → Nat) {edge : Nat}
    (debits : ((List.range m).map S).sum ≤ syncSeatSlots x high *
      Models.Network.PinTerms.syncEnvelope preset
        (stakeCeilingAtWith config true x high (driftHorizon x high + 1)))
    (hedge : edge ≤ epochPenalty preset config (startInactivityScore config x)
      (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + syncSeatSlots x high *
        Models.Network.PinTerms.syncEnvelope preset
          (stakeCeilingAtWith config true x high (driftHorizon x high + 1)))
      (stakeFloorAtWith config true x high (driftHorizon x high - 1)) (driftHorizon x high - 1)) :
    ((List.range m).map fun j => epochPenalty preset config (startInactivityScore config x)
        (activeFloor x + preset.downwardBand) (stakeFloorAtWith config true x high j) j + 1 +
          S j).sum + edge ≤ cohortKeyLoss config x high := by
  rw [sum_range_split]
  have mono := sum_range_mono (fun j => epochPenalty preset config (startInactivityScore config x)
    (activeFloor x + preset.downwardBand) (stakeFloorAtWith config true x high j) j) within
  unfold cohortKeyLoss
  dsimp only
  omega

/-- The floor of an exiting key is at most the effective-balance floor of the hysteresis.

That floor is the least of the start effective balance, the cap, and the balance floor `F`.

The balance floor `F` loses at most the downward band and the loss of one key from the start.

The start effective balance and the cap are at least the start floor, and the increment is positive.
-/
theorem cohortFloor_le_of_floor (x : ForkedBeaconState preset) (high : Nat) {F E0 capLow : Nat}
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (balance : activeFloor x ≤ F + preset.downwardBand + cohortKeyLoss config x high)
    (start : activeFloor x ≤ E0) (cap : activeFloor x ≤ capLow) :
    cohortFloor config x high ≤
      min E0 (min capLow (F + 1 - preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) := by
  unfold cohortFloor
  generalize activeFloor x = K at *
  generalize cohortKeyLoss config x high = L at *
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat = I at *
  refine le_min (by omega) (le_min (by omega) ?_)
  omega

/-! ## One epoch of a key along a run -/

open Models.Network in
/-- One epoch of an unslashed key keeps its balance capped at `K`, less its loss.

The loss is the penalty at `K` plus the band, and one Gwei.

The key also loses its sync debits and its partial payments.

The run stays in the epoch of `m`, or it ends with the slot step that leaves it.

The effective balance at `m` is within the band above the balance.

`K` is at most `MAX_EFFECTIVE_BALANCE`.

Each last state of the epoch that reads a total reads at least the positive floor `lower`.

The score of the key there, plus the bias, is within the score of the penalty. -/
theorem epoch_floor_step {g m n : ForkedBeaconState preset} (shared : Run config checks g m)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (positiveQ :
      0 < (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat)
    (r : Run config checks m n)
    (fits : .pectra ≤ m.fork ∨ (.altair ≤ m.fork ∧ n.fork ≤ m.fork))
    (small : .glamsterdam ≤ n.fork → n.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed m.fork n.fork)
    (shape : getCurrentEpoch n.state = getCurrentEpoch m.state ∨
      ∃ (z : ForkedBeaconState preset) (pre : Run config checks m z)
        (ok : advanceSlotAcross config checks z = .ok n),
        r = pre.snoc (Step.slot ok) ∧ getCurrentEpoch z.state = getCurrentEpoch m.state ∧
          (getCurrentEpoch n.state).toNat = (getCurrentEpoch m.state).toNat + 1)
    (i : Nat) (val : Validator) (found : m.state.validators.data[i]? = some val)
    (hact : val.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .fusaka ≤ m.fork)
    (vector : 0 < preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    (hexit : ∀ w, n.state.validators.data[i]? = some w →
      (getCurrentEpoch m.state).toNat + 1 < w.exitEpoch.toNat)
    (unslashed : val.slashed = false)
    (unslashedN : ∀ w, n.state.validators.data[i]? = some w → w.slashed = false)
    {K : Nat} (hK : K ≤ preset.MAX_EFFECTIVE_BALANCE.toNat)
    (hyst : effectiveAt m i ≤ actualBalanceAt m i + preset.downwardBand)
    {score lower t : Nat} (positive : 0 < lower)
    (divisor : 0 < inactivityPenaltyDivisor preset config)
    (pass : ∀ (z : ForkedBeaconState preset) (pre : Run config checks m z)
      (post : Run config checks z n), r = pre.append post →
      getCurrentEpoch z.state = getCurrentEpoch m.state →
      getCurrentEpoch m.state < getCurrentEpoch n.state → ∀ total,
      getTotalActiveBalance z.state = .ok total → lower ≤ total.toNat ∧
        (if altair : .altair ≤ z.fork then
            (((z.state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0) +
          config.INACTIVITY_SCORE_BIAS.toNat ≤
            score + config.INACTIVITY_SCORE_BIAS.toNat * (t + 1))
    {events : List (BalanceEvent preset)}
    (replayed : r.balanceEvents (getCurrentEpoch m.state).toNat = .ok events) :
    min (actualBalanceAt m i) K ≤ min (actualBalanceAt n i) K +
      (epochPenalty preset config score (K + preset.downwardBand) lower t + 1 +
        ((events.map (PinDrift.Internal.syncDebit i)).sum +
          (events.map (Apriori.Internal.floorPartialDebit i.toUInt64)).sum)) := by
  have capLe : preset.MAX_EFFECTIVE_BALANCE.toNat ≤
      (maxEffectiveBalanceAtFork preset m.fork val).toNat :=
    UInt64.le_iff_toNat_le.mp (Internal.minimum_cap caps val)
  have capEB : effectiveAt m i ≤ (maxEffectiveBalanceAtFork preset m.fork val).toNat := by
    have := Run.effectiveBalance_capped shared genesis caps val (Array.mem_of_getElem? found)
    have e : effectiveAt m i = val.effectiveBalance.toNat := by simp [effectiveAt, found]
    rw [e]
    exact UInt64.le_iff_toNat_le.mp this
  obtain ⟨z, pre, post, split, sameZ, ineq⟩ := PinDrift.Internal.epochFloor shared genesis caps
    delay positiveQ r fits small within shape i val found hact (fun _ => vector) hexit
    (fun flag => by simp [unslashed] at flag)
    (maxEffectiveBalanceAtFork preset m.fork val).toNat (Nat.min_le_right _ _) replayed
  -- No slashing penalty, since the key stays unslashed.
  have noSlash : ¬ (val.slashed = false ∧
      ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = true) := by
    rintro ⟨-, w, at', flag⟩
    simp [unslashedN w at'] at flag
  simp only [noSlash, ↓reduceIte, Nat.add_zero] at ineq
  have inside : i < m.state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have effEq : effectiveAt z i = effectiveAt m i := run_same_epoch_effective pre sameZ i inside
  -- The pass is at most the penalty at the effective balance.
  have passLe : (if getCurrentEpoch m.state < getCurrentEpoch n.state ∧
        ∃ total, getTotalActiveBalance z.state = .ok total then
          PinDrift.Internal.passPenaltyRate config z i else 0) ≤
      epochPenalty preset config score (effectiveAt m i) lower t := by
    split
    · rename_i h
      obtain ⟨cross, total, totalOk⟩ := h
      obtain ⟨floor, scored⟩ := pass z pre post split sameZ cross total totalOk
      rw [← effEq]
      exact passPenaltyRate_le_epochPenalty totalOk floor positive divisor scored
    · exact Nat.zero_le _
  exact epoch_potential_step (pen := fun w => epochPenalty preset config score w lower t)
    (fun a b le => epochPenalty_mono (Nat.le_refl _) le (Nat.le_refl _) positive (Nat.le_refl _))
    (fun c le => epochPenalty_sub le) (hK.trans capLe) hyst capEB (by omega) passLe

/-! ## The charges of a run -/

/-- A charge of a step names a validator of its input with no exit, at its effective balance.

The output of the step holds the validator with an exit. -/
theorem Step.charge_source {x y : ForkedBeaconState preset} (step : Step config checks x y)
    {c : DepartureCharge} (member : c ∈ step.departureCharges) :
    ∃ v, x.state.validators.data[c.index]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
      c.amount = v.effectiveBalance.toNat ∧
      ∃ v', y.state.validators.data[c.index]? = some v' ∧ v'.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  unfold Step.departureCharges at member
  obtain ⟨⟨v, i⟩, mem, produced⟩ := List.mem_filterMap.mp member
  have found := List.mem_zipIdx_iff_getElem?.mp mem
  simp only [Array.getElem?_toList] at found
  dsimp only at produced
  split at produced
  · cases produced
  · rename_i next read
    split at produced
    · rename_i flags
      simp only [Option.some.injEq] at produced
      subst produced
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at flags
      exact ⟨v, found, flags.1, rfl, next, read, flags.2⟩
    · cases produced

/-- A charge of a run comes from a step of the run that assigns the exit of its validator.

The validator is in the input of the step with no exit, and the charge is its effective balance.

The output of the step holds the validator with an exit. -/
theorem Run.charge_source {x y : ForkedBeaconState preset} (r : Run config checks x y)
    {c : DepartureCharge} (member : c ∈ r.departureCharges) :
    ∃ (u w : ForkedBeaconState preset) (step : Step config checks u w), r.Contains step ∧
      ∃ v, u.state.validators.data[c.index]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
        c.amount = v.effectiveBalance.toNat ∧
        ∃ v', w.state.validators.data[c.index]? = some v' ∧ v'.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  induction r with
  | nil => simp [Run.departureCharges] at member
  | snoc pre step ih =>
    simp only [Run.departureCharges, List.mem_append] at member
    rcases member with earlier | here
    · obtain ⟨u, w, inner, contained, rest⟩ := ih earlier
      exact ⟨u, w, inner, .earlier contained step, rest⟩
    · exact ⟨_, _, step, .last pre step, Step.charge_source step here⟩

/-! ## The last queued payment of a run -/

/-- A list with a positive sum splits at its last element of positive value. -/
private theorem last_positive_split {α : Type} (f : α → Nat) :
    ∀ l : List α, 0 < (l.map f).sum →
      ∃ pre a post, l = pre ++ a :: post ∧ 0 < f a ∧ (post.map f).sum = 0
  | [], positive => by simp at positive
  | a :: rest, positive => by
    by_cases later : 0 < (rest.map f).sum
    · obtain ⟨pre, b, post, rfl, pos, zero⟩ := last_positive_split f rest later
      exact ⟨a :: pre, b, post, rfl, pos, zero⟩
    · simp only [List.map_cons, List.sum_cons] at positive
      exact ⟨[], a, rest, rfl, by omega, by omega⟩

open Apriori.Internal in
/-- A slot step pays no key from the queue of partial withdrawals. -/
theorem slot_floorPartialDebit_zero {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) {events : List (BalanceEvent preset)}
    (replayed : (Step.slot ok).balanceEvents = .ok events) (i : ValidatorIndex) :
    (events.map (floorPartialDebit i)).sum = 0 :=
  List.sum_eq_zero fun _ member => by
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
    simp [floorPartialDebit, slot_events_no_withdrawals_any_fork ok replayed e inside]

open Apriori.Internal in
/-- A run that pays a key from the queue splits at the block of its last such payment.

The block records that payment in one event, and no later event of the run pays the key. -/
theorem Run.last_partial_split {m n : ForkedBeaconState preset} (r : Run config checks m n)
    (high : Nat) {events : List (BalanceEvent preset)}
    (replayed : r.balanceEvents high = .ok events)
    (i : ValidatorIndex) (paid : 0 < (events.map (floorPartialDebit i)).sum) :
    ∃ (fork : Fork) (s t : BeaconState preset fork) (engine : ExecutionEngine preset fork)
      (signed : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, s⟩ = false)
      (ok : applySignedBlock config checks engine s signed true = .ok t)
      (r1 : Run config checks m ⟨fork, s⟩) (r2 : Run config checks ⟨fork, t⟩ n)
      (first blockEvents second pre post : List (BalanceEvent preset))
      (reset : BalanceEvent preset),
      r = (r1.snoc (Step.block engine signed due ok)).append r2 ∧
      r1.balanceEvents high = .ok first ∧
      (Step.block engine signed due ok).balanceEvents = .ok blockEvents ∧
      r2.balanceEvents high = .ok second ∧
      events = first ++ blockEvents ++ second ∧
      blockEvents = pre ++ reset :: post ∧ 0 < floorPartialDebit i reset ∧
      (post.map (floorPartialDebit i)).sum = 0 ∧ (second.map (floorPartialDebit i)).sum = 0 := by
  induction r generalizing events with
  | nil =>
    simp only [Run.balanceEvents, pure, Except.pure, Except.ok.injEq] at replayed
    subst replayed
    simp at paid
  | @snoc mid last pre step ih =>
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    split at rest
    · rename_i inside
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨added, addedOk, rfl⟩ := rest
      by_cases here : 0 < (added.map (floorPartialDebit i)).sum
      · -- The last payment is in this step, which is a block.
        cases step with
        | slot ok => rw [slot_floorPartialDebit_zero ok addedOk i] at here; omega
        | block engine signed due ok =>
          obtain ⟨front, reset, back, rfl, pos, zero⟩ :=
            last_positive_split (floorPartialDebit i) added here
          exact ⟨_, _, _, engine, signed, due, ok, pre, .nil, prior, _, [], front, back, reset,
            rfl, priorOk, addedOk, rfl, by simp, rfl, pos, zero, rfl⟩
      · have earlier : 0 < (prior.map (floorPartialDebit i)).sum := by
          simp only [List.map_append, List.sum_append] at paid
          omega
        obtain ⟨fork, s, t, engine, signed, due, ok, r1, r2, first, blockEvents, second, front,
          back, reset, split, firstOk, blockOk, secondOk, eq, blockEq, pos, zero, secondZero⟩ :=
          ih priorOk earlier
        refine ⟨fork, s, t, engine, signed, due, ok, r1, r2.snoc step, first, blockEvents,
          second ++ added, front, back, reset, by rw [split]; rfl, firstOk, blockOk, ?_, ?_,
          blockEq, pos, zero, ?_⟩
        · simp [Run.balanceEvents, secondOk, inside, addedOk, pure, Except.pure, bind,
            Except.bind]
        · rw [eq]
          simp
        · simp only [List.map_append, List.sum_append]
          omega
    · rename_i outside
      simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      obtain ⟨fork, s, t, engine, signed, due, ok, r1, r2, first, blockEvents, second, front,
        back, reset, split, firstOk, blockOk, secondOk, eq, blockEq, pos, zero, secondZero⟩ :=
        ih priorOk paid
      refine ⟨fork, s, t, engine, signed, due, ok, r1, r2.snoc step, first, blockEvents,
        second, front, back, reset, by rw [split]; rfl, firstOk, blockOk, ?_, eq, blockEq, pos,
        zero, secondZero⟩
      simp [Run.balanceEvents, secondOk, outside, pure, Except.pure, bind, Except.bind]

/-! ## An epoch that pays a key from the queue -/

/-- Each step of an epoch run starts in the epoch of the run.

The run stays in its epoch, or it ends with the slot step that leaves it. -/
theorem epoch_run_starts {m n : ForkedBeaconState preset} {r : Run config checks m n}
    (shape : getCurrentEpoch n.state = getCurrentEpoch m.state ∨
      ∃ (z : ForkedBeaconState preset) (pre : Run config checks m z)
        (ok : advanceSlotAcross config checks z = .ok n),
        r = pre.snoc (Step.slot ok) ∧ getCurrentEpoch z.state = getCurrentEpoch m.state ∧
          (getCurrentEpoch n.state).toNat = (getCurrentEpoch m.state).toNat + 1)
    {u w : ForkedBeaconState preset} (step : Step config checks u w) (member : r.Contains step) :
    getCurrentEpoch u.state = getCurrentEpoch m.state := by
  rcases shape with same | ⟨z, pre, ok, rfl, hz, -⟩
  · exact Models.Network.PinDrift.Internal.step_start_epoch_eq r same step member
  · exact Models.Network.PinDrift.Internal.snoc_step_start_epoch_eq pre (Step.slot ok) hz step
      member

/-- A block step keeps the epoch. -/
theorem block_epoch_eq {fork : Fork} {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    (ok : applySignedBlock config checks engine s signed true = .ok t) :
    getCurrentEpoch t = getCurrentEpoch s := by
  obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
  simp only [getCurrentEpoch, processBlock_slot run.processedOk]

/-- The effective balance of a key reached from genesis is at most the largest cap. -/
theorem effectiveAt_le_electra {g z : ForkedBeaconState preset} (run : Run config checks g z)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (i : Nat) : effectiveAt z i ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
  unfold effectiveAt
  cases found : z.state.validators.data[i]? with
  | none => simp
  | some u =>
    have capped := UInt64.le_iff_toNat_le.mp
      (Run.effectiveBalance_capped run genesis caps u (Array.mem_of_getElem? found))
    have largest := maxEffectiveBalanceAtFork_le_largestEffectiveBalance preset z.fork u
    have a := UInt64.le_iff_toNat_le.mp caps.activation
    have b := UInt64.le_iff_toNat_le.mp caps.compounding
    simp only [Preset.largestEffectiveBalance] at largest
    simp only [Option.map_some, Option.getD_some]
    omega

open Models.Network Apriori.Internal in
/-- An epoch that pays an unslashed key from the queue keeps `MAX_EFFECTIVE_BALANCE`, less its loss.

The loss is the penalty at `MAX_EFFECTIVE_BALANCE_ELECTRA`, if the run ends the epoch.

It adds the key's sync debits.

The last payment leaves the reserve, and the rest of the epoch pays its pass and its sync debits.

The key is not a builder index, and the hypotheses are those of the floor of one epoch. -/
theorem epoch_reset_step {g m n : ForkedBeaconState preset} (shared : Run config checks g m)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (positiveQ :
      0 < (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat)
    (r : Run config checks m n)
    (fits : .pectra ≤ m.fork ∨ (.altair ≤ m.fork ∧ n.fork ≤ m.fork))
    (small : .glamsterdam ≤ n.fork → n.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed m.fork n.fork)
    (shape : getCurrentEpoch n.state = getCurrentEpoch m.state ∨
      ∃ (z : ForkedBeaconState preset) (pre : Run config checks m z)
        (ok : advanceSlotAcross config checks z = .ok n),
        r = pre.snoc (Step.slot ok) ∧ getCurrentEpoch z.state = getCurrentEpoch m.state ∧
          (getCurrentEpoch n.state).toNat = (getCurrentEpoch m.state).toNat + 1)
    (i : Nat) (val : Validator) (found : m.state.validators.data[i]? = some val)
    (hact : val.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .fusaka ≤ m.fork)
    (vector : 0 < preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    (hexit : ∀ w, n.state.validators.data[i]? = some w →
      (getCurrentEpoch m.state).toNat + 1 < w.exitEpoch.toNat)
    (unslashedN : ∀ w, n.state.validators.data[i]? = some w → w.slashed = false)
    (notBuilder : isBuilderIndex i.toUInt64 = false)
    {score lower t : Nat} (positive : 0 < lower)
    (divisor : 0 < inactivityPenaltyDivisor preset config)
    (pass : ∀ (z : ForkedBeaconState preset) (pre : Run config checks m z)
      (post : Run config checks z n), r = pre.append post →
      getCurrentEpoch z.state = getCurrentEpoch m.state →
      getCurrentEpoch m.state < getCurrentEpoch n.state → ∀ total,
      getTotalActiveBalance z.state = .ok total → lower ≤ total.toNat ∧
        (if altair : .altair ≤ z.fork then
            (((z.state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0) +
          config.INACTIVITY_SCORE_BIAS.toNat ≤
            score + config.INACTIVITY_SCORE_BIAS.toNat * (t + 1))
    {events : List (BalanceEvent preset)}
    (replayed : r.balanceEvents (getCurrentEpoch m.state).toNat = .ok events)
    (paid : 0 < (events.map (floorPartialDebit i.toUInt64)).sum) :
    preset.MAX_EFFECTIVE_BALANCE.toNat ≤ actualBalanceAt n i +
      (if getCurrentEpoch m.state < getCurrentEpoch n.state then
        epochPenalty preset config score preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat lower t
      else 0) +
      (events.map (PinDrift.Internal.syncDebit i)).sum := by
  have insideM : i < m.state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have hiv : i.toUInt64.toNat = i := toNat_toUInt64_of_indexable
    (run_justified_separated shared genesis).1.registryIndexable insideM
  obtain ⟨fork, s, t1, engine, signed, due, ok, r1, r2, first, blockEvents, second, front,
    back, reset, split, firstOk, blockOk, secondOk, eq, blockEq, pos, zero, secondZero⟩ :=
    Run.last_partial_split r _ replayed i.toUInt64 paid
  -- The forks and the epochs of the block.
  have mFork : m.fork ≤ fork := fork_le_of_chainSteps r1.chainSteps
  have nFork : fork ≤ n.fork := fork_le_of_chainSteps r2.chainSteps
  have member : r.Contains (Step.block engine signed due ok) := by
    rw [split, Run.contains_append]
    exact .inl (.last r1 _)
  have epochS : getCurrentEpoch s = getCurrentEpoch m.state :=
    epoch_run_starts shape _ member
  have epochT : getCurrentEpoch t1 = getCurrentEpoch m.state :=
    (block_epoch_eq ok).trans epochS
  have endLe : (getCurrentEpoch n.state).toNat ≤ (getCurrentEpoch m.state).toNat + 1 := by
    rcases shape with same | ⟨-, -, -, -, -, h⟩
    · rw [same]; omega
    · omega
  -- The key along the run, unslashed at the end of the block.
  have withinS : PqUncrossed m.fork fork := within.prefix nFork
  obtain ⟨v, foundS, lifeS⟩ := (r1.registryLifecycle withinS).validators i val found
  obtain ⟨w, foundT, lifeT⟩ := ((Run.nil.snoc (Step.block engine signed due ok)).registryLifecycle
    (.refl fork)).validators i v foundS
  have withinT : PqUncrossed fork n.fork := within.suffix mFork
  obtain ⟨wn, foundN, lifeN⟩ := (r2.registryLifecycle withinT).validators i w foundT
  have unslashedW : w.slashed = false := by
    cases flag : w.slashed
    · rfl
    · obtain ⟨w', found', flag'⟩ := r2.slashedPersistence i w foundT flag
      rw [unslashedN w' found'] at flag'
      cases flag'
  have retained : (getCurrentEpoch m.state).toNat + 1 < w.exitEpoch.toNat := by
    have late := hexit wn foundN
    by_cases set : w.exitEpoch = FAR_FUTURE_EPOCH
    · have bound := wn.exitEpoch.toNat_lt
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      rw [set, far]
      omega
    · rw [← lifeN.exitEpoch set]
      exact late
  -- The facts of the block that leaves the reserve.
  have holds : Invariant s := Run.invariant genesis.invariant (shared.append r1)
  have capped : effectiveAt ⟨fork, s⟩ i ≤ (maxEffectiveBalanceAtFork preset fork v).toNat := by
    have := Run.effectiveBalance_capped (shared.append r1) genesis caps v
      (Array.mem_of_getElem? foundS)
    have e : effectiveAt ⟨fork, s⟩ i = v.effectiveBalance.toNat := by simp [effectiveAt, foundS]
    rw [e]
    exact UInt64.le_iff_toNat_le.mp this
  have positiveF :
      0 < (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat := by
    rcases fits with electra | ⟨-, stays⟩
    · rw [minSlashingPenaltyQuotient_of_electra (Nat.le_trans electra mFork)]
      rwa [minSlashingPenaltyQuotient_of_electra electra] at positiveQ
    · rwa [Fork.ctorIdx_injective (Nat.le_antisymm (Nat.le_trans nFork stays) mFork)]
  have sizeT : t1.validators.data.size ≤ n.state.validators.data.size :=
    (r2.registryLifecycle withinT).size_le
  have reserve := block_reset_floor (fun gloas => sizeT.trans (small (Nat.le_trans gloas nFork)))
    holds caps blockOk i.toUInt64 v w (by rw [hiv]; exact foundS) (by rw [hiv]; exact foundT)
    unslashedW (getCurrentEpoch m.state).toNat (by rw [epochT]; omega)
    retained (by rw [hiv]; exact capped) positiveF notBuilder blockEq pos
    zero
  rw [hiv] at reserve
  -- The events of the block after the payment are sync debits, since a block pays no pass.
  have blockRun : (Run.nil.snoc (Step.block engine signed due ok)).balanceEvents
      (getCurrentEpoch m.state).toNat = .ok blockEvents := by
    simp only [Run.balanceEvents, pure, Except.pure, bind, Except.bind]
    rw [ite_eq_left (by rw [epochS]; omega), blockOk]
    rfl
  have free : PenaltyFree blockEvents :=
    epoch_penaltyFree (r := ⟨fork, s⟩) (s := ⟨fork, t1⟩)
      (Run.nil.snoc (Step.block engine signed due ok)) (block_epoch_eq ok)
      (getCurrentEpoch m.state).toNat blockRun
  have backSync : (back.map (floorPenaltyDebit i)).sum =
      (back.map (PinDrift.Internal.syncDebit i)).sum := by
    congr 1
    refine List.map_congr_left fun e inside => ?_
    have clean := free e (by rw [blockEq]; simp [inside])
    unfold floorPenaltyDebit penaltyDebit PinDrift.Internal.syncDebit
    rw [ite_eq_right (not_or.mpr clean), Nat.zero_add]
  -- The rest of the epoch, from the end of the block, keeps the capped balance less its debits.
  have startsRest : ∀ {u w' : ForkedBeaconState preset} (step : Step config checks u w'),
      r2.Contains step → getCurrentEpoch u.state = getCurrentEpoch t1 := by
    intro u w' step inside
    have whole : r.Contains step := by
      rw [split, Run.contains_append]
      exact .inr inside
    exact (epoch_run_starts shape step whole).trans epochT.symm
  have shapeRest : getCurrentEpoch n.state = getCurrentEpoch t1 ∨
      ∃ (z : ForkedBeaconState preset) (pre : Run config checks ⟨fork, t1⟩ z)
        (ok : advanceSlotAcross config checks z = .ok n),
        r2 = pre.snoc (Step.slot ok) ∧ getCurrentEpoch z.state = getCurrentEpoch t1 ∧
          (getCurrentEpoch n.state).toNat = (getCurrentEpoch t1).toNat + 1 := by
    rcases segment_slot_cases r2 startsRest with same | ⟨u, inner, boundary, eq2, hu, lt⟩
    · exact .inl same
    · refine .inr ⟨u, inner, boundary, eq2, hu, ?_⟩
      have := UInt64.lt_iff_toNat_lt.mp lt
      rw [hu, epochT] at this
      rw [epochT]
      omega
  have hactW : w.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .fusaka ≤ fork := by
    rcases hact with set | late
    · left
      have sameV := lifeS.activationEpoch set
      rw [lifeT.activationEpoch (by rw [sameV]; exact set), sameV]
      exact set
    · exact .inr (Nat.le_trans late mFork)
  have hexitW : ∀ w', n.state.validators.data[i]? = some w' →
      (getCurrentEpoch t1).toNat + 1 < w'.exitEpoch.toNat := by
    rw [epochT]
    exact hexit
  have secondOk' : r2.balanceEvents (getCurrentEpoch t1).toNat = .ok second := by
    rw [epochT]
    exact secondOk
  obtain ⟨z, pre', post', split2, sameZ, ineq⟩ := PinDrift.Internal.epochFloor
    (shared.append (r1.snoc (Step.block engine signed due ok))) genesis caps delay positiveF r2
    (fits.imp (fun e => Nat.le_trans e mFork)
      fun h => ⟨Nat.le_trans h.1 mFork, Nat.le_trans h.2 mFork⟩)
    small withinT shapeRest i w foundT hactW (fun _ => vector) hexitW
    (fun flag => by simp [unslashedW] at flag) preset.MAX_EFFECTIVE_BALANCE.toNat
    ((Nat.min_le_right _ _).trans (UInt64.le_iff_toNat_le.mp (Internal.minimum_cap caps w)))
    secondOk'
  -- The rest pays no slashing, and the pass is at most the penalty at the largest cap.
  have noSlash : ¬ (w.slashed = false ∧
      ∃ w', n.state.validators.data[i]? = some w' ∧ w'.slashed = true) := by
    rintro ⟨-, w', at', flag⟩
    simp [unslashedN w' at'] at flag
  simp only [noSlash, ↓reduceIte, Nat.add_zero, secondZero] at ineq
  have passLe : (if getCurrentEpoch t1 < getCurrentEpoch n.state ∧
        ∃ total, getTotalActiveBalance z.state = .ok total then
          PinDrift.Internal.passPenaltyRate config z i else 0) ≤
      (if getCurrentEpoch m.state < getCurrentEpoch n.state then
        epochPenalty preset config score preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat lower t
      else 0) := by
    split
    · rename_i h
      obtain ⟨cross, total, totalOk⟩ := h
      have crossM : getCurrentEpoch m.state < getCurrentEpoch n.state := epochT ▸ cross
      rw [ite_eq_left crossM]
      have whole : r = ((r1.snoc (Step.block engine signed due ok)).append pre').append post' := by
        rw [split, split2, Run.append_assoc]
      obtain ⟨floor, scored⟩ := pass z _ post' whole (sameZ.trans epochT) crossM total totalOk
      refine (passPenaltyRate_le_epochPenalty totalOk floor positive divisor scored).trans ?_
      exact epochPenalty_mono (Nat.le_refl _)
        (effectiveAt_le_electra
          ((shared.append (r1.snoc (Step.block engine signed due ok))).append pre') genesis caps i)
        (Nat.le_refl _) positive (Nat.le_refl _)
    · exact Nat.zero_le _
  -- The reserve covers `MAX_EFFECTIVE_BALANCE`, and the debits add up over the epoch.
  have capV := UInt64.le_iff_toNat_le.mp (Internal.minimum_cap caps (h := fork) v)
  have activation := UInt64.le_iff_toNat_le.mp caps.activation
  have sums : (events.map (PinDrift.Internal.syncDebit i)).sum =
      (first.map (PinDrift.Internal.syncDebit i)).sum +
        (front.map (PinDrift.Internal.syncDebit i)).sum +
        PinDrift.Internal.syncDebit i reset + (back.map (PinDrift.Internal.syncDebit i)).sum +
        (second.map (PinDrift.Internal.syncDebit i)).sum := by
    rw [eq, blockEq]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega
  have minLe : min preset.MIN_ACTIVATION_BALANCE.toNat
      (maxEffectiveBalanceAtFork preset fork v).toNat ≥ preset.MAX_EFFECTIVE_BALANCE.toNat :=
    le_min activation capV
  rw [backSync] at reserve
  rcases le_total (actualBalanceAt ⟨fork, t1⟩ i) preset.MAX_EFFECTIVE_BALANCE.toNat with h | h
  · rw [min_eq_left h] at ineq
    omega
  · rw [min_eq_right h] at ineq
    omega

open Models.Network Apriori.Internal in
/-- One epoch of an unslashed key keeps its balance capped at `K`, less its loss, from any state.

The loss is the penalty at `MAX_EFFECTIVE_BALANCE_ELECTRA`, if the run ends the epoch.

It adds the key's sync debits.

The start needs no hysteresis, and `K` is at most `MAX_EFFECTIVE_BALANCE`. -/
theorem epoch_free_step {g m n : ForkedBeaconState preset} (shared : Run config checks g m)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (positiveQ :
      0 < (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat)
    (r : Run config checks m n)
    (fits : .pectra ≤ m.fork ∨ (.altair ≤ m.fork ∧ n.fork ≤ m.fork))
    (small : .glamsterdam ≤ n.fork → n.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed m.fork n.fork)
    (shape : getCurrentEpoch n.state = getCurrentEpoch m.state ∨
      ∃ (z : ForkedBeaconState preset) (pre : Run config checks m z)
        (ok : advanceSlotAcross config checks z = .ok n),
        r = pre.snoc (Step.slot ok) ∧ getCurrentEpoch z.state = getCurrentEpoch m.state ∧
          (getCurrentEpoch n.state).toNat = (getCurrentEpoch m.state).toNat + 1)
    (i : Nat) (val : Validator) (found : m.state.validators.data[i]? = some val)
    (hact : val.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .fusaka ≤ m.fork)
    (vector : 0 < preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    (hexit : ∀ w, n.state.validators.data[i]? = some w →
      (getCurrentEpoch m.state).toNat + 1 < w.exitEpoch.toNat)
    (unslashedN : ∀ w, n.state.validators.data[i]? = some w → w.slashed = false)
    (notBuilder : isBuilderIndex i.toUInt64 = false)
    {score lower t : Nat} (positive : 0 < lower)
    (divisor : 0 < inactivityPenaltyDivisor preset config)
    (pass : ∀ (z : ForkedBeaconState preset) (pre : Run config checks m z)
      (post : Run config checks z n), r = pre.append post →
      getCurrentEpoch z.state = getCurrentEpoch m.state →
      getCurrentEpoch m.state < getCurrentEpoch n.state → ∀ total,
      getTotalActiveBalance z.state = .ok total → lower ≤ total.toNat ∧
        (if altair : .altair ≤ z.fork then
            (((z.state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0) +
          config.INACTIVITY_SCORE_BIAS.toNat ≤
            score + config.INACTIVITY_SCORE_BIAS.toNat * (t + 1))
    {events : List (BalanceEvent preset)}
    (replayed : r.balanceEvents (getCurrentEpoch m.state).toNat = .ok events)
    {K : Nat} (hK : K ≤ preset.MAX_EFFECTIVE_BALANCE.toNat) :
    min (actualBalanceAt m i) K ≤ min (actualBalanceAt n i) K +
      (if getCurrentEpoch m.state < getCurrentEpoch n.state then
        epochPenalty preset config score preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat lower t
      else 0) +
      (events.map (PinDrift.Internal.syncDebit i)).sum := by
  by_cases paid : 0 < (events.map (floorPartialDebit i.toUInt64)).sum
  · -- A payment from the queue resets the balance to the reserve.
    have reset := epoch_reset_step shared genesis caps delay positiveQ r fits small within shape i
      val found hact vector hexit unslashedN notBuilder positive divisor pass replayed paid
    have := Nat.min_le_right (actualBalanceAt m i) K
    rcases le_total (actualBalanceAt n i) K with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega
  have unpaid : (events.map (floorPartialDebit i.toUInt64)).sum = 0 := by omega
  have unslashed : val.slashed = false := by
    cases flag : val.slashed
    · rfl
    · obtain ⟨w', found', flag'⟩ := r.slashedPersistence i val found flag
      rw [unslashedN w' found'] at flag'
      cases flag'
  obtain ⟨z, pre, post, split, sameZ, ineq⟩ := PinDrift.Internal.epochFloor shared genesis caps
    delay positiveQ r fits small within shape i val found hact (fun _ => vector) hexit
    (fun flag => by simp [unslashed] at flag)
    (maxEffectiveBalanceAtFork preset m.fork val).toNat (Nat.min_le_right _ _) replayed
  have noSlash : ¬ (val.slashed = false ∧
      ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = true) := by
    rintro ⟨-, w, at', flag⟩
    simp [unslashedN w at'] at flag
  simp only [noSlash, ↓reduceIte, Nat.add_zero, unpaid] at ineq
  -- The pass is at most the penalty at the largest cap.
  have passLe : (if getCurrentEpoch m.state < getCurrentEpoch n.state ∧
        ∃ total, getTotalActiveBalance z.state = .ok total then
          PinDrift.Internal.passPenaltyRate config z i else 0) ≤
      (if getCurrentEpoch m.state < getCurrentEpoch n.state then
        epochPenalty preset config score preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat lower t
      else 0) := by
    split
    · rename_i h
      obtain ⟨cross, total, totalOk⟩ := h
      rw [ite_eq_left cross]
      obtain ⟨floor, scored⟩ := pass z pre post split sameZ cross total totalOk
      refine (passPenaltyRate_le_epochPenalty totalOk floor positive divisor scored).trans ?_
      exact epochPenalty_mono (Nat.le_refl _) (effectiveAt_le_electra (shared.append pre) genesis
        caps i) (Nat.le_refl _) positive (Nat.le_refl _)
    · exact Nat.zero_le _
  have capLe : K ≤ (maxEffectiveBalanceAtFork preset m.fork val).toNat :=
    hK.trans (UInt64.le_iff_toNat_le.mp (Internal.minimum_cap caps val))
  have least : min (actualBalanceAt m i) K ≤
      min (actualBalanceAt m i) (maxEffectiveBalanceAtFork preset m.fork val).toNat :=
    min_le_min_left _ capLe
  have := Nat.min_le_right (actualBalanceAt m i) K
  rcases le_total (actualBalanceAt n i) K with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

/-! ## The floor of one key along a branch -/

open Apriori.Internal

open Models.Network in
/-- The sync debits of key `i` along a run, replayed with the cut `high`. -/
def _root_.EthLib.Consensus.Run.keySync (i high : Nat) {a b : ForkedBeaconState preset}
    (r : Run config checks a b) :
    Nat :=
  match r.balanceEvents high with
  | .ok events => (events.map (PinDrift.Internal.syncDebit i)).sum
  | .error _ => 0

open Models.Network in
/-- The sync debits of a run are those of its replayed events. -/
theorem _root_.EthLib.Consensus.Run.keySync_eq {i high : Nat} {a b : ForkedBeaconState preset}
    {r : Run config checks a b} {events : List (BalanceEvent preset)}
    (replayed : r.balanceEvents high = .ok events) :
    r.keySync i high = (events.map (PinDrift.Internal.syncDebit i)).sum := by
  simp only [Run.keySync, replayed]

/-- The sync debits of two runs in turn add up. -/
theorem _root_.EthLib.Consensus.Run.keySync_append (i high : Nat) {a b c : ForkedBeaconState preset}
    (one : Run config checks a b) (two : Run config checks b c) :
    (one.append two).keySync i high = one.keySync i high + two.keySync i high := by
  obtain ⟨first, firstOk⟩ := one.balanceEvents_ok_any_fork high
  obtain ⟨second, secondOk⟩ := two.balanceEvents_ok_any_fork high
  rw [Run.keySync_eq (balanceEvents_append one two high firstOk secondOk),
    Run.keySync_eq firstOk, Run.keySync_eq secondOk]
  simp

/-- The standing facts of the floor of one key along a branch from `x` to `y`.

The branch is reached from genesis, starts from Electra and ends before PQ.

Each state of the branch reads a total of at least the floor `lower` at its epoch index.

The score of each key there, plus the bias, is within `score` plus the bias per epoch. -/
structure FloorSetting (config : Config) (checks : SignatureChecks) {preset : Preset}
    (g x y : ForkedBeaconState preset) where
  shared : Run config checks g x
  genesis : Genesis (config := config) (checks := checks) g
  caps : CapOrder preset
  bands : preset.IncrementWithinUpwardBand
  delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  vector : 0 < preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat
  divisor : 0 < inactivityPenaltyDivisor preset config
  positiveQ : 0 < (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
  electra : .pectra ≤ x.fork
  beforePq : y.fork < .pq
  small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40
  horizon : Nat
  lower : Nat → Nat
  positive : ∀ j < horizon, 0 < lower j
  anti : ∀ {j k}, j ≤ k → lower k ≤ lower j
  inside : ix x y < horizon
  score : Nat
  floor : ∀ (u : ForkedBeaconState preset) (_head : Run config checks x u)
    (_rest : Run config checks u y) (total : Gwei),
    getTotalActiveBalance u.state = .ok total → lower (ix x u) ≤ total.toNat
  scored : ∀ (u : ForkedBeaconState preset) (_head : Run config checks x u)
    (_rest : Run config checks u y) (i : Nat),
    (if altair : .altair ≤ u.fork then
        (((u.state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0) +
      config.INACTIVITY_SCORE_BIAS.toNat ≤
        score + config.INACTIVITY_SCORE_BIAS.toNat * (ix x u + 1)

/-- The penalty of one epoch at the largest effective balance, at the last epoch of the horizon. -/
noncomputable def FloorSetting.edge {g x y : ForkedBeaconState preset}
    (S : FloorSetting config checks g x y) : Nat :=
  epochPenalty preset config S.score preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    (S.lower (S.horizon - 1)) (S.horizon - 1)

/-- The loss of a key capped at `K` in the epoch of index `j`: the penalty and one Gwei. -/
noncomputable def FloorSetting.loss {g x y : ForkedBeaconState preset}
    (S : FloorSetting config checks g x y) (K j : Nat) : Nat :=
  epochPenalty preset config S.score (K + preset.downwardBand) (S.lower j) j + 1

namespace FloorSetting

variable {g x y : ForkedBeaconState preset} (S : FloorSetting config checks g x y)
include S

/-- A state of the branch is from Electra. -/
theorem electra_at {u : ForkedBeaconState preset} (head : Run config checks x u) :
    .pectra ≤ u.fork :=
  Nat.le_trans S.electra (fork_le_of_chainSteps head.chainSteps)

/-- A state of the branch is before PQ. -/
theorem beforePq_at {u : ForkedBeaconState preset} (rest : Run config checks u y) :
    u.fork < .pq :=
  Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) S.beforePq

/-- From Gloas a state of the branch has at most `2^40` keys. -/
theorem small_at {u : ForkedBeaconState preset} (rest : Run config checks u y) :
    .glamsterdam ≤ u.fork → u.state.validators.data.size ≤ 2 ^ 40 := fun gloas =>
  (registryGrows_of_chainSteps rest.chainSteps).trans
    (S.small (Nat.le_trans gloas (fork_le_of_chainSteps rest.chainSteps)))

/-- The slashing quotient of a state of the branch is positive. -/
theorem positiveQ_at {u : ForkedBeaconState preset} (head : Run config checks x u) :
    0 < (EthLib.Consensus.parameters preset u.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat := by
  have := S.positiveQ
  rwa [minSlashingPenaltyQuotient_of_electra S.electra,
    ← minSlashingPenaltyQuotient_of_electra (S.electra_at head)] at this

/-- The pass of an epoch segment of the branch reads the floor and the score of its index. -/
theorem pass_at {m n : ForkedBeaconState preset} (hm : Run config checks x m)
    (r : Run config checks m n) (rest : Run config checks n y) (i : Nat) :
    ∀ (z : ForkedBeaconState preset) (pre : Run config checks m z)
      (post : Run config checks z n), r = pre.append post →
      getCurrentEpoch z.state = getCurrentEpoch m.state →
      getCurrentEpoch m.state < getCurrentEpoch n.state → ∀ total,
      getTotalActiveBalance z.state = .ok total → S.lower (ix x m) ≤ total.toNat ∧
        (if altair : .altair ≤ z.fork then
            (((z.state.inactivityScores altair).data[i]?).map (·.toNat)).getD 0 else 0) +
          config.INACTIVITY_SCORE_BIAS.toNat ≤
            S.score + config.INACTIVITY_SCORE_BIAS.toNat * (ix x m + 1) := by
  intro z pre post _ sameZ _ total totalOk
  have same : ix x z = ix x m := by simp only [ix, sameZ]
  rw [← same]
  exact ⟨S.floor z (hm.append pre) (post.append rest) total totalOk,
    S.scored z (hm.append pre) (post.append rest) i⟩

/-- The penalty at the largest effective balance in an epoch of the branch fits the edge. -/
theorem edge_le {m n : ForkedBeaconState preset} (hm : Run config checks x m)
    (rest : Run config checks n y)
    (later : (getCurrentEpoch m.state).toNat < (getCurrentEpoch n.state).toNat) :
    epochPenalty preset config S.score preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
      (S.lower (ix x m)) (ix x m) ≤ S.edge := by
  have inside := S.inside
  have restEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps hm.chainSteps)
  simp only [ix] at inside ⊢
  exact epochPenalty_mono (Nat.le_refl _) (Nat.le_refl _) (S.anti (by omega))
    (S.positive _ (by omega)) (by omega)

open Models.Network Apriori.Internal in
/-- One epoch of the floor of a key, from an epoch start within the bands of hysteresis.

The key keeps `P0`, less the losses of the epochs so far, the constant `c` and its sync debits.

The constant `c` covers the edge, which pays a payment from the queue.

The epoch start after the slot is within the bands of hysteresis too. -/
theorem chain_step {a m q p : ForkedBeaconState preset} (ha : Run config checks x a)
    (rm : Run config checks a m) (ins : Run config checks m q)
    (ok : advanceSlotAcross config checks q = .ok p) (rest : Run config checks p y)
    (cm : getCurrentEpoch m.state = getCurrentEpoch q.state)
    (stepQ : (getCurrentEpoch p.state).toNat = (getCurrentEpoch q.state).toNat + 1)
    (i : Nat) (notBuilder : isBuilderIndex i.toUInt64 = false)
    (va : Validator) (founda : a.state.validators.data[i]? = some va)
    (activated : va.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (unslashedY : ∀ w, y.state.validators.data[i]? = some w → w.slashed = false)
    (exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w → (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat)
    {K P0 c : Nat} (hK : K ≤ preset.MAX_EFFECTIVE_BALANCE.toNat) (hP0 : P0 ≤ K)
    (hc : S.edge ≤ c)
    (hyst : effectiveAt m i ≤ actualBalanceAt m i + preset.downwardBand ∨
      P0 ≤ min (actualBalanceAt m i) K + ((List.range (ix x m)).map (S.loss K)).sum +
        rm.keySync i (getCurrentEpoch y.state).toNat)
    (claim : P0 ≤ min (actualBalanceAt m i) K + ((List.range (ix x m)).map (S.loss K)).sum + c +
      rm.keySync i (getCurrentEpoch y.state).toNat) :
    P0 ≤ min (actualBalanceAt p i) K + ((List.range (ix x p)).map (S.loss K)).sum + c +
      (rm.append (ins.snoc (Step.slot ok))).keySync i (getCurrentEpoch y.state).toNat ∧
    effectiveAt p i ≤ actualBalanceAt p i + preset.downwardBand := by
  have hm : Run config checks x m := ha.append rm
  have restEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps hm.chainSteps)
  have cmN : (getCurrentEpoch m.state).toNat = (getCurrentEpoch q.state).toNat :=
    congrArg UInt64.toNat cm
  have pPq := S.beforePq_at rest
  have mPq : m.fork < .pq := Nat.lt_of_le_of_lt (Nat.le_trans (fork_le_of_chainSteps ins.chainSteps)
    (Step.slot ok).chainStep.fork_le) pPq
  obtain ⟨val, found, life⟩ := (rm.registryLifecycle (.inl mPq)).validators i va founda
  have activatedM : val.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    rw [life.activationEpoch activated]
    exact activated
  have stepP : (getCurrentEpoch p.state).toNat = (getCurrentEpoch m.state).toNat + 1 := by omega
  have shape : getCurrentEpoch p.state = getCurrentEpoch m.state ∨
      ∃ (z : ForkedBeaconState preset) (pre : Run config checks m z)
        (ok' : advanceSlotAcross config checks z = .ok p),
        ins.snoc (Step.slot ok) = pre.snoc (Step.slot ok') ∧
          getCurrentEpoch z.state = getCurrentEpoch m.state ∧
          (getCurrentEpoch p.state).toNat = (getCurrentEpoch m.state).toNat + 1 :=
    .inr ⟨q, ins, ok, rfl, cm.symm, stepP⟩
  obtain ⟨eseg, hseg⟩ := (ins.snoc (Step.slot ok)).balanceEvents_ok_any_fork
    (getCurrentEpoch y.state).toNat
  have local_ : (ins.snoc (Step.slot ok)).balanceEvents (getCurrentEpoch m.state).toNat =
      .ok eseg := by
    rw [← balanceEvents_eq_of_endpoint_le (high := (getCurrentEpoch y.state).toNat)
      (localHigh := (getCurrentEpoch m.state).toNat) (ins.snoc (Step.slot ok)) (by omega)
      (by omega)]
    exact hseg
  have unslashedN : ∀ w, p.state.validators.data[i]? = some w → w.slashed = false := by
    intro w hw
    cases flag : w.slashed
    · rfl
    · obtain ⟨w', found', flag'⟩ := rest.slashedPersistence i w hw flag
      rw [unslashedY w' found'] at flag'
      cases flag'
  have hexit : ∀ w, p.state.validators.data[i]? = some w →
      (getCurrentEpoch m.state).toNat + 1 < w.exitEpoch.toNat := fun w hw => by
    have := exitLate p rest w hw
    omega
  have unslashedM : val.slashed = false := by
    cases flag : val.slashed
    · rfl
    · obtain ⟨w', found', flag'⟩ := (ins.snoc (Step.slot ok)).slashedPersistence i val found flag
      rw [unslashedN w' found'] at flag'
      cases flag'
  have inside := S.inside
  have pos : 0 < S.lower (ix x m) := S.positive _ (by simp only [ix] at inside ⊢; omega)
  have pass := S.pass_at hm (ins.snoc (Step.slot ok)) rest i
  have keySeg := Run.keySync_eq (i := i) hseg
  have ixP : ix x p = ix x m + 1 := by simp only [ix]; omega
  have sumP : ((List.range (ix x p)).map (S.loss K)).sum =
      ((List.range (ix x m)).map (S.loss K)).sum + S.loss K (ix x m) := by
    rw [ixP, List.range_succ, List.map_append, List.sum_append]
    simp
  have keyAll := Run.keySync_append i (getCurrentEpoch y.state).toNat rm (ins.snoc (Step.slot ok))
  have crossing : getCurrentEpoch m.state < getCurrentEpoch p.state :=
    UInt64.lt_iff_toNat_lt.mpr (by omega)
  refine ⟨?_, ?_⟩
  · rw [sumP, keyAll, keySeg]
    rcases hyst with hyst | free
    swap
    · -- Without hysteresis at the start, the epoch costs at most the edge.
      have step := epoch_free_step (S.shared.append hm) S.genesis S.caps S.delay
        (S.positiveQ_at hm) (ins.snoc (Step.slot ok)) (.inl (S.electra_at hm)) (S.small_at rest)
        (.inl pPq) shape i val found (.inl activatedM) S.vector hexit unslashedN notBuilder pos
        S.divisor pass local_ hK
      rw [ite_eq_left crossing] at step
      have edge := S.edge_le hm rest (by omega)
      omega
    by_cases paid : 0 < (eseg.map (floorPartialDebit i.toUInt64)).sum
    · -- A payment from the queue resets the key to the reserve, less the edge.
      have reset := epoch_reset_step (S.shared.append hm) S.genesis S.caps S.delay
        (S.positiveQ_at hm) (ins.snoc (Step.slot ok)) (.inl (S.electra_at hm)) (S.small_at rest)
        (.inl pPq) shape i val found (.inl activatedM) S.vector hexit unslashedN notBuilder pos
        S.divisor pass local_ paid
      rw [ite_eq_left crossing] at reset
      have edge := S.edge_le hm rest (by omega)
      have := Nat.min_le_right (actualBalanceAt m i) K
      rcases le_total (actualBalanceAt p i) K with h | h
      · rw [min_eq_left h]
        omega
      · rw [min_eq_right h]
        omega
    · have unpaid : (eseg.map (floorPartialDebit i.toUInt64)).sum = 0 := by omega
      have step := epoch_floor_step (S.shared.append hm) S.genesis S.caps S.delay
        (S.positiveQ_at hm) (ins.snoc (Step.slot ok)) (.inl (S.electra_at hm)) (S.small_at rest)
        (.inl pPq) shape i val found (.inl activatedM) S.vector hexit unslashedM unslashedN hK hyst
        pos S.divisor pass local_
      rw [unpaid] at step
      have lossEq : S.loss K (ix x m) = epochPenalty preset config S.score
          (K + preset.downwardBand) (S.lower (ix x m)) (ix x m) + 1 := rfl
      omega
  · obtain ⟨vp, foundP, -⟩ := ((ins.snoc (Step.slot ok)).registryLifecycle (.inl pPq)).validators
      i val found
    have electraQ : .pectra ≤ q.fork :=
      Nat.le_trans (S.electra_at hm) (fork_le_of_chainSteps ins.chainSteps)
    exact PinDrift.Internal.hysteresis_key (S.shared.append (hm.append (ins.snoc (Step.slot ok))))
      S.genesis (hysteresis_of_crossing_slot_from_electra ok (.inl pPq) S.bands (.inr electraQ)
        (by omega)) foundP

omit S in
/-- A run has no sync debits. -/
theorem keySync_nil (i high : Nat) {a : ForkedBeaconState preset} :
    (Run.nil : Run config checks a a).keySync i high = 0 :=
  Run.keySync_eq (events := []) rfl

/-- The potential claim holds at the start of the epoch of every state of the branch from `a`.

The key is unslashed at the end `y`, and it never exits before the end.

The start `a` is within the bands of hysteresis, and the claim holds there. -/
theorem chain {a : ForkedBeaconState preset} (ha : Run config checks x a)
    (i : Nat) (notBuilder : isBuilderIndex i.toUInt64 = false)
    (va : Validator) (founda : a.state.validators.data[i]? = some va)
    (activated : va.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (unslashedY : ∀ w, y.state.validators.data[i]? = some w → w.slashed = false)
    (exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w → (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat)
    {K P0 c : Nat} (hK : K ≤ preset.MAX_EFFECTIVE_BALANCE.toNat) (hP0 : P0 ≤ K)
    (hc : S.edge ≤ c)
    (hystA : effectiveAt a i ≤ actualBalanceAt a i + preset.downwardBand ∨
      P0 ≤ min (actualBalanceAt a i) K + ((List.range (ix x a)).map (S.loss K)).sum)
    (start : P0 ≤ min (actualBalanceAt a i) K + ((List.range (ix x a)).map (S.loss K)).sum + c)
    {p : ForkedBeaconState preset} (rp : Run config checks a p) :
    ∀ (_rest : Run config checks p y), ∃ (m : ForkedBeaconState preset)
      (rm : Run config checks a m) (ins : Run config checks m p),
      rp = rm.append ins ∧ getCurrentEpoch m.state = getCurrentEpoch p.state ∧
      (effectiveAt m i ≤ actualBalanceAt m i + preset.downwardBand ∨
        P0 ≤ min (actualBalanceAt m i) K + ((List.range (ix x m)).map (S.loss K)).sum +
          rm.keySync i (getCurrentEpoch y.state).toNat) ∧
      P0 ≤ min (actualBalanceAt m i) K + ((List.range (ix x m)).map (S.loss K)).sum + c +
        rm.keySync i (getCurrentEpoch y.state).toNat := by
  induction rp with
  | nil =>
    intro _
    refine ⟨a, .nil, .nil, rfl, rfl, hystA.imp_right fun free => ?_, ?_⟩ <;>
      rw [keySync_nil] <;> omega
  | @snoc q p' pre step ih =>
    intro rest
    obtain ⟨m, rm, ins, eq, cm, hyst, claim⟩ := ih ((Run.nil.snoc step).append rest)
    by_cases same : getCurrentEpoch p'.state = getCurrentEpoch q.state
    · refine ⟨m, rm, ins.snoc step, ?_, cm.trans same.symm, hyst, claim⟩
      rw [eq]
      rfl
    · have bound := ChainStep.epoch_le_succ step.chainStep
      have order := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
      have differ : (getCurrentEpoch p'.state).toNat ≠ (getCurrentEpoch q.state).toNat :=
        fun h => same (UInt64.toNat_inj.mp h)
      cases step with
      | block engine signed due ok => exact absurd (block_epoch_eq ok) same
      | slot ok =>
        obtain ⟨claim', hystP⟩ := S.chain_step ha rm ins ok rest cm (by omega) i notBuilder va
          founda activated unslashedY exitLate hK hP0 hc hyst claim
        refine ⟨p', rm.append (ins.snoc (Step.slot ok)), .nil, ?_, rfl, .inl hystP, claim'⟩
        rw [eq]
        rfl

open Models.Network in
/-- A state of the branch from `a` before the last epoch keeps the potential claim.

The claim reads the losses of the epochs before its own, `c` and the sync debits so far. -/
theorem claim_at {a : ForkedBeaconState preset} (ha : Run config checks x a)
    (i : Nat) (notBuilder : isBuilderIndex i.toUInt64 = false)
    (va : Validator) (founda : a.state.validators.data[i]? = some va)
    (activated : va.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (unslashedY : ∀ w, y.state.validators.data[i]? = some w → w.slashed = false)
    (exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w → (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat)
    {K P0 c : Nat} (hK : K ≤ preset.MAX_EFFECTIVE_BALANCE.toNat) (hP0 : P0 ≤ K)
    (hc : S.edge ≤ c)
    (hystA : effectiveAt a i ≤ actualBalanceAt a i + preset.downwardBand ∨
      P0 ≤ min (actualBalanceAt a i) K + ((List.range (ix x a)).map (S.loss K)).sum)
    (start : P0 ≤ min (actualBalanceAt a i) K + ((List.range (ix x a)).map (S.loss K)).sum + c)
    {p : ForkedBeaconState preset} (rp : Run config checks a p) (rest : Run config checks p y)
    (before : (getCurrentEpoch p.state).toNat < (getCurrentEpoch y.state).toNat) :
    P0 ≤ min (actualBalanceAt p i) K + ((List.range (ix x p)).map (S.loss K)).sum + c +
      rp.keySync i (getCurrentEpoch y.state).toNat := by
  obtain ⟨m, rm, ins, eq, cm, -, claim⟩ := S.chain ha i notBuilder va founda activated unslashedY
    exitLate hK hP0 hc hystA start rp rest
  have hm : Run config checks x m := ha.append rm
  have restEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  have cmN : (getCurrentEpoch m.state).toNat = (getCurrentEpoch p.state).toNat :=
    congrArg UInt64.toNat cm
  have pPq := S.beforePq_at rest
  have mPq : m.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps ins.chainSteps) pPq
  obtain ⟨val, found, life⟩ := (rm.registryLifecycle (.inl mPq)).validators i va founda
  have activatedM : val.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    rw [life.activationEpoch activated]
    exact activated
  obtain ⟨events, replayed⟩ := ins.balanceEvents_ok_any_fork (getCurrentEpoch y.state).toNat
  have local_ : ins.balanceEvents (getCurrentEpoch m.state).toNat = .ok events := by
    rw [← balanceEvents_eq_of_endpoint_le (high := (getCurrentEpoch y.state).toNat)
      (localHigh := (getCurrentEpoch m.state).toNat) ins (by omega) (by omega)]
    exact replayed
  have unslashedN : ∀ w, p.state.validators.data[i]? = some w → w.slashed = false := by
    intro w hw
    cases flag : w.slashed
    · rfl
    · obtain ⟨w', found', flag'⟩ := rest.slashedPersistence i w hw flag
      rw [unslashedY w' found'] at flag'
      cases flag'
  have hexit : ∀ w, p.state.validators.data[i]? = some w →
      (getCurrentEpoch m.state).toNat + 1 < w.exitEpoch.toNat := fun w hw => by
    have := exitLate p rest w hw
    omega
  have positive := S.positive 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) S.inside)
  -- The rest of the epoch has no pass.
  have step := epoch_free_step (score := S.score) (t := 0) (S.shared.append hm) S.genesis S.caps
    S.delay (S.positiveQ_at hm) ins (.inl (S.electra_at hm)) (S.small_at rest) (.inl pPq)
    (.inl cm.symm) i val found (.inl activatedM) S.vector hexit unslashedN notBuilder positive
    S.divisor (fun _ _ _ _ _ cross => absurd cross (by rw [cm]; exact UInt64.lt_irrefl _))
    local_ hK
  rw [ite_eq_right (fun cross => absurd cross (by rw [cm]; exact UInt64.lt_irrefl _)),
    Nat.add_zero] at step
  have ixEq : ix x p = ix x m := by simp only [ix, cmN]
  rw [eq, Run.keySync_append, Run.keySync_eq (i := i) replayed, ixEq]
  omega

/-- The first state of the last epoch of the branch keeps the potential claim too. -/
theorem claim_end {a zz n : ForkedBeaconState preset} (ha : Run config checks x a)
    (i : Nat) (notBuilder : isBuilderIndex i.toUInt64 = false)
    (va : Validator) (founda : a.state.validators.data[i]? = some va)
    (activated : va.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (unslashedY : ∀ w, y.state.validators.data[i]? = some w → w.slashed = false)
    (exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w → (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat)
    {K P0 c : Nat} (hK : K ≤ preset.MAX_EFFECTIVE_BALANCE.toNat) (hP0 : P0 ≤ K)
    (hc : S.edge ≤ c)
    (hystA : effectiveAt a i ≤ actualBalanceAt a i + preset.downwardBand ∨
      P0 ≤ min (actualBalanceAt a i) K + ((List.range (ix x a)).map (S.loss K)).sum)
    (start : P0 ≤ min (actualBalanceAt a i) K + ((List.range (ix x a)).map (S.loss K)).sum + c)
    (pre0 : Run config checks a zz) (ok : advanceSlotAcross config checks zz = .ok n)
    (rest0 : Run config checks n y)
    (stepN : (getCurrentEpoch n.state).toNat = (getCurrentEpoch zz.state).toNat + 1) :
    P0 ≤ min (actualBalanceAt n i) K + ((List.range (ix x n)).map (S.loss K)).sum + c +
      (pre0.snoc (Step.slot ok)).keySync i (getCurrentEpoch y.state).toNat := by
  obtain ⟨m, rm, ins, eq, cm, hyst, claim⟩ := S.chain ha i notBuilder va founda activated
    unslashedY exitLate hK hP0 hc hystA start pre0 ((Run.nil.snoc (Step.slot ok)).append rest0)
  obtain ⟨claim', -⟩ := S.chain_step ha rm ins ok rest0 cm stepN i notBuilder va founda activated
    unslashedY exitLate hK hP0 hc hyst claim
  have same : pre0.snoc (Step.slot ok) = rm.append (ins.snoc (Step.slot ok)) := by
    rw [eq]
    rfl
  rw [same]
  exact claim'

omit S in
/-- A state on the balance path of a run from Electra has the registry and balances of a run state.
-/
theorem balancePath_cover {a n : ForkedBeaconState preset} (r : Run config checks a n)
    (electra : .pectra ≤ a.fork) (beforePq : n.fork < .pq) {p : ForkedBeaconState preset}
    (member : p ∈ r.balancePath) :
    ∃ (q : ForkedBeaconState preset) (rq : Run config checks a q) (rest : Run config checks q n),
      r = rq.append rest ∧ p.state.validators.data = q.state.validators.data ∧
        p.state.balances.data = q.state.balances.data := by
  rcases Run.mem_balancePath_split r member with ⟨rp, rest, eq⟩ |
    ⟨q, n', rq, ok, rest, adv, eq, -, rfl, upgrades⟩
  · exact ⟨p, rp, rest, eq, rfl, rfl⟩
  · have electraQ : .pectra ≤ q.fork := Nat.le_trans electra (fork_le_of_chainSteps rq.chainSteps)
    have nPq : n'.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) beforePq
    have target : .pectra ≤ n'.fork :=
      Nat.le_trans electraQ (Step.slot ok).chainStep.fork_le
    obtain ⟨validators, balances, -⟩ := processUpgrades_retained_data (s := ⟨q.fork, adv⟩)
      electraQ (.inl nPq) upgrades target
    exact ⟨n', rq.snoc (Step.slot ok), rest, eq, validators.symm, balances.symm⟩

open Models.Network in
/-- The effective balance of a key at the end of the branch keeps the floor of the potential claim.

The floor is `P0` less the losses of every epoch of the horizon, and `c`.

It also loses a bound `bound` on the sync debits from `a`, and one increment of rounding.

It also keeps the effective balance at `a` and `MAX_EFFECTIVE_BALANCE`. -/
theorem effective_floor {a : ForkedBeaconState preset} (ha : Run config checks x a)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (i : Nat) (notBuilder : isBuilderIndex i.toUInt64 = false)
    (va : Validator) (founda : a.state.validators.data[i]? = some va)
    (activated : va.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (unslashedY : ∀ w, y.state.validators.data[i]? = some w → w.slashed = false)
    (exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w → (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat)
    {K P0 c : Nat} (hK : K ≤ preset.MAX_EFFECTIVE_BALANCE.toNat) (hP0 : P0 ≤ K)
    (hc : S.edge ≤ c)
    (hystA : effectiveAt a i ≤ actualBalanceAt a i + preset.downwardBand ∨
      P0 ≤ min (actualBalanceAt a i) K + ((List.range (ix x a)).map (S.loss K)).sum)
    (start : P0 ≤ min (actualBalanceAt a i) K + ((List.range (ix x a)).map (S.loss K)).sum + c)
    (ry : Run config checks a y) {bound : Nat}
    (synced : ry.keySync i (getCurrentEpoch y.state).toNat ≤ bound) :
    min (effectiveAt a i) (min preset.MAX_EFFECTIVE_BALANCE.toNat
      (P0 - (((List.range S.horizon).map (S.loss K)).sum + c + bound) + 1 -
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) ≤ effectiveAt y i := by
  have insideA : i < a.state.validators.data.size := (Array.getElem?_eq_some_iff.mp founda).1
  have ay := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps ry.chainSteps)
  have xa := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps ha.chainSteps)
  have insideY := S.inside
  rcases Nat.eq_or_lt_of_le ay with same | later
  · -- The branch from `a` stays in one epoch, so the effective balance does not move.
    rw [run_same_epoch_effective ry (UInt64.toNat_inj.mp same.symm) i insideA]
    exact Nat.min_le_left _ _
  obtain ⟨zz, n, pre0, ok, rest0, split, hzz, hn⟩ :=
    Run.cross_split ry ((getCurrentEpoch y.state).toNat - 1) (by omega) (by omega)
  have nPq := S.beforePq_at rest0
  set F := P0 - (((List.range S.horizon).map (S.loss K)).sum + c + bound) with hF
  -- The sync debits of a prefix are at most those of the branch.
  have keyAll := Run.keySync_append i (getCurrentEpoch y.state).toNat (pre0.snoc (Step.slot ok))
    rest0
  rw [← split] at keyAll
  have keyPre := Run.keySync_append i (getCurrentEpoch y.state).toNat pre0
    (Run.nil.snoc (Step.slot ok))
  have sumAll : ((List.range (ix x n)).map (S.loss K)).sum ≤
      ((List.range S.horizon).map (S.loss K)).sum :=
    sum_range_mono _ (by simp only [ix] at insideY ⊢; omega)
  -- Each state of the run to `zz` keeps the floor `F`, and has the key.
  have atState : ∀ (q : ForkedBeaconState preset) (rq : Run config checks a q)
      (rest : Run config checks q zz), pre0 = rq.append rest →
      F ≤ actualBalanceAt q i ∧ ∃ v, q.state.validators.data[i]? = some v := by
    intro q rq rest eq
    have restEpoch := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
    obtain ⟨v, found, -⟩ := (rq.registryLifecycle (.inl (Nat.lt_of_le_of_lt
      (Nat.le_trans (fork_le_of_chainSteps rest.chainSteps) (Step.slot ok).chainStep.fork_le)
        nPq))).validators i va founda
    refine ⟨?_, v, found⟩
    have keyPart := Run.keySync_append i (getCurrentEpoch y.state).toNat rq rest
    rw [← eq] at keyPart
    have sumLe : ((List.range (ix x q)).map (S.loss K)).sum ≤
        ((List.range S.horizon).map (S.loss K)).sum :=
      sum_range_mono _ (by simp only [ix] at insideY ⊢; omega)
    have claim := S.claim_at ha i notBuilder va founda activated unslashedY exitLate hK hP0 hc
      hystA start rq ((rest.snoc (Step.slot ok)).append rest0) (by omega)
    have := Nat.min_le_left (actualBalanceAt q i) K
    have snocEq : pre0.snoc (Step.slot ok) = pre0.append (Run.nil.snoc (Step.slot ok)) := rfl
    rw [← snocEq] at keyPre
    omega
  -- The first state of the last epoch keeps it too.
  have atEnd : F ≤ actualBalanceAt n i := by
    have claim := S.claim_end ha i notBuilder va founda activated unslashedY exitLate hK hP0 hc
      hystA start pre0 ok rest0 (by omega)
    have := Nat.min_le_left (actualBalanceAt n i) K
    omega
  obtain ⟨vn, foundN, -⟩ := ((pre0.snoc (Step.slot ok)).registryLifecycle (.inl nPq)).validators
    i va founda
  have capOf : ∀ (q : ForkedBeaconState preset) (v : Validator),
      q.state.validators.data[i]? = some v →
      preset.MAX_EFFECTIVE_BALANCE.toNat ≤ PinTerms.capAt q i := fun q v found => by
    have := UInt64.le_iff_toNat_le.mp (Internal.minimum_cap S.caps (h := q.fork) v)
    simpa [PinTerms.capAt, found] using this
  -- The balance path of the run to `n` keeps the floor and the cap.
  have path : ∀ p ∈ (pre0.snoc (Step.slot ok)).balancePath,
      F ≤ actualBalanceAt p i ∧ ∃ v, p.state.validators.data[i]? = some v := by
    intro p member
    simp only [Run.balancePath, List.mem_append] at member
    rcases member with member | member
    · obtain ⟨q, rq, rest, eq, validators, balances⟩ := balancePath_cover pre0
        (S.electra_at ha) (Nat.lt_of_le_of_lt (Step.slot ok).chainStep.fork_le nPq) member
      obtain ⟨floor, v, found⟩ := atState q rq rest eq
      refine ⟨?_, v, ?_⟩
      · simpa only [actualBalanceAt, balances] using floor
      · simpa only [validators] using found
    · obtain ⟨adv, advOk, upgrades⟩ := bind_ok_iff.mp ok
      simp only [Step.balancePath, advOk, Except.toOption, List.mem_cons, List.not_mem_nil,
        or_false] at member
      rcases member with rfl | rfl | rfl
      · exact atState _ pre0 .nil rfl
      · have electraZ : .pectra ≤ zz.fork := S.electra_at (ha.append pre0)
        obtain ⟨validators, balances, -⟩ := processUpgrades_retained_data (s := ⟨zz.fork, adv⟩)
          electraZ (.inl nPq) upgrades (Nat.le_trans electraZ (Step.slot ok).chainStep.fork_le)
        refine ⟨?_, vn, ?_⟩
        · simpa only [actualBalanceAt, balances] using atEnd
        · simpa only [validators] using foundN
      · exact ⟨atEnd, vn, foundN⟩
  have indexable : n.state.RegistryIndexable :=
    (run_justified_separated (S.shared.append (ha.append (pre0.snoc (Step.slot ok)))) S.genesis).1
      |>.registryIndexable
  have rounded := PinDrift.Internal.Run.effective_floor_rounded (pre0.snoc (Step.slot ok))
    indexable nPq (.inl (S.electra_at ha)) i insideA F preset.MAX_EFFECTIVE_BALANCE.toNat
    (fun p member => (path p member).1)
    (fun p member => by
      obtain ⟨-, v, found⟩ := path p member
      exact capOf p v found)
  have sameEff : effectiveAt y i = effectiveAt n i := by
    have insideN : i < n.state.validators.data.size := (Array.getElem?_eq_some_iff.mp foundN).1
    exact run_same_epoch_effective rest0 (UInt64.toNat_inj.mp (by
      have := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest0.chainSteps)
      omega)) i insideN
  rw [sameEff]
  refine le_trans ?_ rounded
  have remainder := Nat.mod_lt F increment
  refine min_le_min_left _ (min_le_min_left _ ?_)
  omega

/-- The losses of the epochs of the window, the edge and the sync debits fit the loss of one key.

The setting reads the floor, the start score and the horizon of the window. -/
theorem losses_le_cohortKeyLoss {high : Nat}
    (hlower : S.lower = stakeFloorAtWith config true x high)
    (hscore : S.score = startInactivityScore config x) (hN : S.horizon = driftHorizon x high)
    {sync : Nat} (seats : sync ≤ syncSeatSlots x high *
      Models.Network.PinTerms.syncEnvelope preset
        (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) :
    ((List.range S.horizon).map (S.loss (activeFloor x))).sum + S.edge + sync ≤
      cohortKeyLoss config x high := by
  have split := sum_range_split (fun j => epochPenalty preset config S.score
    (activeFloor x + preset.downwardBand) (S.lower j) j) (fun _ => 0) S.horizon
  simp only [Nat.add_zero, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_zero] at split
  have sumEq : ((List.range S.horizon).map (S.loss (activeFloor x))).sum =
      ((List.range S.horizon).map fun j => epochPenalty preset config S.score
        (activeFloor x + preset.downwardBand) (S.lower j) j).sum + S.horizon := split
  have edgeLe : S.edge ≤ epochPenalty preset config (startInactivityScore config x)
      (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + syncSeatSlots x high *
        Models.Network.PinTerms.syncEnvelope preset
          (stakeCeilingAtWith config true x high (driftHorizon x high + 1)))
      (stakeFloorAtWith config true x high (driftHorizon x high - 1))
      (driftHorizon x high - 1) := by
    unfold FloorSetting.edge
    rw [hlower, hscore, hN]
    unfold epochPenalty
    refine Nat.add_le_add (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  rw [sumEq]
  unfold cohortKeyLoss
  dsimp only
  rw [hlower, hscore, hN] at *
  omega

/-- The floor of one key along the branch from `a` fits the cohort floor at its end.

The potential starts at the start floor less the band and `s0`, at or after the start of `a`.

The start `a` is within the bands of hysteresis, or the claim holds there without the edge.

The sync debits `s0` before `a` and those from `a` fit the sync penalties of one key.

The effective balance at `a` is at least the start floor. -/
theorem cohortFloor_le {high : Nat} (hlower : S.lower = stakeFloorAtWith config true x high)
    (hscore : S.score = startInactivityScore config x) (hN : S.horizon = driftHorizon x high)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    {a : ForkedBeaconState preset} (ha : Run config checks x a)
    (i : Nat) (notBuilder : isBuilderIndex i.toUInt64 = false)
    (va : Validator) (founda : a.state.validators.data[i]? = some va)
    (activated : va.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (unslashedY : ∀ w, y.state.validators.data[i]? = some w → w.slashed = false)
    (exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w → (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat)
    {s0 : Nat}
    (hystA : effectiveAt a i ≤ actualBalanceAt a i + preset.downwardBand ∨
      activeFloor x - preset.downwardBand - s0 ≤ min (actualBalanceAt a i) (activeFloor x) +
        ((List.range (ix x a)).map (S.loss (activeFloor x))).sum)
    (start : activeFloor x - preset.downwardBand - s0 ≤ min (actualBalanceAt a i) (activeFloor x) +
        ((List.range (ix x a)).map (S.loss (activeFloor x))).sum + S.edge)
    (ry : Run config checks a y)
    (seats : s0 + ry.keySync i (getCurrentEpoch y.state).toNat ≤ syncSeatSlots x high *
      Models.Network.PinTerms.syncEnvelope preset
        (stakeCeilingAtWith config true x high (driftHorizon x high + 1)))
    (effective : activeFloor x ≤ effectiveAt a i) :
    cohortFloor config x high ≤ effectiveAt y i := by
  have floor := S.effective_floor ha increment i notBuilder va founda activated unslashedY exitLate
    (activeFloor_le_cap x) (Nat.sub_le _ _ |>.trans (Nat.sub_le _ _)) (Nat.le_refl _) hystA start
    ry (Nat.le_refl _)
  have losses := S.losses_le_cohortKeyLoss hlower hscore hN seats
  have bound := cohortFloor_le_of_floor (config := config) x high
    (F := activeFloor x - preset.downwardBand - s0 -
      (((List.range S.horizon).map (S.loss (activeFloor x))).sum + S.edge +
        ry.keySync i (getCurrentEpoch y.state).toNat))
    increment (by omega) effective (activeFloor_le_cap x)
  exact bound.trans floor

end FloorSetting

/-- A branch under the guard with the churns of Gloas, from Electra and before PQ, gives a setting.

The setting reads the floor of the window, its start score and its horizon. -/
noncomputable def FloorSetting.ofGuard {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (genesis : Genesis (config := config) (checks := checks) g) (parameters : Parameters preset)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (bands : preset.IncrementWithinUpwardBand)
    (electra : .pectra ≤ x.fork) (guard : aprioriGuardAtWith config true x high)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (beforePq : y.fork < .pq) : FloorSetting config checks g x y where
  shared := shared
  genesis := genesis
  caps := caps
  bands := bands
  delay := Nat.lt_of_lt_of_le (by decide) guard.2.2.2.2.2.2.2.2.2.1
  vector := by have := guard.2.2.2.2.2.2.2.2.2.2.1; omega
  divisor := guard.2.2.2.2.2.2.1
  positiveQ := by
    have := guard.2.2.2.2.2.2.2.1
    have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
    have zero : preElectraEpochs config x high = 0 := by
      simp [preElectraEpochs, notBefore]
    simp only [minSlashingPenaltyQuotient, zero, Nat.lt_irrefl, ↓reduceIte] at this
    rwa [minSlashingPenaltyQuotient_of_electra electra]
  electra := electra
  beforePq := beforePq
  small := small
  horizon := driftHorizon x high
  lower := stakeFloorAtWith config true x high
  positive := fun j lt => guard.2.2.2.2.2.2.2.2.2.2.2.1 j (by omega)
  anti := fun le => Models.Network.PinDrift.Internal.stakeFloorAtWith_anti le
  inside := by
    have order := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
    simp only [ix, driftHorizon]
    omega
  score := startInactivityScore config x
  floor := fun u head rest total read =>
    floor_all_runs_electraWith shared genesis parameters caps aligned true guard electra twoSlots
      head (fun off => absurd off (by decide))
      (fun gloas => (registryGrows_of_chainSteps rest.chainSteps).trans
        (small (Nat.le_trans gloas (fork_le_of_chainSteps rest.chainSteps))))
      (.of_lt_pq (Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest.chainSteps) beforePq))
      (by
        have := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
        omega)
      total read
  scored := fun u head _ i => by
    have altairX : .altair ≤ x.fork := Nat.le_trans (by decide) electra
    have altairU : .altair ≤ u.fork := Nat.le_trans altairX (fork_le_of_chainSteps head.chainSteps)
    simp only [altairU, ↓reduceDIte]
    cases found : (u.state.inactivityScores altairU).data[i]? with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    | some score =>
      have := runScores_le (config := config) head altairX (.inl electra) altairU found
      simp only [Option.map_some, Option.getD_some, ix]
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-! ## The floor of the keys of the window -/

/-- The cohort floor is at most the start floor. -/
theorem cohortFloor_le_activeFloor (x : ForkedBeaconState preset) (high : Nat)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat) :
    cohortFloor config x high ≤ activeFloor x := by
  unfold cohortFloor
  omega

/-- The cohort floor reads no PQ fork epoch. -/
theorem cohortFloor_withoutPq (x : ForkedBeaconState preset) (high : Nat) :
    cohortFloor config.withoutPq x high = cohortFloor config x high := by
  obtain ⟨_, p, i, c, cc, e, ec, _, _, _, _⟩ :=
    plain_withoutPq (preset := preset) (config := config)
  obtain ⟨a, sc, sf, _, _⟩ := paths_withoutPq (preset := preset) (config := config)
  simp only [cohortFloor, cohortKeyLoss, departureBudgetWith, stakeCeilingAtWith,
    stakeFloorAtWith, stakeFloorWith, p, i, c, cc, e, ec, a, sc, sf]

/-! ## The sync debits of one key -/

open Models.Network in
/-- A block before PQ debits a key at most one participant reward per seat that it holds.

The seats are those of the current committee after the block.

The reward is within the envelope of a bound on the total after the block. -/
theorem block_keySync_le {fork : Fork} {a t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    {due : upgradeDue config ⟨fork, a⟩ = false}
    {ok : applySignedBlock config checks engine a signed true = .ok t} (altair : .altair ≤ fork)
    (beforePq : fork < .pq) {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events)
    (matched : BalancesMatch t) (i : Nat) {C : Nat}
    (bound : ∀ T : Gwei, getTotalActiveBalance t = .ok T → T.toNat ≤ C) :
    (events.map (PinDrift.Internal.syncDebit i)).sum ≤
      maxSeats (t.currentSyncCommittee ⟨altair, beforePq⟩).value *
        PinTerms.syncEnvelope preset C := by
  obtain ⟨c, rest, aggregate, credit, debit, rfl, silent, -, synced⟩ :=
    PinDrift.Internal.blockStep_sync_split altair beforePq replayed
  simp only [List.map_append, List.sum_append, silent, PinDrift.Internal.syncDebit, ↓reduceIte,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.zero_add, Nat.add_zero]
  -- The sync pass changes only the balances.
  obtain ⟨balances, same⟩ := processSyncAggregate_eq synced
  cases atIndex : c.balances.data[i]? with
  | none => simp [actualBalanceAt, atIndex]
  | some earlier =>
    obtain ⟨_, _, _, _, -, -, -, -, moved⟩ := processSyncAggregate_balance synced
    obtain ⟨final, atFinal, -⟩ := moved i earlier atIndex
    have inside : i < c.validators.data.size := by
      have lt := (Array.getElem?_eq_some_iff.mp atFinal).1
      unfold BalancesMatch at matched
      subst same
      exact matched ▸ lt
    obtain ⟨reward, rewardOk, floor⟩ :=
      syncAggregate_floor synced (Array.getElem?_eq_getElem inside)
    have reads := rewardOk
    simp only [syncParticipantReward, bind_ok_iff, liftAccessor_ok] at reads
    obtain ⟨T, totalOk, -⟩ := reads
    have totalT : getTotalActiveBalance t = .ok T := by
      subst same
      exact totalOk
    have envelope := PinDrift.Internal.syncReward_le_envelope rewardOk totalOk C
      (by have := bound T totalT; omega)
    have seats : ((c.currentSyncCommittee ⟨altair, beforePq⟩).value.pubkeys.toList.filter
        fun key => c.validators.data[i].pubkey == key).length ≤
          maxSeats (t.currentSyncCommittee ⟨altair, beforePq⟩).value := by
      subst same
      refine le_trans (le_of_eq ?_) (count_le_maxSeats _ c.validators.data[i].pubkey)
      rw [List.count, List.countP_eq_length_filter]
      simp only [Bool.beq_comm]
    exact (Nat.sub_le_iff_le_add'.mpr floor).trans (Nat.mul_le_mul seats envelope)

open Models.Network in
/-- The sync debits of a run fit an amount for each of its blocks.

Each step must debit the key at most that amount if it is a block, and nothing otherwise. -/
theorem _root_.EthLib.Consensus.Run.keySync_le_blockCount (i high B : Nat)
    {a b : ForkedBeaconState preset} (r : Run config checks a b)
    (bound : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), r.Contains step →
      ∀ events, step.balanceEvents = .ok events →
        (events.map (PinDrift.Internal.syncDebit i)).sum ≤ (Run.nil.snoc step).blockCount * B) :
    r.keySync i high ≤ r.blockCount * B := by
  induction r with
  | nil => simp [Run.keySync, Run.balanceEvents, Run.blockCount, pure, Except.pure]
  | snoc pre step ih =>
    have prior := ih fun inner member => bound inner (.earlier member step)
    have split := Run.keySync_append i high pre (Run.nil.snoc step)
    change (pre.snoc step).keySync i high = _ at split
    have count : (pre.snoc step).blockCount = pre.blockCount + (Run.nil.snoc step).blockCount := by
      cases step <;> rfl
    obtain ⟨events, replayed⟩ := (Run.nil.snoc step).balanceEvents_ok_any_fork high
    have last : (Run.nil.snoc step).keySync i high ≤ (Run.nil.snoc step).blockCount * B := by
      rw [Run.keySync_eq replayed]
      simp only [Run.balanceEvents, bind_ok_iff, pure, Except.pure] at replayed
      obtain ⟨prior, priorOk, replayed⟩ := replayed
      cases priorOk
      split at replayed
      · simp only [bind_ok_iff, Except.ok.injEq] at replayed
        obtain ⟨added, addedOk, rfl⟩ := replayed
        simpa using bound step (.last pre step) added addedOk
      · cases replayed
        simp
    rw [split, count, Nat.add_mul]
    exact Nat.add_le_add prior last

/-- The epochs of a step of a run are within the epochs of the run. -/
theorem _root_.EthLib.Consensus.Run.step_epochs {a b u w : ForkedBeaconState preset}
    (r : Run config checks a b)
    (step : Step config checks u w) (member : r.Contains step) :
    (getCurrentEpoch a.state).toNat ≤ (getCurrentEpoch w.state).toNat ∧
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch b.state).toNat := by
  obtain ⟨pre, post, -⟩ := r.contains_split step member
  exact ⟨UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps (pre.snoc step).chainSteps),
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)⟩

/-- The weights of three spans of epochs grow with their lengths. -/
private theorem spans_weighted_le {k a1 a2 a3 f1 f2 f3 T b1 b2 b3 : Nat}
    (bound : k ≤ a1 * T * b1 + a2 * T * b2 + a3 * T * b3) (le1 : a1 ≤ f1) (le2 : a2 ≤ f2)
    (le3 : a3 ≤ f3) : k ≤ f1 * T * b1 + f2 * T * b2 + f3 * T * b3 :=
  bound.trans (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le1))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le2)))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le3)))

open Models.Network in
/-- The sync debits of one key from a state in the epoch of `x` fit its seats in the window.

Before PQ a block debits a key at most one participant reward per seat that it holds.

The seats of the current and the next committees are read at `x`, and later ones are all seats.

The reward of each block is within the envelope of the last ceiling of the window. -/
theorem keySync_le_syncSeatSlots_from {g x0 x y : ForkedBeaconState preset}
    (shared : Run config checks g x0) (head : Run config checks x0 x)
    (tail : Run config checks x y) {high : Nat}
    (same : getCurrentEpoch x.state = getCurrentEpoch x0.state)
    (genesis : Genesis (config := config) (checks := checks) g) (parameters : Parameters preset)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (electra : .pectra ≤ x.fork)
    (guard : aprioriGuardAtWith config true x high)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (beforePq : y.fork < .pq) (i : Nat) :
    head.keySync i (getCurrentEpoch y.state).toNat +
        tail.keySync i (getCurrentEpoch y.state).toNat ≤
      syncSeatSlots x high * PinTerms.syncEnvelope preset
        (stakeCeilingAtWith config true x high (driftHorizon x high + 1)) := by
  rw [← Run.keySync_append]
  have sameN : (getCurrentEpoch x.state).toNat = (getCurrentEpoch x0.state).toNat :=
    congrArg UInt64.toNat same
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by omega
  have altairX : .altair ≤ x.fork := Nat.le_trans (by decide) electra
  have altairStart : .altair ≤ x0.fork := by
    rw [← head.fork_eq_of_same_epoch same]
    exact altairX
  have during : .altair ≤ x.fork ∧ x.fork < .pq :=
    ⟨altairX, Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) beforePq⟩
  have xy := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have parts : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      (head.append tail).Contains step → head.Contains step ∨ tail.Contains step :=
    fun step member => (Run.contains_append head tail step).mp member
  -- A step before `x` ends in the epoch of `x`.
  have epochAtHead : ∀ {u w : ForkedBeaconState preset} (pre : Run config checks x0 u)
      (step : Step config checks u w) (_post : Run config checks w x),
      getCurrentEpoch w.state = getCurrentEpoch x.state := by
    intro u w pre step post
    have low := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (pre.snoc step).chainSteps)
    have up := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
    exact UInt64.toNat_inj.mp (by omega)
  -- Each step of the branch debits the key at most its seats after the step, if it is a block.
  have perStep : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      (head.append tail).Contains step → ∀ events, step.balanceEvents = .ok events →
        ∃ hw : .altair ≤ w.fork ∧ w.fork < .pq,
          (events.map (PinDrift.Internal.syncDebit i)).sum ≤ (Run.nil.snoc step).blockCount *
            (maxSeats (w.state.currentSyncCommittee hw).value * PinTerms.syncEnvelope preset
              (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) := by
    intro u w step contained events replayed
    rcases parts step contained with inHead | inTail
    · obtain ⟨pre, post, -⟩ := head.contains_split step inHead
      have hw : .altair ≤ w.fork ∧ w.fork < .pq :=
        ⟨Nat.le_trans altairStart (fork_le_of_chainSteps (pre.snoc step).chainSteps),
          Nat.lt_of_le_of_lt (fork_le_of_chainSteps (post.append tail).chainSteps) beforePq⟩
      refine ⟨hw, ?_⟩
      cases step with
      | slot ok =>
        rw [(PinDrift.Internal.slot_syncDebit_zero ok replayed i).1]
        exact Nat.zero_le _
      | block engine signed due ok =>
        -- Inside the epoch of `x` the block reads the total of `x`.
        have supported : Apriori.Internal.SupportedWith true (shared.append head)
            ((Run.nil : Run config checks x x).append tail) high :=
          ⟨genesis, parameters, caps, aligned, nofun, endEpoch, guard, small, .of_lt_pq beforePq⟩
        obtain ⟨-, total⟩ := total_le_ceiling_of_prefix (shared.append head) .nil tail supported
          twoSlots electra
        have sameW := (epochAtHead pre (Step.block engine signed due ok) post).symm
        have equal := total_active_congr
          ((activeKept_of_chainSteps post.chainSteps (post.within_of_same_epoch sameW)).mono
            (getCurrentEpoch_le_activityFixedEpoch _)) sameW (run_same_epoch_effective post sameW)
        have matched := (run_justified_separated
          (shared.append (pre.snoc (Step.block engine signed due ok))) genesis).1.balancesMatch
        have debits := block_keySync_le hw.1 hw.2 replayed matched i
          (fun _ read => total (equal.trans read))
        simpa [Run.blockCount] using debits
    obtain ⟨pre, post, -⟩ := tail.contains_split step inTail
    have hw : .altair ≤ w.fork ∧ w.fork < .pq :=
      ⟨Nat.le_trans altairX (fork_le_of_chainSteps (pre.snoc step).chainSteps),
        Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq⟩
    refine ⟨hw, ?_⟩
    cases step with
    | slot ok =>
      rw [(PinDrift.Internal.slot_syncDebit_zero ok replayed i).1]
      exact Nat.zero_le _
    | block engine signed due ok =>
      have supported : Apriori.Internal.SupportedWith true (shared.append head)
          ((pre.snoc (Step.block engine signed due ok)).append post) high :=
        ⟨genesis, parameters, caps, aligned, nofun, endEpoch, guard, small, .of_lt_pq beforePq⟩
      obtain ⟨-, total⟩ := total_le_ceiling_of_prefix (shared.append head) _ post supported
        twoSlots electra
      have matched := (run_justified_separated
        ((shared.append head).append (pre.snoc (Step.block engine signed due ok))) genesis
        ).1.balancesMatch
      have debits := block_keySync_le hw.1 hw.2 replayed matched i (fun _ read => total read)
      simpa [Run.blockCount] using debits
  generalize hfull : head.append tail = full at perStep ⊢
  -- A part of the branch whose blocks hold at most `S` seats after them fits `S` per slot.
  have piece : ∀ {a b : ForkedBeaconState preset} (q : Run config checks a b) (S : Nat),
      (∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), q.Contains step →
        full.Contains step) →
      (∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), q.Contains step →
        ∀ hw : .altair ≤ w.fork ∧ w.fork < .pq,
          maxSeats (w.state.currentSyncCommittee hw).value ≤ S) →
      q.keySync i (getCurrentEpoch y.state).toNat ≤
        ((getCurrentEpoch b.state).toNat + 1 - (getCurrentEpoch a.state).toNat) *
          preset.SLOTS_PER_EPOCH.toNat * (S * PinTerms.syncEnvelope preset
            (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) := by
    intro a b q S inTail seats
    refine (q.keySync_le_blockCount i _ _ fun step member events replayed => ?_).trans
      (Nat.mul_le_mul_right _ (q.blockCount_le_epochs positive))
    obtain ⟨hw, le⟩ := perStep step (inTail step member) events replayed
    exact le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (seats step member hw)))
  -- A crossing slot debits nothing.
  have slotZero : ∀ {a b : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks a = .ok b),
      (Run.nil.snoc (Step.slot ok)).keySync i (getCurrentEpoch y.state).toNat = 0 := by
    intro a b ok
    have le := (Run.nil.snoc (Step.slot ok)).keySync_le_blockCount i
      (getCurrentEpoch y.state).toNat 0
      fun step member events replayed => by
        cases member with
        | last =>
          rw [(PinDrift.Internal.slot_syncDebit_zero ok replayed i).1]
          exact Nat.zero_le _
        | earlier inner => cases inner
    simpa using le
  -- The seats of a block in the first two periods are those of the committees at `x`.
  have committees : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      full.Contains step → ∀ hw : .altair ≤ w.fork ∧ w.fork < .pq,
        ((getCurrentEpoch w.state).toNat /
            max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
          (getCurrentEpoch x.state).toNat /
            max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat →
          maxSeats (w.state.currentSyncCommittee hw).value =
            maxSeats (x.state.currentSyncCommittee during).value) ∧
        (preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0 →
          (getCurrentEpoch w.state).toNat /
              max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat =
            (getCurrentEpoch x.state).toNat /
              max 1 preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat + 1 →
          maxSeats (w.state.currentSyncCommittee hw).value =
            maxSeats (x.state.nextSyncCommittee during).value) := by
    intro u w step contained hw
    rw [← hfull] at contained
    rcases parts step contained with inHead | inTail
    · -- Inside the epoch of `x` the committee is the one at the start of the epoch.
      obtain ⟨pre, post, -⟩ := head.contains_split step inHead
      have sameW := epochAtHead pre step post
      have sameWN : (getCurrentEpoch w.state).toNat = (getCurrentEpoch x.state).toNat :=
        congrArg UInt64.toNat sameW
      refine ⟨fun _ => ?_, fun _ next => absurd next (by rw [sameWN]; omega)⟩
      have keys := (pre.snoc step).currentSyncCommittee_eq_of_same_epoch
        (sameW.trans same) hw.1 altairStart hw.2
      have keysX := head.currentSyncCommittee_eq_of_same_epoch same during.1 altairStart during.2
      unfold maxSeats
      rw [keys, keysX]
    obtain ⟨pre, -, -⟩ := tail.contains_split step inTail
    refine ⟨fun same => ?_, fun nonzero next => ?_⟩
    · have keys := (pre.snoc step).currentSyncCommittee_eq_of_same_period same hw.1 altairX hw.2
      unfold maxSeats
      rw [keys]
    · have keys := (pre.snoc step).currentSyncCommittee_eq_nextSyncCommittee_of_next_period
        nonzero next hw.1 altairX hw.2
      unfold maxSeats
      rw [keys]
  -- The bound in three spans: the period of `x`, the next period, and the rest.
  have expand : syncSeatSlots x high *
      PinTerms.syncEnvelope preset
        (stakeCeilingAtWith config true x high (driftHorizon x high + 1)) =
      min (driftHorizon x high) (preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
          (getCurrentEpoch x.state).toNat % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) *
        preset.SLOTS_PER_EPOCH.toNat * (maxSeats (x.state.currentSyncCommittee during).value *
          PinTerms.syncEnvelope preset
            (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) +
      min (driftHorizon x high - min (driftHorizon x high)
          (preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
            (getCurrentEpoch x.state).toNat % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat))
          preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat *
        preset.SLOTS_PER_EPOCH.toNat * (maxSeats (x.state.nextSyncCommittee during).value *
          PinTerms.syncEnvelope preset
            (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) +
      (driftHorizon x high - min (driftHorizon x high)
          (preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
            (getCurrentEpoch x.state).toNat % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) -
        min (driftHorizon x high - min (driftHorizon x high)
          (preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat -
            (getCurrentEpoch x.state).toNat % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat))
          preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat) *
        preset.SLOTS_PER_EPOCH.toNat * (preset.SYNC_COMMITTEE_SIZE.toNat *
          PinTerms.syncEnvelope preset
            (stakeCeilingAtWith config true x high (driftHorizon x high + 1))) := by
    simp only [syncSeatSlots, during, and_self, ↓reduceDIte]
    ring
  rw [expand]
  have horizon : (getCurrentEpoch y.state).toNat + 1 ≤
      (getCurrentEpoch x.state).toNat + driftHorizon x high := by
    unfold driftHorizon
    omega
  have inTail : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      full.Contains step → full.Contains step := fun _ member => member
  have all : ∀ {a b : ForkedBeaconState preset} (q : Run config checks a b)
      {u w : ForkedBeaconState preset} (step : Step config checks u w), q.Contains step →
        ∀ hw : .altair ≤ w.fork ∧ w.fork < .pq,
          maxSeats (w.state.currentSyncCommittee hw).value ≤ preset.SYNC_COMMITTEE_SIZE.toNat :=
    by intros; exact maxSeats_le_size _
  by_cases zero : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = 0
  · -- Without periods every seat counts.
    have whole := piece full _ inTail (all full)
    rw [zero]
    refine spans_weighted_le (a1 := 0) (a2 := 0) (by simpa using whole) (Nat.zero_le _)
      (Nat.zero_le _) ?_
    simp only [Nat.zero_sub, Nat.min_zero, Nat.sub_zero]
    omega
  have period := Nat.pos_of_ne_zero zero
  have nonzero : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0 := fun eq => zero (by rw [eq]; rfl)
  rw [Nat.max_eq_right period] at committees
  -- The epoch of `x` is `q * P + r`, and its period ends at the epoch `K`.
  have split := Nat.div_add_mod (getCurrentEpoch x.state).toNat
    preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat
  have remainder := Nat.mod_lt (getCurrentEpoch x.state).toNat period
  generalize preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD.toNat = P at *
  generalize (getCurrentEpoch x.state).toNat % P = r at *
  generalize hq : (getCurrentEpoch x.state).toNat / P = q at *
  -- An epoch of the span `[q * P, q * P + P)` is in the period `q`, and one span later in `q + 1`.
  have inPeriod : ∀ e, P * q ≤ e → e < P * q + P → e / P = q := fun e lo hi => by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; exact lo
    · rw [Nat.succ_mul, Nat.mul_comm]; exact hi
  have nextPeriod : ∀ e, P * q + P ≤ e → e < P * q + P + P → e / P = q + 1 := fun e lo hi => by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.succ_mul, Nat.mul_comm]; exact lo
    · rw [Nat.succ_mul, Nat.succ_mul, Nat.mul_comm]; exact hi
  have first : ∀ {a b : ForkedBeaconState preset} (q' : Run config checks a b),
      (∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), q'.Contains step →
        full.Contains step) →
      P * q ≤ (getCurrentEpoch a.state).toNat → (getCurrentEpoch b.state).toNat < P * q + P →
      ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), q'.Contains step →
        ∀ hw : .altair ≤ w.fork ∧ w.fork < .pq,
          maxSeats (w.state.currentSyncCommittee hw).value ≤
            maxSeats (x.state.currentSyncCommittee during).value := by
    intro a b q' inQ lo hi u w step member hw
    have epochs := Run.step_epochs q' step member
    exact Nat.le_of_eq ((committees step (inQ step member) hw).1
      (inPeriod _ (by omega) (by omega)))
  have second : ∀ {a b : ForkedBeaconState preset} (q' : Run config checks a b),
      (∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), q'.Contains step →
        full.Contains step) →
      P * q + P ≤ (getCurrentEpoch a.state).toNat →
      (getCurrentEpoch b.state).toNat < P * q + P + P →
      ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w), q'.Contains step →
        ∀ hw : .altair ≤ w.fork ∧ w.fork < .pq,
          maxSeats (w.state.currentSyncCommittee hw).value ≤
            maxSeats (x.state.nextSyncCommittee during).value := by
    intro a b q' inQ lo hi u w step member hw
    have epochs := Run.step_epochs q' step member
    exact Nat.le_of_eq ((committees step (inQ step member) hw).2 nonzero
      (nextPeriod _ (by omega) (by omega)))
  by_cases spanOne : (getCurrentEpoch y.state).toNat < P * q + P
  · -- The branch stays in the period of `x`.
    have whole := piece full _ inTail (first full inTail (by omega) spanOne)
    refine spans_weighted_le
      (a1 := (getCurrentEpoch y.state).toNat + 1 - (getCurrentEpoch x0.state).toNat) (a2 := 0)
      (a3 := 0) ?_ ?_ (Nat.zero_le _) (Nat.zero_le _)
    · simpa using whole
    · omega
  -- The branch leaves the period of `x` at a slot.
  obtain ⟨z1, n1, pre1, ok1, rest1, split1, ez1, en1⟩ :=
    full.cross_split (P * q + P - 1) (by omega) (by omega)
  have inPre1 : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      pre1.Contains step → full.Contains step := fun _ member => by
    rw [split1]
    exact (Run.contains_append _ _ _).mpr (.inl (.earlier member _))
  have inRest1 : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      rest1.Contains step → full.Contains step := fun _ member => by
    rw [split1]
    exact (Run.contains_append _ _ _).mpr (.inr member)
  have sum1 : full.keySync i (getCurrentEpoch y.state).toNat =
      pre1.keySync i (getCurrentEpoch y.state).toNat +
        rest1.keySync i (getCurrentEpoch y.state).toNat := by
    rw [split1, Run.keySync_append,
      show pre1.snoc (Step.slot ok1) = pre1.append (Run.nil.snoc (Step.slot ok1)) from rfl,
      Run.keySync_append, slotZero, Nat.add_zero]
  have one := piece pre1 _ inPre1 (first pre1 inPre1 (by omega) (by omega))
  by_cases spanTwo : (getCurrentEpoch y.state).toNat < P * q + P + P
  · -- The branch ends in the next period.
    have two := piece rest1 _ inRest1 (second rest1 inRest1 (by omega) spanTwo)
    refine spans_weighted_le
      (a1 := (getCurrentEpoch z1.state).toNat + 1 - (getCurrentEpoch x0.state).toNat)
      (a2 := (getCurrentEpoch y.state).toNat + 1 - (getCurrentEpoch n1.state).toNat)
      (a3 := 0) ?_ ?_ ?_ (Nat.zero_le _)
    · rw [sum1, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
      exact Nat.add_le_add one two
    · omega
    · omega
  -- The branch leaves the next period at a slot too.
  obtain ⟨z2, n2, pre2, ok2, rest2, split2, ez2, en2⟩ :=
    rest1.cross_split (P * q + P + P - 1) (by omega) (by omega)
  have inPre2 : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      pre2.Contains step → full.Contains step := fun step member => by
    refine inRest1 step ?_
    rw [split2]
    exact (Run.contains_append _ _ _).mpr (.inl (.earlier member _))
  have inRest2 : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      rest2.Contains step → full.Contains step := fun step member => by
    refine inRest1 step ?_
    rw [split2]
    exact (Run.contains_append _ _ _).mpr (.inr member)
  have sum2 : rest1.keySync i (getCurrentEpoch y.state).toNat =
      pre2.keySync i (getCurrentEpoch y.state).toNat +
        rest2.keySync i (getCurrentEpoch y.state).toNat := by
    rw [split2, Run.keySync_append,
      show pre2.snoc (Step.slot ok2) = pre2.append (Run.nil.snoc (Step.slot ok2)) from rfl,
      Run.keySync_append, slotZero, Nat.add_zero]
  have two := piece pre2 _ inPre2 (second pre2 inPre2 (by omega) (by omega))
  have three := piece rest2 _ inRest2 (all rest2)
  refine spans_weighted_le
    (a1 := (getCurrentEpoch z1.state).toNat + 1 - (getCurrentEpoch x0.state).toNat)
    (a2 := (getCurrentEpoch z2.state).toNat + 1 - (getCurrentEpoch n1.state).toNat)
    (a3 := (getCurrentEpoch y.state).toNat + 1 - (getCurrentEpoch n2.state).toNat) ?_ ?_ ?_ ?_
  · rw [sum1, sum2, ← Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add one two) three
  · omega
  · omega
  · omega

open Models.Network in
/-- The sync debits of one key along a branch from Electra fit its seats in the window.

Before PQ a block debits a key at most one participant reward per seat that it holds.

The seats of the current and the next committees are read at `x`, and later ones are all seats.

The reward of each block is within the envelope of the last ceiling of the window. -/
theorem keySync_le_syncSeatSlots {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (genesis : Genesis (config := config) (checks := checks) g) (parameters : Parameters preset)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (electra : .pectra ≤ x.fork)
    (guard : aprioriGuardAtWith config true x high)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (beforePq : y.fork < .pq) (i : Nat) :
    tail.keySync i (getCurrentEpoch y.state).toNat ≤ syncSeatSlots x high *
      PinTerms.syncEnvelope preset
        (stakeCeilingAtWith config true x high (driftHorizon x high + 1)) := by
  have whole := keySync_le_syncSeatSlots_from shared .nil tail rfl genesis parameters caps aligned
    twoSlots electra guard endEpoch small beforePq i
  rwa [FloorSetting.keySync_nil, Nat.zero_add] at whole

/-- Inside one epoch, a key with an activation epoch had it at the start of the epoch.

Blocks keep the activation of each key and add keys without one, and slots there cache only. -/
theorem activation_back_of_same_epoch {g a b : ForkedBeaconState preset}
    (shared : Run config checks g a) (tail : Run config checks a b)
    (genesis : Genesis (config := config) (checks := checks) g)
    (same : getCurrentEpoch b.state = getCurrentEpoch a.state) {i : Nat} {w : Validator}
    (found : b.state.validators.data[i]? = some w)
    (assigned : w.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ v, a.state.validators.data[i]? = some v ∧ v.activationEpoch = w.activationEpoch := by
  refine Run.induction_of_same_epoch (fun z _ => ∀ w : Validator,
      z.state.validators.data[i]? = some w → w.activationEpoch ≠ FAR_FUTURE_EPOCH →
        ∃ v, a.state.validators.data[i]? = some v ∧ v.activationEpoch = w.activationEpoch)
    (fun w found _ => ⟨w, found, rfl⟩) ?_ ?_ tail same w found assigned
  · intro f s t engine signed due ok pre prior w found assigned
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have matched := (run_justified_separated (shared.append pre) genesis).1.balancesMatch
    have lives : BlockLedger.Lives s run.result := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ :=
        BlockCredits.block_balances matched run.processedOk
      exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cases before : s.validators.data[i]? with
    | none => exact absurd (lives.fresh i w before found) assigned
    | some old =>
      have kept := (lives.later i old w before found).activation
      obtain ⟨v, foundA, eq⟩ := prior old before (by rw [← kept]; exact assigned)
      exact ⟨v, foundA, eq.trans kept.symm⟩
  · intro middle last cached next pre ok lastEq cachedOk _ prior w found assigned
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior w found assigned

/-- A slot step from Electra appends only keys without an activation epoch. -/
theorem crossing_appended_unassigned {s t : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks s = .ok t)
    (early : t.fork < .pq) {i : Nat} {w : Validator}
    (absent : s.state.validators.data[i]? = none)
    (found : t.state.validators.data[i]? = some w) :
    w.activationEpoch = FAR_FUTURE_EPOCH :=
  (advanceSlotAcross_new_validators_unassigned ok early i w
    (Nat.le_of_not_lt fun inside => by simp_all) found).1

/-- A slot step from Electra that activates a key leaves its reserve funded, if it has no exit.

The key had no activation epoch before the step, so it was eligible and outside every penalty. -/
theorem crossing_fresh_funded {g s t : ForkedBeaconState preset}
    (run : Run config checks g s) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (ok : advanceSlotAcross config checks s = .ok t) (electra : .pectra ≤ s.fork)
    (early : t.fork < .pq) (crossed : getCurrentEpoch s.state < getCurrentEpoch t.state)
    {i : Nat} {v w : Validator}
    (before : s.state.validators.data[i]? = some v)
    (unassigned : v.activationEpoch = FAR_FUTURE_EPOCH)
    (found : t.state.validators.data[i]? = some w)
    (assigned : w.activationEpoch ≠ FAR_FUTURE_EPOCH) (exit : w.exitEpoch = FAR_FUTURE_EPOCH) :
    preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance ∧
      ∃ b, t.state.balances.data[i]? = some b ∧ w.effectiveBalance ≤ b := by
  have finite : getCurrentEpoch s.state < FAR_FUTURE_EPOCH := by
    have := (getCurrentEpoch t.state).toNat_lt
    have := UInt64.lt_iff_toNat_lt.mp crossed
    rw [UInt64.lt_iff_toNat_lt]
    change _ < 2 ^ 64 - 1
    omega
  -- The key was not active in the epoch of `s`, and the step keeps that activity.
  have future : (getCurrentEpoch s.state).toNat < w.activationEpoch.toNat := by
    have same := (Step.slot ok).chainStep.activeKept (.inl early) (getCurrentEpoch s.state)
      (getCurrentEpoch_le_activityFixedEpoch s.state) i
    simp only [isActiveAt, found, before, Option.map_some, Option.getD_some, isActiveValidator,
      unassigned, exit, finite, decide_true, Bool.and_true] at same
    have below : ¬ FAR_FUTURE_EPOCH ≤ getCurrentEpoch s.state := UInt64.not_le.mpr finite
    simp only [below, decide_false, Bool.false_and, decide_eq_false_iff_not, UInt64.not_le] at same
    exact UInt64.lt_iff_toNat_lt.mp same
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  have later : Fork.pectra ≤ t.fork :=
    Nat.le_trans electra (processUpgrades_fork_le (forked := ⟨s.fork, advanced⟩) upgrades)
  obtain ⟨validators, balances, -⟩ := DirectSafety.processUpgrades_retained_data
    (s := ⟨s.fork, advanced⟩) electra (.inl early) upgrades later
  rw [validators] at found
  obtain ⟨minimum, ⟨b, read, low⟩, -⟩ := Internal.run_advance_fresh_reserve run genesis caps
    aligned slotOk finite before unassigned found exit assigned future
  exact ⟨minimum, b, by rw [balances]; exact read, low⟩

/-- A slot step from Electra that assigns an activation epoch leaves a funded reserve.

It crosses an epoch, and the key has no exit, a full reserve and a balance above it. -/
theorem crossing_fresh_reserve {g s t : ForkedBeaconState preset}
    (run : Run config checks g s) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (ok : advanceSlotAcross config checks s = .ok t) (electra : .pectra ≤ s.fork)
    (early : t.fork < .pq) {i : Nat} {w : Validator}
    (found : t.state.validators.data[i]? = some w)
    (assigned : w.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (unassigned : ∀ v, s.state.validators.data[i]? = some v →
      v.activationEpoch = FAR_FUTURE_EPOCH) :
    getCurrentEpoch s.state < getCurrentEpoch t.state ∧ w.exitEpoch = FAR_FUTURE_EPOCH ∧
      preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance ∧
      ∃ b, t.state.balances.data[i]? = some b ∧ w.effectiveBalance ≤ b := by
  cases before : s.state.validators.data[i]? with
  | none => exact absurd (crossing_appended_unassigned ok early before found) assigned
  | some v =>
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have pending := unassigned v before
    -- A slot inside the epoch keeps the registry, so it assigns no activation.
    have crossed : getCurrentEpoch s.state < getCurrentEpoch t.state := by
      by_contra stays
      have same : getCurrentEpoch t.state = getCurrentEpoch s.state :=
        UInt64.le_antisymm (UInt64.not_lt.mp stays) (Step.slot ok).chainStep.currentEpoch_le
      obtain ⟨cached, next, cachedOk, rfl⟩ := advanceSlotAcross_of_same_epoch ok same
      obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
      obtain rfl := Option.some.inj (before.symm.trans found)
      exact assigned pending
    have finite : (getCurrentEpoch s.state).toNat < 2 ^ 64 - 1 := by
      have := (getCurrentEpoch t.state).toNat_lt
      have := UInt64.lt_iff_toNat_lt.mp crossed
      omega
    have sPq : s.fork < .pq := Nat.lt_of_le_of_lt (Step.slot ok).chainStep.fork_le early
    -- A key without an activation epoch has no exit, and the step starts none for it.
    have unset : v.exitEpoch = FAR_FUTURE_EPOCH := by
      by_contra exited
      have reached := UInt64.le_iff_toNat_le.mp (run.exit_activated genesis sPq i v before exited)
      rw [pending, far] at reached
      omega
    have exit : w.exitEpoch = FAR_FUTURE_EPOCH := by
      by_contra exited
      have reached := UInt64.le_iff_toNat_le.mp (ChainStep.exit_assigned_activated
        (Nat.le_trans (by decide) electra) (Step.slot ok).chainStep (.of_lt_pq early) before found
        unset exited)
      rw [pending, far] at reached
      omega
    exact ⟨crossed, exit, crossing_fresh_funded run genesis caps aligned ok electra early crossed
      before pending found assigned exit⟩

/-- A slot step before PQ keeps the reserve of a key scheduled two epochs after its start.

The key has no exit, and the step may start at any fork. -/
theorem crossing_scheduled_reserve {g s t : ForkedBeaconState preset}
    (run : Run config checks g s) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (ok : advanceSlotAcross config checks s = .ok t) (early : t.fork < .pq)
    {i : Nat} {w : Validator} (found : t.state.validators.data[i]? = some w)
    (exit : w.exitEpoch = FAR_FUTURE_EPOCH) (assigned : w.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (distant : (getCurrentEpoch s.state).toNat + 1 < w.activationEpoch.toNat) :
    preset.MAX_EFFECTIVE_BALANCE ≤ w.effectiveBalance ∧
      ∃ b, t.state.balances.data[i]? = some b ∧ w.effectiveBalance ≤ b := by
  -- The activation epoch is below the far future, so the start epoch is too.
  have finite : getCurrentEpoch s.state < FAR_FUTURE_EPOCH := by
    have below : w.activationEpoch.toNat ≠ 2 ^ 64 - 1 := fun equal =>
      assigned (UInt64.toNat_inj.mp (by rw [equal]; rfl))
    have := w.activationEpoch.toNat_lt
    rw [UInt64.lt_iff_toNat_lt]
    change _ < 2 ^ 64 - 1
    omega
  obtain ⟨minimum, funded, -⟩ := Internal.run_slot_scheduled_reserve run genesis caps aligned ok
    early finite found exit assigned distant
  exact ⟨minimum, funded⟩

/-- A key activated in the window keeps the cohort floor at the end of a branch from Electra.

The key is absent at `x` or not yet active there, and it is active and unslashed at the end. -/
theorem cohortFloor_le_of_activated {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (genesis : Genesis (config := config) (checks := checks) g) (parameters : Parameters preset)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (bands : preset.IncrementWithinUpwardBand)
    (electra : .pectra ≤ x.fork) (guard : aprioriGuardAtWith config true x high)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (beforePq : y.fork < .pq) (room : y.state.validators.data.size ≤ 2 ^ 40)
    (i : Nat) (vy : Validator) (foundY : y.state.validators.data[i]? = some vy)
    (activeY : isActiveValidator vy (getCurrentEpoch y.state) = true)
    (unslashedY : vy.slashed = false)
    (pending : ∀ vx, x.state.validators.data[i]? = some vx →
      getCurrentEpoch x.state < vx.activationEpoch) :
    cohortFloor config x high ≤ effectiveAt y i := by
  let S := FloorSetting.ofGuard shared tail genesis parameters caps aligned twoSlots bands electra
    guard endEpoch small beforePq
  have insideY : i < y.state.validators.data.size := (Array.getElem?_eq_some_iff.mp foundY).1
  have notBuilder : isBuilderIndex i.toUInt64 = false := isBuilderIndex_eq_false_of_lt (by
    rw [Uint64.toNat_toUInt64 (by omega)]
    omega)
  have activeY' := activeY
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeY'
  have exitY := UInt64.lt_iff_toNat_lt.mp activeY'.2
  have actY := UInt64.le_iff_toNat_le.mp activeY'.1
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have exitBound := vy.exitEpoch.toNat_lt
  have exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w →
        (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat := by
    intro n rest w found
    obtain ⟨later, foundL, life⟩ := (rest.registryLifecycle (.inl beforePq)).validators i w found
    obtain rfl := Option.some.inj (foundL.symm.trans foundY)
    by_cases assigned : w.exitEpoch = FAR_FUTURE_EPOCH
    · rw [assigned, far]
      omega
    · rw [← life.exitEpoch assigned]
      exact exitY
  have unslashedAll : ∀ w, y.state.validators.data[i]? = some w → w.slashed = false :=
    fun w found => by
      obtain rfl := Option.some.inj (found.symm.trans foundY)
      exact unslashedY
  have xy := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have xPq : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) beforePq
  have capFloor := activeFloor_le_cap x
  have seatsX := keySync_le_syncSeatSlots shared tail genesis parameters caps aligned twoSlots
    electra guard endEpoch small beforePq i
  -- A start `a` with a reserve and a balance at least the floor less `s0`, debited before `x`.
  have finish : ∀ {a : ForkedBeaconState preset} (ha : Run config checks x a)
      (ry : Run config checks a y) (va : Validator), a.state.validators.data[i]? = some va →
      va.activationEpoch ≠ FAR_FUTURE_EPOCH → ∀ s0 : Nat,
      preset.MAX_EFFECTIVE_BALANCE ≤ va.effectiveBalance →
      activeFloor x ≤ actualBalanceAt a i + s0 →
      s0 + ry.keySync i (getCurrentEpoch y.state).toNat ≤ syncSeatSlots x high *
        Models.Network.PinTerms.syncEnvelope preset
          (stakeCeilingAtWith config true x high (driftHorizon x high + 1)) →
      cohortFloor config x high ≤ effectiveAt y i := by
    intro a ha ry va founda activated s0 minimum funded seats
    have effA : effectiveAt a i = va.effectiveBalance.toNat := by simp [effectiveAt, founda]
    have maxLe := UInt64.le_iff_toNat_le.mp minimum
    have startLe : activeFloor x - preset.downwardBand - s0 ≤
        min (actualBalanceAt a i) (activeFloor x) := by
      rcases le_total (actualBalanceAt a i) (activeFloor x) with h | h
      · rw [min_eq_left h]
        omega
      · rw [min_eq_right h]
        omega
    exact S.cohortFloor_le rfl rfl rfl bands.1 ha i notBuilder va founda activated unslashedAll
      exitLate (.inr (by omega)) (by omega) ry seats (by rw [effA]; omega)
  by_cases set : ∃ vx, x.state.validators.data[i]? = some vx ∧
      vx.activationEpoch ≠ FAR_FUTURE_EPOCH
  · -- The key is scheduled at `x`.
    obtain ⟨vx, foundX, activated⟩ := set
    have pendingX := UInt64.lt_iff_toNat_lt.mp (pending vx foundX)
    have activationBound := vx.activationEpoch.toNat_lt
    have notFar : vx.activationEpoch.toNat ≠ 2 ^ 64 - 1 := fun eq =>
      activated (UInt64.toNat_inj.mp (eq.trans far.symm))
    have finiteX : getCurrentEpoch x.state < FAR_FUTURE_EPOCH :=
      UInt64.lt_iff_toNat_lt.mpr (by omega)
    have exitX : vx.exitEpoch = FAR_FUTURE_EPOCH := by
      by_contra exited
      have reached := UInt64.le_iff_toNat_le.mp
        (shared.exit_activated genesis xPq i vx foundX exited)
      omega
    obtain ⟨funding, minimum, -⟩ :=
      (Internal.run_eligible_balance shared genesis caps aligned finiteX).2 electra i vx foundX
        exitX (.inl activated) (pending vx foundX)
    have maxLe := UInt64.le_iff_toNat_le.mp minimum
    by_cases distant : (getCurrentEpoch x.state).toNat + 1 < vx.activationEpoch.toNat
    · -- Activated after the next epoch, the key is funded at `x`.
      obtain ⟨b, read, low⟩ := funding distant
      have balEq : actualBalanceAt x i = b.toNat := by simp [actualBalanceAt, read]
      have lowN := UInt64.le_iff_toNat_le.mp low
      exact finish .nil tail vx foundX activated 0 minimum (by omega) (by omega)
    -- Activated at the next epoch, the key is funded at the start of the epoch of `x`.
    have startEpoch : (getCurrentEpoch g.state).toNat < (getCurrentEpoch x.state).toNat := by
      have le := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps shared.chainSteps)
      rcases Nat.lt_or_eq_of_le le with lt | eq
      · exact lt
      · have forks := shared.fork_eq_of_same_epoch (UInt64.toNat_inj.mp eq.symm)
        rw [genesis.phase0] at forks
        rw [forks] at electra
        exact absurd electra (by decide)
    obtain ⟨z, x0, pre, ok, head, -, ez, ex0⟩ :=
      shared.cross_split ((getCurrentEpoch x.state).toNat - 1) (by omega) (by omega)
    have same : getCurrentEpoch x.state = getCurrentEpoch x0.state :=
      UInt64.toNat_inj.mp (by omega)
    have sameN : (getCurrentEpoch x.state).toNat = (getCurrentEpoch x0.state).toNat :=
      congrArg UInt64.toNat same
    have forks := head.fork_eq_of_same_epoch same
    obtain ⟨v0, found0, sameA⟩ := activation_back_of_same_epoch (pre.snoc (Step.slot ok)) head
      genesis same foundX activated
    have exit0 : v0.exitEpoch = FAR_FUTURE_EPOCH := by
      by_contra exited
      obtain ⟨later, foundL, life⟩ := (head.registryLifecycle (.inl xPq)).validators i v0 found0
      obtain rfl := Option.some.inj (foundL.symm.trans foundX)
      exact exited ((life.exitEpoch exited).symm.trans exitX)
    obtain ⟨-, b0, read0, low0⟩ := crossing_scheduled_reserve pre genesis caps aligned ok
      (forks ▸ xPq) found0 exit0
      (by rw [sameA]; exact activated) (by rw [sameA]; omega)
    have bal0 : actualBalanceAt x0 i = b0.toNat := by simp [actualBalanceAt, read0]
    have eff0 : v0.effectiveBalance = vx.effectiveBalance := by
      have kept := run_same_epoch_effective head same i (Array.getElem?_eq_some_iff.mp found0).1
      simp only [effectiveAt, found0, foundX, Option.map_some, Option.getD_some] at kept
      exact UInt64.toNat_inj.mp kept.symm
    have low0N := UInt64.le_iff_toNat_le.mp low0
    rw [eff0] at low0N
    -- From the start of the epoch to `x`, the key pays only its sync debits.
    obtain ⟨events, replayedY⟩ := head.balanceEvents_ok_any_fork (getCurrentEpoch y.state).toNat
    have replayed : head.balanceEvents (getCurrentEpoch x0.state).toNat = .ok events := by
      rw [← balanceEvents_eq_of_endpoint_le (high := (getCurrentEpoch y.state).toNat)
        (localHigh := (getCurrentEpoch x0.state).toNat) head (by omega) (by omega)]
      exact replayedY
    have unslashedX : ∀ w, x.state.validators.data[i]? = some w → w.slashed = false := by
      intro w found
      cases flag : w.slashed
      · rfl
      · obtain ⟨w', found', flag'⟩ := tail.slashedPersistence i w found flag
        rw [unslashedAll w' found'] at flag'
        cases flag'
    have hexit : ∀ w, x.state.validators.data[i]? = some w →
        (getCurrentEpoch x0.state).toNat + 1 < w.exitEpoch.toNat := by
      intro w found
      obtain rfl := Option.some.inj (found.symm.trans foundX)
      rw [exitX, far]
      omega
    have step := epoch_free_step (pre.snoc (Step.slot ok)) genesis caps S.delay
      (forks ▸ S.positiveQ) head (.inl (forks ▸ electra)) (S.small_at tail)
      (head.within_of_same_epoch same) (.inl same) i v0 found0
      (.inl (by rw [sameA]; exact activated)) S.vector hexit unslashedX notBuilder
      (score := 0) (lower := 1) (t := 0) Nat.one_pos S.divisor
      (fun _ _ _ _ _ crossed => absurd crossed (by rw [same]; exact UInt64.lt_irrefl _))
      replayed capFloor
    have noCross : ¬ getCurrentEpoch x0.state < getCurrentEpoch x.state := by
      rw [same]
      exact UInt64.lt_irrefl _
    simp only [noCross, ↓reduceIte, Nat.add_zero] at step
    have keyEq := Run.keySync_eq (i := i) replayedY
    have seats := keySync_le_syncSeatSlots_from (pre.snoc (Step.slot ok)) head tail same genesis
      parameters caps aligned twoSlots electra guard endEpoch small beforePq i
    have minFloor : min (actualBalanceAt x0 i) (activeFloor x) = activeFloor x :=
      min_eq_right (by omega)
    exact finish .nil tail vx foundX activated (head.keySync i (getCurrentEpoch y.state).toNat)
      minimum (by have := Nat.min_le_left (actualBalanceAt x i) (activeFloor x); omega) seats
  · -- The key is absent or unscheduled at `x`, so a later slot step assigns its activation.
    obtain ⟨m, n, pre, step, post, split, notM, presentN⟩ := tail.split_at_flip
      (fun z => ∃ v, z.state.validators.data[i]? = some v ∧
        v.activationEpoch ≠ FAR_FUTURE_EPOCH) set
      ⟨vy, foundY, fun eq => by rw [eq, far] at actY; omega⟩
    obtain ⟨vn, foundN, assignedN⟩ := presentN
    have unassignedM : ∀ v, m.state.validators.data[i]? = some v →
        v.activationEpoch = FAR_FUTURE_EPOCH := fun v found => by
      by_contra other
      exact notM ⟨v, found, other⟩
    cases step with
    | @block f s t engine signed due ok =>
      exfalso
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      have matched := (run_justified_separated (shared.append pre) genesis).1.balancesMatch
      have lives : BlockLedger.Lives s run.result := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ :=
          BlockCredits.block_balances matched run.processedOk
        exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      cases before : s.validators.data[i]? with
      | none => exact assignedN (lives.fresh i vn before foundN)
      | some old =>
        have kept := (lives.later i old vn before foundN).activation
        exact assignedN (kept.trans (unassignedM old before))
    | slot ok =>
      have electraM : .pectra ≤ m.fork :=
        Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)
      have nPq : n.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) beforePq
      obtain ⟨-, -, minimum, b, read, low⟩ := crossing_fresh_reserve (shared.append pre) genesis
        caps aligned ok electraM nPq foundN assignedN unassignedM
      have balEq : actualBalanceAt n i = b.toNat := by simp [actualBalanceAt, read]
      have lowN := UInt64.le_iff_toNat_le.mp low
      have maxLe := UInt64.le_iff_toNat_le.mp minimum
      have keySplit : tail.keySync i (getCurrentEpoch y.state).toNat =
          (pre.snoc (Step.slot ok)).keySync i (getCurrentEpoch y.state).toNat +
            post.keySync i (getCurrentEpoch y.state).toNat := by
        rw [split, Run.keySync_append]
      exact finish (pre.snoc (Step.slot ok)) post vn foundN assignedN 0 minimum (by omega)
        (by omega)

/-- A key active and unslashed at the end of a branch from Electra keeps the cohort floor there.

Its exit is unset at `x`, or it is absent there. -/
theorem cohortFloor_le_of_active {g x y : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x y) {high : Nat}
    (genesis : Genesis (config := config) (checks := checks) g) (parameters : Parameters preset)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (bands : preset.IncrementWithinUpwardBand)
    (electra : .pectra ≤ x.fork) (guard : aprioriGuardAtWith config true x high)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (beforePq : y.fork < .pq) (room : y.state.validators.data.size ≤ 2 ^ 40)
    (i : Nat) (vy : Validator) (foundY : y.state.validators.data[i]? = some vy)
    (activeY : isActiveValidator vy (getCurrentEpoch y.state) = true)
    (unslashedY : vy.slashed = false)
    (stay : ∀ vx, x.state.validators.data[i]? = some vx → vx.exitEpoch = FAR_FUTURE_EPOCH) :
    cohortFloor config x high ≤ effectiveAt y i := by
  by_cases started : ∃ vx, x.state.validators.data[i]? = some vx ∧
      vx.activationEpoch ≤ getCurrentEpoch x.state
  swap
  · exact cohortFloor_le_of_activated shared tail genesis parameters caps aligned twoSlots bands
      electra guard endEpoch small beforePq room i vy foundY activeY unslashedY
      fun vx found => UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le fun le =>
        started ⟨vx, found, UInt64.le_iff_toNat_le.mpr le⟩)
  obtain ⟨vx, foundX, actX⟩ := started
  let S := FloorSetting.ofGuard shared tail genesis parameters caps aligned twoSlots bands electra
    guard endEpoch small beforePq
  have insideY : i < y.state.validators.data.size := (Array.getElem?_eq_some_iff.mp foundY).1
  have notBuilder : isBuilderIndex i.toUInt64 = false := isBuilderIndex_eq_false_of_lt (by
    rw [Uint64.toNat_toUInt64 (by omega)]
    omega)
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeY
  have exitY := UInt64.lt_iff_toNat_lt.mp activeY.2
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have exitBound := vy.exitEpoch.toNat_lt
  have exitLate : ∀ (n : ForkedBeaconState preset) (_rest : Run config checks n y) (w : Validator),
      n.state.validators.data[i]? = some w →
        (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat := by
    intro n rest w found
    obtain ⟨later, foundL, life⟩ := (rest.registryLifecycle (.inl beforePq)).validators i w found
    obtain rfl := Option.some.inj (foundL.symm.trans foundY)
    by_cases assigned : w.exitEpoch = FAR_FUTURE_EPOCH
    · rw [assigned, far]
      omega
    · rw [← life.exitEpoch assigned]
      exact exitY
  have unslashedAll : ∀ w, y.state.validators.data[i]? = some w → w.slashed = false :=
    fun w found => by
      obtain rfl := Option.some.inj (found.symm.trans foundY)
      exact unslashedY
  have unslashedX : vx.slashed = false := by
    cases flag : vx.slashed
    · rfl
    · obtain ⟨w', found', flag'⟩ := tail.slashedPersistence i vx foundX flag
      rw [unslashedAll w' found'] at flag'
      cases flag'
  have xy := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have activeX : isActiveValidator vx (getCurrentEpoch x.state) = true := by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, stay vx foundX]
    exact ⟨actX, UInt64.lt_iff_toNat_lt.mpr (by rw [far]; omega)⟩
  have activated : vx.activationEpoch ≠ FAR_FUTURE_EPOCH := fun h => by
    have := UInt64.le_iff_toNat_le.mp actX
    rw [h, far] at this
    omega
  obtain ⟨effX, balX⟩ := activeFloor_le_of_active foundX activeX unslashedX (stay vx foundX)
  have effEq : effectiveAt x i = vx.effectiveBalance.toNat := by simp [effectiveAt, foundX]
  have ixZero : ((List.range (ix x x)).map (S.loss (activeFloor x))).sum = 0 := by
    simp [ix]
  have startLe : activeFloor x - preset.downwardBand - 0 ≤
      min (actualBalanceAt x i) (activeFloor x) := by
    rcases le_total (actualBalanceAt x i) (activeFloor x) with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega
  have seats := keySync_le_syncSeatSlots shared tail genesis parameters caps aligned twoSlots
    electra guard endEpoch small beforePq i
  exact S.cohortFloor_le rfl rfl rfl bands.1 .nil i notBuilder vx foundX activated unslashedAll
    exitLate (.inr (by rw [ixZero]; omega)) (by rw [ixZero]; omega) tail (by omega)
    (by rw [effEq]; exact effX)

/-- The upgrade to PQ keeps the stake, the flags and the activation of each validator.

It keeps its exit, or sets it to the least of the exit and the fork epoch. -/
theorem upgradeToPq_kept {pre : BeaconState preset .hegota} {after : BeaconState preset .pq}
    (computed : upgradeToPq config pre = .ok after) {position : Nat} {validator : Validator}
    (found : pre.validators.data[position]? = some validator) :
    ∃ migrated, after.validators.data[position]? = some migrated ∧
      migrated.effectiveBalance = validator.effectiveBalance ∧
      migrated.slashed = validator.slashed ∧
      migrated.activationEpoch = validator.activationEpoch ∧
      migrated.activationEligibilityEpoch = validator.activationEligibilityEpoch ∧
      (migrated.exitEpoch = validator.exitEpoch ∨
        migrated.exitEpoch = min validator.exitEpoch (getCurrentEpoch pre)) := by
  obtain ⟨migrated, found', holds⟩ := upgradeToPq_validator computed found
  refine ⟨migrated, found', ?_⟩
  unfold PqMigrated at holds
  split at holds
  · subst holds
    exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  · obtain ⟨-, rfl⟩ := holds
    exact ⟨rfl, rfl, rfl, rfl, .inr rfl⟩

/-- A slot step that makes a key eligible for the activation queue reads its reserve.

From Electra the queue takes a key only with `MIN_ACTIVATION_BALANCE` of effective balance.

The epoch transition reads the effective balance of the input before it updates any. -/
theorem crossing_eligible_reserve {s t : ForkedBeaconState preset} (caps : CapOrder preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (crossing : advanceSlotAcross config checks s = .ok t)
    (electra : .pectra ≤ s.fork) (early : s.fork < .pq) {i : Nat} {v w : Validator}
    (found : s.state.validators.data[i]? = some v) (later : t.state.validators.data[i]? = some w)
    (unassigned : v.activationEligibilityEpoch = FAR_FUTURE_EPOCH)
    (eligible : w.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH) :
    preset.MAX_EFFECTIVE_BALANCE.toNat ≤ v.effectiveBalance.toNat := by
  refine UInt64.le_iff_toNat_le.mp (UInt64.le_trans caps.activation ?_)
  by_cases entered : .pq ≤ t.fork
  · -- The slot ends at a Heze state, which the upgrade to PQ migrates.
    obtain ⟨pre, without, post, upgradedPq, rfl⟩ :=
      advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
    obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp without
    have inside : i < pre.validators.data.size := by
      rw [← upgradeToPq_validators_size upgradedPq]
      exact (Array.getElem?_eq_some_iff.mp later).1
    obtain ⟨migrated, foundM, -, -, -, sameEligible, -⟩ :=
      upgradeToPq_kept upgradedPq (Array.getElem?_eq_getElem inside)
    obtain rfl := Option.some.inj (foundM.symm.trans later)
    obtain ⟨validators, -, -⟩ := processUpgrades_retained_data (s := ⟨s.fork, next⟩) electra
      (.of_lt_pq (show Fork.hegota < .pq by decide)) upgraded (show Fork.pectra ≤ .hegota by decide)
    refine advanceSlot_eligible_reserve electra advanced found (w := pre.validators.data[i]) ?_
      unassigned (sameEligible ▸ eligible)
    rw [← validators]
    exact Array.getElem?_eq_getElem inside
  · -- The upgrades before PQ keep the registry.
    obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp crossing
    have target : Fork.pectra ≤ t.fork :=
      Nat.le_trans electra (processUpgrades_fork_le (forked := ⟨s.fork, next⟩) upgraded)
    obtain ⟨validators, -, -⟩ := processUpgrades_retained_data (s := ⟨s.fork, next⟩) electra
      (.of_lt_pq (Nat.lt_of_not_le entered)) upgraded target
    refine advanceSlot_eligible_reserve electra advanced found ?_ unassigned eligible
    rw [← validators]
    exact later

/-- From Electra, the exiting keys keep the floor through the PQ entry state.

A charge of the branch is at least the floor, when its validator is unslashed and eligible at `t`.

A validator active and unslashed at the PQ entry state is at least the floor there.

It counts when its exit was not set at `x` and is set at the PQ entry state. -/
theorem cohortFloor_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset meets the parameters of the bound and orders its caps.
    --
    -- Its largest effective balances are whole numbers of increments.
    --
    -- It has at least two slots per epoch, and one increment is within the upward band.
    (parameters : Parameters preset) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (bands : preset.IncrementWithinUpwardBand)
    -- The start is from Electra, and the slot after `s` enters PQ at `t`.
    (electra : .pectra ≤ x.fork)
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork)
    -- Assume that the registry at `t` has at most `2^40` keys.
    (room : t.state.validators.data.size ≤ 2 ^ 40) {high : Nat}
    -- The epoch of `t` is at most `high + 1`, and the window ends before the far future.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    (below : high + 3 < FAR_FUTURE_EPOCH.toNat)
    -- The guard of the window holds at `x` and `high`.
    (guard : forkGuardAt config x high) :
    -- Each charge of the run to `t` whose validator is unslashed and eligible at `t` is large.
    (∀ c ∈ (tail.snoc (.slot crossing)).departureCharges, ∀ v,
        t.state.validators.data[c.index]? = some v → v.slashed = false →
        v.activationEligibilityEpoch ≠ FAR_FUTURE_EPOCH →
        cohortFloor config x high ≤ c.amount) ∧
    -- Each validator active and unslashed at `t`, whose exit the window set, is large.
    (∀ (i : Nat) (v : Validator), t.state.validators.data[i]? = some v → v.slashed = false →
        isActiveValidator v (getCurrentEpoch t.state) = true →
        v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        (∀ u : Validator, x.state.validators.data[i]? = some u → u.exitEpoch = FAR_FUTURE_EPOCH) →
        cohortFloor config x high ≤ v.effectiveBalance.toNat) := by
  have increment := bands.1
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have reaches := reachesGloas_of_enterPq tail crossing entered window
  have guardC : aprioriGuardAtWith config true x high := by
    unfold forkGuardAt at guard
    rwa [reaches] at guard
  have sizeST := registryGrows_of_chainSteps (Run.nil.snoc (Step.slot crossing)).chainSteps
  have epochST := UInt64.le_iff_toNat_le.mp
    (currentEpoch_le_of_chainSteps (Run.nil.snoc (Step.slot crossing)).chainSteps)
  -- The states of the branch before the slot keep the window, the room and the forks before PQ.
  have onTail : ∀ {u : ForkedBeaconState preset} (post : Run config checks u s),
      (getCurrentEpoch u.state).toNat ≤ high + 1 ∧
        u.state.validators.data.size ≤ 2 ^ 40 ∧ u.fork < .pq := fun post => by
    have := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
    have := registryGrows_of_chainSteps post.chainSteps
    exact ⟨by omega, by omega, Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) early⟩
  -- A key active and unslashed at a state of the branch keeps the floor, if its exit was unset.
  have keyTail : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u s) (i : Nat) (vu : Validator),
      u.state.validators.data[i]? = some vu →
      isActiveValidator vu (getCurrentEpoch u.state) = true → vu.slashed = false →
      (∀ vx, x.state.validators.data[i]? = some vx → vx.exitEpoch = FAR_FUTURE_EPOCH) →
      cohortFloor config x high ≤ effectiveAt u i := fun pre post i vu found active flag stay =>
    cohortFloor_le_of_active shared pre genesis parameters caps aligned twoSlots bands electra
      guardC (onTail post).1 (fun _ => (onTail post).2.1) (onTail post).2.2 (onTail post).2.1 i vu
      found active flag stay
  -- An exit unset at a state of the branch was unset at `x`.
  have stayOf : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u s) (i : Nat) (vu : Validator),
      u.state.validators.data[i]? = some vu → vu.exitEpoch = FAR_FUTURE_EPOCH →
      ∀ vx, x.state.validators.data[i]? = some vx → vx.exitEpoch = FAR_FUTURE_EPOCH :=
    fun pre post i vu found unset vx foundX => by
      obtain ⟨vu', foundU, life⟩ := (pre.registryLifecycle (.inl (onTail post).2.2)).validators i
        vx foundX
      obtain rfl := Option.some.inj (foundU.symm.trans found)
      by_contra assigned
      exact assigned (by rw [← unset, life.exitEpoch assigned])
  -- A key unslashed at `t` is unslashed at each state before.
  have unslashedOf : ∀ {u : ForkedBeaconState preset} (post : Run config checks u t) (i : Nat)
      (vu v : Validator), u.state.validators.data[i]? = some vu →
      t.state.validators.data[i]? = some v → v.slashed = false → vu.slashed = false :=
    fun post i vu v found foundT flagT => by
      cases flag : vu.slashed
      · rfl
      · obtain ⟨w', found', flag'⟩ := post.slashedPersistence i vu found flag
        obtain rfl := Option.some.inj (found'.symm.trans foundT)
        rw [flagT] at flag'
        cases flag'
  have activeOf : ∀ {u : ForkedBeaconState preset} {vu : Validator},
      vu.activationEpoch ≤ getCurrentEpoch u.state → vu.exitEpoch = FAR_FUTURE_EPOCH →
      (getCurrentEpoch u.state).toNat ≤ high + 1 →
      isActiveValidator vu (getCurrentEpoch u.state) = true := fun act unset epoch => by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, unset]
    exact ⟨act, UInt64.lt_iff_toNat_lt.mpr (by rw [far]; omega)⟩
  refine ⟨?_, ?_⟩
  · intro c member v foundT unslashedT eligibleT
    have floorLe := cohortFloor_le_activeFloor (config := config) x high increment
    have capLe := activeFloor_le_cap x
    simp only [Run.departureCharges, List.mem_append] at member
    rcases member with inTail | here
    · -- A charge of the branch before the slot is the effective balance of an active key.
      obtain ⟨u, w, step, contained, vu, foundU, unsetU, amount, vw, foundW, setW⟩ :=
        Run.charge_source tail inTail
      obtain ⟨pre, post, split⟩ := Run.contains_split tail step contained
      have uw : Run config checks u s := (Run.nil.snoc step).append post
      have act := step.chainStep.exit_assigned_activated
        (Nat.le_trans (by decide) (Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)))
        (.inl (Nat.lt_of_le_of_lt (fork_le_of_chainSteps post.chainSteps) early)) foundU foundW
        unsetU setW
      have flag := unslashedOf ((((Run.nil.snoc step).append post).snoc (Step.slot crossing)))
        c.index vu v foundU foundT unslashedT
      have floor := keyTail pre uw c.index vu foundU (activeOf act unsetU (onTail uw).1) flag
        (stayOf pre uw c.index vu foundU unsetU)
      rw [amount]
      simpa [effectiveAt, foundU] using floor
    · -- A charge of the slot reads the key at `s`.
      obtain ⟨vs, foundS, unsetS, amount, vt, foundT', -⟩ := Step.charge_source _ here
      obtain rfl := Option.some.inj (foundT'.symm.trans foundT)
      have flag := unslashedOf (Run.nil.snoc (Step.slot crossing)) c.index vs vt foundS foundT
        unslashedT
      rw [amount]
      by_cases act : vs.activationEpoch ≤ getCurrentEpoch s.state
      · have floor := keyTail tail .nil c.index vs foundS (activeOf act unsetS (onTail .nil).1)
          flag (stayOf tail .nil c.index vs foundS unsetS)
        simpa [effectiveAt, foundS] using floor
      -- A key not yet active at `s` holds its reserve.
      have finite : getCurrentEpoch s.state < FAR_FUTURE_EPOCH :=
        UInt64.lt_iff_toNat_lt.mpr (by have := (onTail .nil).1; omega)
      have electraS : .pectra ≤ s.fork :=
        Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps)
      have held := Internal.run_eligible_balance (shared.append tail) genesis caps aligned finite
      have reserve : preset.MAX_EFFECTIVE_BALANCE.toNat ≤ vs.effectiveBalance.toNat := by
        by_cases unassigned : vs.activationEpoch = FAR_FUTURE_EPOCH
        · by_cases ineligible : vs.activationEligibilityEpoch = FAR_FUTURE_EPOCH
          · exact crossing_eligible_reserve caps twoSlots crossing electraS early foundS foundT
              ineligible eligibleT
          · obtain ⟨-, funded⟩ := held.1 c.index vs foundS unassigned
            exact UInt64.le_iff_toNat_le.mp ((funded (.inl unsetS)).2 ineligible)
        · obtain ⟨-, maxLe, -⟩ := held.2 electraS c.index vs foundS unsetS (.inl unassigned)
            (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le fun le =>
              act (UInt64.le_iff_toNat_le.mpr le)))
          exact UInt64.le_iff_toNat_le.mp maxLe
      omega
  · intro i v foundT unslashedT activeT _ stay
    obtain ⟨pre, slot, post, upgraded, same⟩ :=
      advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
    subst same
    -- The key at the Heze state before the upgrade.
    have sizeEq := upgradeToPq_validators_size upgraded
    have inside : i < pre.validators.data.size := by
      rw [← sizeEq]
      exact (Array.getElem?_eq_some_iff.mp foundT).1
    have foundPre : pre.validators.data[i]? = some pre.validators.data[i] :=
      Array.getElem?_eq_getElem inside
    obtain ⟨migrated, foundM, eff, flagEq, actEq, -, exitCases⟩ :=
      upgradeToPq_kept upgraded foundPre
    obtain rfl := Option.some.inj (foundM.symm.trans foundT)
    have epochEq : getCurrentEpoch post = getCurrentEpoch pre :=
      getCurrentEpoch_upgradeToPq upgraded
    have endPre : (getCurrentEpoch pre).toNat ≤ high + 1 := by
      change (getCurrentEpoch post).toNat ≤ high + 1 at window
      rw [epochEq] at window
      exact window
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeT
    have activePre : isActiveValidator pre.validators.data[i] (getCurrentEpoch pre) = true := by
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
      obtain ⟨act, exitGt⟩ := activeT
      rw [epochEq, actEq] at act
      rw [epochEq] at exitGt
      refine ⟨act, ?_⟩
      rcases exitCases with same | least
      · rwa [same] at exitGt
      · rw [least] at exitGt
        have least : min pre.validators.data[i].exitEpoch (getCurrentEpoch pre) ≤
            getCurrentEpoch pre := by
          show (if pre.validators.data[i].exitEpoch ≤ getCurrentEpoch pre then
            pre.validators.data[i].exitEpoch else getCurrentEpoch pre) ≤ getCurrentEpoch pre
          split
          · assumption
          · exact UInt64.le_refl _
        have := UInt64.le_iff_toNat_le.mp least
        have := UInt64.lt_iff_toNat_lt.mp exitGt
        omega
    have guardW : aprioriGuardAtWith config.withoutPq true x high := by
      rw [← forkGuardAt_withoutPq] at guard
      unfold forkGuardAt at guard
      rwa [show reachesGloas config.withoutPq x high = true from reaches] at guard
    have floor := cohortFloor_le_of_active (config := config.withoutPq)
      (shared.withoutPq twoSlots (Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early))
      ((tail.withoutPq twoSlots early).snoc (.slot slot)) genesis.withoutPq parameters caps aligned
      twoSlots bands electra guardW endPre (fun _ => sizeEq ▸ room)
      (show Fork.hegota < .pq by decide) (sizeEq ▸ room) i
      _ foundPre activePre (by rw [← flagEq]; exact unslashedT) stay
    rw [cohortFloor_withoutPq] at floor
    simpa [effectiveAt, foundPre, eff] using floor

end EthLib.Consensus.DirectSafety
