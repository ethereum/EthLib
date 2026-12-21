module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.Transition.EpochReads
import EthLib.Consensus.Proofs.Transition.InactivityLeakBound
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.LookaheadActive
import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold
public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Ownership
public import EthLib.Consensus.Proofs.DirectSafety.CeilingFloor
import Mathlib.Algebra.Order.Floor.Div

/-!
# The quorum of a call drifts by at most its pin reserve, on another branch

A call of the fast confirmation rule reads the pulled-up head state R of an honest store.

A counting state C of another honest store may lie on another branch since the finalized checkpoint.

The two branches leave one split state, at or after the finalized checkpoint's epoch.

The pin reserve bounds quorum drift from R to C at every fork from Altair before PQ.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## Keys active only in the previous epoch of the counting state

A key that counts in C's quorum but is not active at C's epoch exits by the epoch after R's.

When activity up to C's epoch is fixed at the split, R reads that exit exactly.

So the pin reserve charges the stake of these scheduled exits. -/

namespace PinDrift.Internal

/-- The key of a step's slashing evidence is the key of a validator of the step's first state. -/
private theorem slashingEvidence_key {x y : ForkedBeaconState preset} (st : Step config checks x y)
    {key : Cryptography.Bls.BLSPubkey} (evidence : st.SlashingEvidence key) :
    ∃ (j : ℕ) (v : Validator), x.state.validators.data[j]? = some v ∧ v.pubkey = key := by
  cases st with
  | slot _ => exact False.elim evidence
  | block engine signed due ok =>
    rcases evidence with ⟨_, _, v, found, key⟩ | ⟨_, _, i, _, v, found, key⟩
    · exact ⟨_, v, found, key⟩
    · exact ⟨_, v, found, key⟩

/-- A validator that first appears in a step, at a position the first state lacks, is unslashed.

The step must not cross into PQ, whose upgrade rewrites the key of every validator.

It assumes that no two different keys of the run to the first state derive one legacy key.

Such a derivation at the upgrade to PQ would be a collision of SHAKE256 at 40 bytes. -/
theorem fresh_unslashed {g m n : ForkedBeaconState preset}
    (toM : Run config checks g m) (step : Step config checks m n)
    (genesis : Genesis config checks g) (keys : ¬ LegacyKeyCollision toM.legacyKeys)
    (within : PqUncrossed m.fork n.fork) {i : ℕ}
    (fresh : m.state.validators.data.size ≤ i)
    {w : Validator} (found : n.state.validators.data[i]? = some w) : w.slashed = false := by
  by_contra not
  have slashed : w.slashed = true := by simpa using not
  -- The keys of a run from genesis are distinct.
  have unique : PubkeysDistinct n.state := (toM.snoc step).pubkeysDistinct_of_keys genesis
    (toM.not_legacyKeyCollision_append (Run.nil.snoc step) keys within)
  have kept := (validatorKeys_prefix_and_distinct_of_chainSteps
    (Relation.ReflTransGen.single step.chainStep) within).1
  have taken : ∀ (j : ℕ) (v : Validator), m.state.validators.data[j]? = some v →
      v.pubkey = w.pubkey → False := by
    intro j v read key
    obtain ⟨current, currentRead, currentKey⟩ :=
      validators_getElem?_of_validatorKeys_prefix kept read
    have same := unique.index_eq currentRead found (currentKey.trans key)
    have inside := (Array.getElem?_eq_some_iff.mp read).1
    omega
  have member : w ∈ n.state.validators.data.toList := Array.mem_toList_iff.mpr
    (Array.mem_of_getElem? found)
  -- A slashed validator of the last state has a slashed key at the first state.
  --
  -- Otherwise the step carries a slashing that names its key.
  --
  -- Either way a validator of the first state holds that key.
  rcases (Run.nil.snoc step).slashed_evidence w member slashed within with
    ⟨v, memberV, key, -⟩ | ⟨a, b, st, contained, evidence⟩
  · obtain ⟨j, read⟩ := List.mem_iff_getElem?.mp memberV
    exact taken j v (by simpa using read) key
  · cases contained with
    | last =>
      obtain ⟨j, v, read, key⟩ := slashingEvidence_key step evidence
      exact taken j v read key
    | earlier inner _ => cases inner

/-- A key that R slashed and C did not has waited the slashings vector.

It assumes that no two different keys of the run to the split derive one legacy key.

Such a derivation at the upgrade to PQ would be a collision of SHAKE256 at 40 bytes. -/
theorem slashed_waits {g : ForkedBeaconState preset}
    {split pulled counted : BeaconState preset fork}
    -- A run reaches the split state from the state `g`.
    (toSplit : Run config checks g ⟨fork, split⟩)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (keys : ¬ LegacyKeyCollision toSplit.legacyKeys)
    -- A run reaches R from the split state.
    (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
    -- A run reaches C from the split state.
    (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The delay before a withdrawal is positive.
    (withdrawDelay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : ℕ} {validator : Validator}
    -- R holds `validator` at position `i`.
    (found : pulled.validators.data[i]? = some validator)
    -- That validator is slashed in R.
    (slashed : validator.slashed = true)
    -- C holds a validator at position `i`, and that validator is not slashed.
    (unslashedC : ((counted.validators.data[i]?).map (·.slashed)).getD true = false) :
    -- The withdrawable epoch is at least the split's epoch plus `EPOCHS_PER_SLASHINGS_VECTOR`.
    (getCurrentEpoch split).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
      validator.withdrawableEpoch.toNat := by
  -- The key may be one of the split's registry, or one that joined the registry after the split.
  by_cases inside : i < split.validators.data.size
  · have oldFound := Array.getElem?_eq_getElem inside
    cases oldSlashed : split.validators.data[i].slashed
    · exact (toPulled.newly_slashed_withdrawableEpoch caps
        withdrawDelay i _ validator oldFound found oldSlashed slashed).2
    -- A run keeps every slashing.
    -- So the counting state would hold a key slashed at the split slashed.
    · obtain ⟨now, nowFound, nowSlashed⟩ :=
        toCounted.slashedPersistence i _ oldFound oldSlashed
      simp [nowFound, nowSlashed] at unslashedC
  · -- The key joined the registry in R's run, and it was not slashed when it first appeared.
    obtain ⟨m, n, pre, step, post, -, notYet, arrived⟩ := Run.split_at_flip toPulled
      (fun z => i < z.state.validators.data.size) inside
      (Array.getElem?_eq_some_iff.mp found).1
    obtain ⟨w, arrivedFound⟩ : ∃ w, n.state.validators.data[i]? = some w :=
      ⟨_, Array.getElem?_eq_getElem arrived⟩
    -- The registry run stays at one fork, so its steps do not cross into PQ.
    have nLe : n.fork ≤ fork := fork_le_of_chainSteps post.chainSteps
    have mLe : m.fork ≤ n.fork := step.chainStep.fork_le
    have geM : fork ≤ m.fork := fork_le_of_chainSteps pre.chainSteps
    have unslashedAtN := PinDrift.Internal.fresh_unslashed (toSplit.append pre) step genesis
      (toSplit.not_legacyKeyCollision_append pre keys
        ((PqUncrossed.refl fork).prefix (Nat.le_trans mLe nLe)))
      (((PqUncrossed.refl fork).suffix geM).prefix nLe) (Nat.le_of_not_lt notYet) arrivedFound
    have delayed := (post.newly_slashed_withdrawableEpoch caps
      withdrawDelay i w validator arrivedFound found unslashedAtN slashed).2
    have forward : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch n.state).toNat :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps (pre.snoc step).chainSteps)
    omega

end PinDrift.Internal

open DirectSafety DirectSafety.Apriori.Internal

/-! ## The penalties of one key over several epochs

A key pays penalties only in the rewards pass at the end of each epoch.

So a bound on the pass rate at each last state of an epoch bounds its penalties over the branch. -/

namespace PinDrift.Internal

/-- The rate at which one rewards pass can debit a key, read at the last state of the epoch.

It reads the total active balance, the key's effective balance and its score there.

The pass reads the score after its update, which adds at most the score bias. -/
def passPenaltyRate (config : Config) (z : ForkedBeaconState preset) (v : ℕ) : ℕ :=
  let total := activeBalanceTotal z.state
  let score := if altair : .altair ≤ z.fork then
      (((z.state.inactivityScores altair).data[v]?).map (·.toNat)).getD 0 else 0
  (TIMELY_SOURCE_WEIGHT.toNat + TIMELY_TARGET_WEIGHT.toNat) * preset.BASE_REWARD_FACTOR.toNat *
      effectiveAt z v / (WEIGHT_DENOMINATOR.toNat * total.sqrt) +
    effectiveAt z v * (score + config.INACTIVITY_SCORE_BIAS.toNat) /
      (config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset z.fork).INACTIVITY_PENALTY_QUOTIENT.toNat)

/-- The penalties of one key in one segment of a branch fit its pass rate. -/
theorem segment_passDebit_le_guarded {m n : ForkedBeaconState preset}
    -- A run `mid` reaches `n` from `m`.
    (mid : Run config checks m n)
    -- Each position of the registry at `n` fits a 64-bit index.
    (indexable : n.state.RegistryIndexable)
    -- The fork of `m` is Altair or later.
    (altair : .altair ≤ m.fork) (high : ℕ)
    -- The epoch of `n` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch n.state).toNat ≤ high + 1)
    -- Every step of the segment starts at the epoch of its start `m`.
    (starts : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      mid.Contains step → getCurrentEpoch u.state = getCurrentEpoch m.state)
    -- The key `v` is in the registry of `m`.
    {v : ℕ} (inside : v < m.state.validators.data.size) (pen : ℕ)
    -- The pass rate is at most `pen` at the state `z` before a last step that is a slot step.
    (rate : ∀ {z : ForkedBeaconState preset} (pre : Run config checks m z)
      (ok : advanceSlotAcross config checks z = .ok n), mid = pre.snoc (Step.slot ok) →
      -- It is asked only when that last step reaches a later epoch than `z`.
      (getCurrentEpoch z.state).toNat < (getCurrentEpoch n.state).toNat →
      -- It is asked only when `z` reads a total active balance and a base reward per increment.
      (∃ total perIncrement, getTotalActiveBalance z.state = .ok total ∧
        getBaseRewardPerIncrement preset total = .ok perIncrement) →
      PinDrift.Internal.passPenaltyRate config z v ≤ pen)
    {found : List (BalanceEvent preset)}
    -- The balance events of the segment, for steps starting by epoch `high + 1`, are `found`.
    (replayed : mid.balanceEvents high = .ok found) :
    -- The penalties of `v` in those events are at most the bound below.
    (found.map (penaltyDebit v)).sum ≤
      -- The bound is `pen` when `n` is at a later epoch than `m`, and zero otherwise.
      if getCurrentEpoch m.state < getCurrentEpoch n.state then pen else 0 := by
  rcases DirectSafety.Apriori.Internal.segment_events_cases_any_fork mid altair high endEpoch
      starts replayed with same | ⟨u, inner, boundary, during, crossings, cached, rfl, uEpoch,
      crossing, duringOk, cachedOk, crossingsFree, -, kind⟩
  · -- A segment inside its epoch runs only blocks, which record no penalty.
    -- So a segment that stays in its epoch pays nothing.
    have free := epoch_penaltyFree mid same high replayed
    rw [penaltyDebit_sum_zero_of_free free]
    exact Nat.zero_le _
  -- The slot that ends the epoch runs the rewards pass, read at its last state.
  rw [ite_eq_left (uEpoch ▸ crossing)]
  have free := epoch_penaltyFree inner uEpoch high duringOk
  rcases kind with rfl | ⟨just, pass, rewarded, later, justified, scored, rewardedOk, rfl,
    laterSources, -⟩
  · simp only [List.map_append, List.sum_append, penaltyDebit_sum_zero_of_free free,
      penaltyDebit_sum_zero_of_free crossingsFree]
    exact Nat.zero_le _
  have altairU : .altair ≤ u.fork := Nat.le_trans altair (fork_le_of_chainSteps inner.chainSteps)
  have laterFree : PenaltyFree later := fun e member => by
    rcases laterSources e member with s | s | s <;> simp [s]
  simp only [List.map_append, List.sum_append, penaltyDebit_sum_zero_of_free free,
    penaltyDebit_sum_zero_of_free laterFree, penaltyDebit_sum_zero_of_free crossingsFree,
    Nat.zero_add, Nat.add_zero]
  -- The pass reads the registry, the slot and the scores of `u`, after one update of the scores.
  obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
  have one := justified.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have two := scored.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have validators : pass.validators = u.state.validators := two.1.trans one.1
  have slot : pass.slot = u.state.slot := two.2.2.2.2.trans one.2.2.2.2
  have passEpoch : getCurrentEpoch pass = getCurrentEpoch u.state := by
    simp only [getCurrentEpoch, slot]
  have scoredOk : processInactivityUpdates config just altairU = .ok pass := by
    simpa only [EpochStage.Edge, altairU, ↓reduceDIte] using scored
  have justScores := processJustificationAndFinalization_inactivityScores justified
  have grows := registryGrows_of_chainSteps inner.chainSteps
  have insidePass : v < pass.validators.data.size := by rw [validators]; omega
  have passIndexable : pass.RegistryIndexable := by
    have uSize := registryGrows_of_chainSteps (Run.nil.snoc (Step.slot boundary)).chainSteps
    show pass.validators.data.size ≤ 2 ^ 64
    rw [validators]
    exact uSize.trans indexable
  rcases replayRewards_penalty_scalar_cases altairU passIndexable rewardedOk {v}
      (fun j member => by rw [Finset.mem_singleton.mp member]; exact insidePass) with
    ⟨total, perIncrement, passTotal, perOk⟩ | quiet
  swap
  · simp only [Finset.sum_singleton] at quiet
    rw [quiet]
    exact Nat.zero_le _
  set score := (if later : .altair ≤ u.fork then
      (((u.state.inactivityScores later).data[v]?).map (·.toNat)).getD 0 else 0) with scoreDef
  have bound := passPenalties_le altairU passIndexable rewardedOk passTotal {v}
    (fun j member => by rw [Finset.mem_singleton.mp member]; exact insidePass)
    (maxScore := score + config.INACTIVITY_SCORE_BIAS.toNat) (fun j member found' updated => by
      rw [Finset.mem_singleton.mp member] at updated
      obtain ⟨old, olds, raised⟩ := processInactivityUpdates_score_le scoredOk updated
      rw [justScores] at olds
      have : old.toNat = score := by simp [scoreDef, altairU, olds]
      omega)
  simp only [Finset.sum_singleton] at bound
  have totalU : getTotalActiveBalance u.state = .ok total := by
    simpa only [getTotalActiveBalance, getActiveValidatorIndicesChecked, getTotalBalance,
      validators, passEpoch] using passTotal
  refine bound.trans (le_trans ?_ (rate inner boundary rfl
    (UInt64.lt_iff_toNat_lt.mp crossing) ⟨total, perIncrement, totalU, perOk⟩))
  -- The pass's reads are those of `u`.
  have weight : eligibleWeight pass v ≤ effectiveAt u v := by
    unfold eligibleWeight
    simp only [validators, effectiveAt]
    split <;> [split <;> simp_all; simp]
  unfold PinDrift.Internal.passPenaltyRate
  dsimp only
  rw [← getTotalActiveBalance_toNat totalU, ← scoreDef]
  apply Nat.add_le_add
  · apply Nat.div_le_div_right
    exact Nat.mul_le_mul_left _ weight
  · apply Nat.div_le_div_right
    exact Nat.mul_le_mul_right _ weight

/-- The penalties of one key over a branch from Altair are at most its pass rate per epoch ended. -/
theorem Run.passDebit_le {x y : ForkedBeaconState preset}
    -- The branch runs from the state `x` to the state `y`.
    (tail : Run config checks x y)
    -- Each position of the last registry fits a 64-bit validator index.
    (indexable : y.state.RegistryIndexable)
    -- The branch starts at or after Altair.
    (altair : .altair ≤ x.fork)
    -- The horizon of the recorded events.
    (high : ℕ)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The key `v` is a position of the first registry.
    {v : ℕ} (inside : v < x.state.validators.data.size)
    -- The bound on the pass rate.
    (pen : ℕ)
    -- At each state `z` before the end's epoch, if its totals compute, its rate is at most `pen`.
    (rate : ∀ {z : ForkedBeaconState preset} (pre : Run config checks x z)
      (post : Run config checks z y), tail = pre.append post →
      (getCurrentEpoch z.state).toNat < (getCurrentEpoch y.state).toNat →
      (∃ total perIncrement, getTotalActiveBalance z.state = .ok total ∧
        getBaseRewardPerIncrement preset total = .ok perIncrement) →
      PinDrift.Internal.passPenaltyRate config z v ≤ pen)
    -- The branch records the list `events` up to the horizon.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- The penalties of `v` sum to at most `pen` per epoch ended, each with one rewards pass.
    (events.map (penaltyDebit v)).sum ≤
      ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) * pen := by
  -- Summing the bounds for the segments covers the entire run.
  have total := run_cuts_le_any_fork high tail
    (fun z => (∃ total perIncrement, getTotalActiveBalance z.state = .ok total ∧
        getBaseRewardPerIncrement preset total = .ok perIncrement) →
      PinDrift.Internal.passPenaltyRate config z v ≤ pen)
    (penaltyDebit v) (fun t => if t < ix x y then pen else 0) rate
    (fun {m n} toM mid rest starts rates {found} found_ok => by
      have nIndexable : n.state.RegistryIndexable :=
        (registryGrows_of_chainSteps rest.chainSteps).trans indexable
      have ny := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
      have segment := PinDrift.Internal.segment_passDebit_le_guarded mid nIndexable
        (Nat.le_trans altair (fork_le_of_chainSteps toM.chainSteps)) high (by omega) starts
        (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps toM.chainSteps)) pen
        (fun {z} preZ ok split before totals =>
          rates preZ (Run.nil.snoc (Step.slot ok)) split before totals)
        found_ok
      refine segment.trans ?_
      split
      · rename_i before
        have := UInt64.lt_iff_toNat_lt.mp before
        have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toM.chainSteps)
        simp only [ix]
        rw [ite_eq_left (by omega)]
      · exact Nat.zero_le _)
    (ix x y + 1) (fun step member => steps_before_end tail step member) replayed
  -- Each epoch that the branch ends counts `pen`, and the epoch of its end counts nothing.
  rw [List.range_succ, List.map_append, List.sum_append,
    List.map_congr_left (g := fun _ => pen)
      (fun t member => ite_eq_left (List.mem_range.mp member)),
    List.map_const', List.sum_replicate, List.length_range] at total
  simpa [ix] using total

/-- The sync debit of one key in one event. -/
def syncDebit (v : ℕ) (event : BalanceEvent preset) : ℕ :=
  if event.source = .sync then actualBalanceAt event.before v - actualBalanceAt event.after v else 0

/-- The sync credit of a key in one event. -/
def syncCredit (v : ℕ) (event : BalanceEvent preset) : ℕ :=
  if event.source = .sync then actualBalanceAt event.after v - actualBalanceAt event.before v else 0

/-- The final balance plus debits covers the capped start balance of a key that stays unslashed. -/
theorem Run.balanceFloor_events_of_route {g x y : ForkedBeaconState preset}
    -- A run reaches `x` from the genesis state `g`, and the branch `tail` reaches `y` from `x`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The delay before a withdrawal is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas the registry at the end has at most `2^40` keys.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    -- The run does not cross into PQ.
    (within : PqUncrossed x.fork y.fork) (high : ℕ)
    -- The epoch of `y` is at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The state `x` holds `val` at position `v`.
    (v : ValidatorIndex) (val : Validator) (initial : x.state.validators.data[v.toNat]? = some val)
    -- The key has an assigned activation epoch, the branch starts from Electra, or keeps its fork.
    (route : (val.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .pectra ≤ x.fork) ∨
      y.fork ≤ x.fork)
    -- The number `quotient` is positive.
    (quotient : ℕ) (positive : 0 < quotient)
    -- Each step of the branch to a state `n` that holds the key meets the per-key floor's guards.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[v.toNat]? = some w →
      -- The exit epoch at `n` is after `high + 1`, or else the withdrawable epoch at `m` is.
      (high + 1 < w.exitEpoch.toNat ∨
        ∀ u, m.state.validators.data[v.toNat]? = some u → high + 1 < u.withdrawableEpoch.toNat) ∧
      -- The step starts before the epoch of `x` plus the slashings vector less its half.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The minimum slashing penalty quotient of the fork of `m` is at least `quotient`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The balance events of the step hold no event of a fork crossing.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing)
    -- The key is not slashed at `y`.
    (stays : ∀ w, y.state.validators.data[v.toNat]? = some w → w.slashed = false)
    {events : List (BalanceEvent preset)}
    -- The balance events of the branch, for steps starting by epoch `high + 1`, are `events`.
    (replayed : tail.balanceEvents high = .ok events) :
    -- The balance starts from the smaller of its value and the largest effective balance.
    min (actualBalanceAt x v.toNat) (maxEffectiveBalanceAtFork preset x.fork val).toNat ≤
      -- That is at most the final balance plus the penalty, sync and partial withdrawal debits.
      actualBalanceAt y v.toNat + (events.map (penaltyDebit v.toNat)).sum +
        (events.map (PinDrift.Internal.syncDebit v.toNat)).sum + (events.map (floorPartialDebit
          v)).sum := by
  have unslashed : val.slashed = false := by
    cases flag : val.slashed
    · rfl
    · obtain ⟨w, read, marked⟩ := tail.slashedPersistence v.toNat val initial flag
      simp [stays w read] at marked
  obtain ⟨last, trace, balance, debt, -, w, final, -, used, -⟩ :=
    FloorTrace.run_of_le_cap_of_route_any_fork shared tail genesis caps delay small within high
      endEpoch v
      val
      initial
      unslashed
      route (min (actualBalanceAt x v.toNat)
        (maxEffectiveBalanceAtFork preset x.fork val).toNat) 0 quotient
      (Nat.min_le_right _ _) positive guards replayed
  have clean : last.slashedHigh = none := by
    cases flag : last.slashedHigh with
    | none => rfl
    | some _ => simp [flag, stays w final] at used
  have floor := FloorTrace.unslashed_balance_floor trace (by simp) clean
  have split : (events.map (floorPenaltyDebit v.toNat)).sum =
      (events.map (penaltyDebit v.toNat)).sum + (events.map (PinDrift.Internal.syncDebit
        v.toNat)).sum := by
    rw [← List.sum_map_add]
    rfl
  rw [balance, debt, split] at floor
  omega

/-- The partial payments to one key, plus its entries left queued, fit its entries at the start. -/
theorem Run.partialDebit_net {x y : ForkedBeaconState preset}
    -- The branch is from Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- Each position of the registry at the end fits a 64-bit index.
    (indexable : y.state.RegistryIndexable)
    -- The run does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The epoch of `y` is at most `cutoff`.
    (high cutoff : ℕ) (endpoint : (getCurrentEpoch y.state).toNat ≤ cutoff)
    -- The cutoff is less than the start epoch plus the withdrawal delay, without the exit wait.
    (short : cutoff < (getCurrentEpoch x.state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (v : ValidatorIndex) {events : List (BalanceEvent preset)}
    -- The balance events of the branch, for steps starting by epoch `high + 1`, are `events`.
    (replayed : tail.balanceEvents high = .ok events) :
    -- The partial withdrawals that the events pay to `v` are added to the next sum.
    (events.map (floorPartialDebit v)).sum +
        -- That sum adds the amounts of the entries of `v` queued at `y` and due by `cutoff`.
        ((((y.state.pendingPartialWithdrawals
          (Nat.le_trans electra (fork_le_of_chainSteps tail.chainSteps))).data.toList.filter
            fun entry => decide (entry.validatorIndex = v)).filter
              (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map (·.amount.toNat)).sum ≤
      -- The total is at most the amounts of the entries of `v` queued at `x` and due by `cutoff`.
      ((((x.state.pendingPartialWithdrawals electra).data.toList.filter
        fun entry => decide (entry.validatorIndex = v)).filter
          (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map (·.amount.toNat)).sum := by
  obtain ⟨added, late, bound⟩ :=
    run_partial_queue_net_any_fork (partialCost_key v) high cutoff electra tail within
      (fun _ => partialCostGloas_key v)
      (Run.steps_indexable tail indexable)
      replayed endpoint
  have none : ((added.filter fun entry => decide (entry.validatorIndex = v)).filter
      (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro entry member
    have := late entry (List.mem_of_mem_filter member)
    simp only [decide_eq_true_eq]
    omega
  rw [none] at bound
  simpa using bound

/-- The partial payments to a key over a branch from Electra fit its entries due by the cutoff. -/
theorem Run.partialDebit_le {x y : ForkedBeaconState preset}
    -- The branch is from Electra.
    (tail : Run config checks x y) (electra : .pectra ≤ x.fork)
    -- Each position of the registry at the end fits a 64-bit index.
    (indexable : y.state.RegistryIndexable)
    -- The run does not cross into PQ.
    (within : PqUncrossed x.fork y.fork)
    -- The epoch of `y` is at most `cutoff`.
    (high cutoff : ℕ) (endpoint : (getCurrentEpoch y.state).toNat ≤ cutoff)
    -- The cutoff is less than the start epoch plus the minimum withdrawability delay.
    (short : cutoff < (getCurrentEpoch x.state).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (v : ValidatorIndex) {events : List (BalanceEvent preset)}
    -- The balance events of the branch, for steps starting by epoch `high + 1`, are `events`.
    (replayed : tail.balanceEvents high = .ok events) :
    -- The partial withdrawals that the events pay to `v` are at most the sum below.
    (events.map (floorPartialDebit v)).sum ≤
      -- That sum adds the amounts of the entries of `v` queued at `x` and due by `cutoff`.
      ((((x.state.pendingPartialWithdrawals electra).data.toList.filter
        fun entry => decide (entry.validatorIndex = v)).filter
          (fun entry => entry.withdrawableEpoch.toNat ≤ cutoff)).map (·.amount.toNat)).sum :=
  -- An entry appended along the branch is due no earlier than the delay after the start.
  Nat.le_of_add_right_le (PinDrift.Internal.Run.partialDebit_net tail electra indexable within high
    cutoff
    endpoint short v
    replayed)

end PinDrift.Internal

/-! ## The band of totals from the guard at the finalized state

The reserve bounds the rates on both branches using the call's total active balance.

The a priori guard at the finalized state supplies a floor and a ceiling on each total. -/

section Band

open DirectSafety.Apriori

/-- The guard of the pin at a state: the a priori guard, and a ratio before Electra.

From Gloas the a priori guard reads the churns of Gloas.

Before Electra the a priori guard asks no ratio of the ceiling to the floor.

So the pin bounds twice the window's last ceiling plus twice the previous-only stake.

The bound is three times the window's last floor.

The previous-only stake is active at the epoch before the state's but not at the state's epoch.

Like the a priori guard, it never holds before Altair. -/
def pinGuardAt (config : Config) (x : ForkedBeaconState preset) (high : ℕ) : Prop :=
  aprioriGuardAtWith config (decide (.glamsterdam ≤ x.fork)) x high ∧
    (x.fork < .pectra →
      2 * (stakeCeilingAt config x high (high + 1 - (getCurrentEpoch x.state).toNat) +
          DirectSafety.Apriori.previousOnlyStake x) ≤
        3 * stakeFloorAt config x high (high + 1 - (getCurrentEpoch x.state).toNat))

/-- From Electra the pin's guard is the a priori guard, with the churns of Gloas from Gloas. -/
theorem pinGuardAt_of_electra {x : ForkedBeaconState preset} {high : ℕ}
    (electra : .pectra ≤ x.fork)
    (guard : aprioriGuardAtWith config (decide (.glamsterdam ≤ x.fork)) x high) :
    pinGuardAt config x high :=
  ⟨guard, fun before => absurd electra (Nat.not_le_of_lt before)⟩

/-- Before Gloas the flag of the pin's guard is off. -/
theorem pinFlag_eq_false {x : ForkedBeaconState preset} (early : x.fork < .glamsterdam) :
    decide (Fork.glamsterdam ≤ x.fork) = false :=
  decide_eq_false (Nat.not_le_of_lt early)

/-- Before Gloas the pin's guard reads the a priori guard without the churns of Gloas. -/
theorem pinGuardAt.apriori {x : ForkedBeaconState preset} {high : ℕ}
    (guard : pinGuardAt config x high) (early : x.fork < .glamsterdam) :
    aprioriGuardAt config x high := by
  have apriori := guard.1
  rw [pinFlag_eq_false early] at apriori
  exact apriori

namespace PinDrift.Internal

/-- The ceiling of a window grows with the epoch of the window, with or without Gloas.

Up to the epochs before Electra it is the count path times the activation balance.

After them each epoch adds a nonnegative term. -/
theorem stakeCeilingAtWith_mono {gloas : Bool} {x : ForkedBeaconState preset} {high : ℕ}
    {s t : ℕ} (le : s ≤ t) :
    stakeCeilingAtWith config gloas x high s ≤ stakeCeilingAtWith config gloas x high t := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    refine ih.trans ?_
    by_cases inPath : 0 < preElectraEpochs config x high ∧ m + 1 ≤ preElectraEpochs config x high
    · cases m with
      | zero =>
        simp [stakeCeilingAtWith, stakeCeilingWith, inPath, activeCountPath]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      | succ m =>
        have prev : 0 < preElectraEpochs config x high ∧ m + 1 ≤ preElectraEpochs config x high :=
          ⟨inPath.1, by omega⟩
        simp only [stakeCeilingAtWith, stakeCeilingWith, inPath, prev, and_self, ↓reduceIte]
        exact Nat.mul_le_mul_left _ (countPath_monotone config _ (Nat.le_succ _))
    · conv_rhs => simp only [stakeCeilingAtWith, stakeCeilingWith, inPath, ↓reduceIte]
      simp only [stakeCeilingAtWith]
      omega

/-- The ceiling of a window grows with the epoch of the window, without Gloas. -/
theorem stakeCeilingAt_mono {x : ForkedBeaconState preset} {high : ℕ} {s t : ℕ} (le : s ≤ t) :
    stakeCeilingAt config x high s ≤ stakeCeilingAt config x high t :=
  stakeCeilingAtWith_mono (gloas := false) le

/-- The floor of a window falls with the epoch of the window, with or without Gloas. -/
theorem stakeFloorAtWith_anti {gloas : Bool} {x : ForkedBeaconState preset} {high : ℕ}
    {s t : ℕ} (le : s ≤ t) :
    stakeFloorAtWith config gloas x high t ≤ stakeFloorAtWith config gloas x high s := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    refine Nat.le_trans ?_ ih
    simp only [stakeFloorAtWith, stakeFloorWith, stakeFloorPath]
    omega

/-- The floor of a window falls with the epoch of the window, without Gloas. -/
theorem stakeFloorAt_anti {x : ForkedBeaconState preset} {high : ℕ} {s t : ℕ}
    (le : s ≤ t) : stakeFloorAt config x high t ≤ stakeFloorAt config x high s :=
  stakeFloorAtWith_anti (gloas := false) le

/-- From Electra, the guard bounds twice the window's last ceiling by three times its last floor.

It holds with or without Gloas.

The window's last index is the epoch after `high`, counted from the guarded state's epoch. -/
theorem ratio_of_guardWith {gloas : Bool} {x : ForkedBeaconState preset} {high : ℕ}
    (electra : .pectra ≤ x.fork) (guard : aprioriGuardAtWith config gloas x high) :
    2 * stakeCeilingAtWith config gloas x high (high + 1 - (getCurrentEpoch x.state).toNat) ≤
      3 * stakeFloorAtWith config gloas x high (high + 1 - (getCurrentEpoch x.state).toNat) := by
  have notBefore : ¬ x.fork < .pectra := Nat.not_lt_of_ge electra
  have zero : preElectraEpochs config x high = 0 := by simp [preElectraEpochs, notBefore]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ratioGuard, -⟩ := id guard
  rw [zero] at ratioGuard
  have ratio := ratioGuard (high + 1 - (getCurrentEpoch x.state).toNat) (Nat.zero_le _)
    (by unfold driftHorizon; omega)
  simpa [stakeCeilingAtWith, stakeFloorAtWith, zero] using ratio

/-- Under the pin's guard, twice the window's last ceiling is at most three times its last floor.

It holds at every fork, with the churns of Gloas from Gloas. -/
theorem ratio_of_pinGuard {x : ForkedBeaconState preset} {high : ℕ}
    (guard : pinGuardAt config x high) :
    2 * stakeCeilingAtWith config (decide (.glamsterdam ≤ x.fork)) x high
        (high + 1 - (getCurrentEpoch x.state).toNat) ≤
      3 * stakeFloorAtWith config (decide (.glamsterdam ≤ x.fork)) x high
        (high + 1 - (getCurrentEpoch x.state).toNat) := by
  by_cases electra : .pectra ≤ x.fork
  · exact ratio_of_guardWith electra guard.1
  have before := Nat.lt_of_not_le electra
  have ratio := guard.2 before
  rw [pinFlag_eq_false (Nat.lt_trans before (by decide))]
  simp only [stakeCeilingAt, stakeFloorAt] at ratio
  omega

/-- A state reached from a guarded state within its window has a total in the window's band. -/
theorem total_within_guard {g x z : ForkedBeaconState preset} {high : ℕ}
    -- A run reaches the guarded state `x` from the genesis state `g`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the direct safety conditions.
    (parameters : DirectSafety.Parameters preset)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The pin's guard holds at `x` for the horizon `high`.
    (guard : pinGuardAt config x high)
    -- A run reaches the state `z` from `x`.
    (run : Run config checks x z)
    -- The state `z` is before Gloas if `x` is.
    (flag : x.fork < .glamsterdam → z.fork < .glamsterdam)
    -- From Gloas the registry of `z` has at most `2^40` validators.
    (small : .glamsterdam ≤ z.fork → z.state.validators.data.size ≤ 2 ^ 40)
    (pq : DirectSafety.Apriori.Internal.PqGuard shared run)
    -- The state `z` is at an epoch of at most `high + 1`.
    (within : (getCurrentEpoch z.state).toNat ≤ high + 1)
    -- The total active balance of `z` is `total`.
    {total : Gwei}
    (totalOk : getTotalActiveBalance z.state = .ok total) :
    -- The window's floor at the index of `z` is at most `total`, with Gloas churns if `x` is Gloas.
    stakeFloorAtWith config (decide (.glamsterdam ≤ x.fork)) x high (ix x z) ≤ total.toNat ∧
      -- The total is at most the ceiling of the window at that index.
      total.toNat ≤ stakeCeilingAtWith config (decide (.glamsterdam ≤ x.fork)) x high (ix x z) := by
  obtain ⟨-, -, value⟩ := getTotalBalance_ok_iff_stake.mp (getTotalActiveBalance_ok totalOk)
  by_cases gloas : .glamsterdam ≤ x.fork
  · -- From Gloas the guard is the a priori guard with the churns of Gloas.
    have on : decide (Fork.glamsterdam ≤ x.fork) = true := decide_eq_true gloas
    have electra : .pectra ≤ x.fork := Nat.le_trans (by decide) gloas
    have apriori := guard.1
    rw [on] at apriori ⊢
    obtain ⟨ceiling, -, floor⟩ := ceilingFloor_electraWith shared run high true
      ⟨genesis, parameters, caps, aligned, fun off => absurd off (by decide), within, apriori,
        small, pq⟩ twoSlots electra
    have unit := (ceiling_unit_of_guardWith shared genesis pq.sharedKeys aligned electra
      apriori).trans
      (stakeCeilingAtWith_mono (Nat.zero_le (ix x z)))
    refine ⟨floor total totalOk, ?_⟩
    rw [value]
    exact max_le unit ceiling
  · -- Before Gloas the state is before Gloas too.
    have early : x.fork < .glamsterdam := Nat.lt_of_not_le gloas
    have off : decide (Fork.glamsterdam ≤ x.fork) = false := decide_eq_false gloas
    have apriori := guard.apriori early
    rw [off]
    obtain ⟨ceiling, -, floor⟩ := DirectSafety.ceilingFloor shared run high
      ⟨genesis, parameters, caps, aligned, flag early, within, apriori⟩ twoSlots
    have unit := (DirectSafety.increment_le_ceiling_of_guard shared genesis caps aligned
      apriori pq.sharedKeys).trans (stakeCeilingAt_mono (Nat.zero_le (ix x z)))
    refine ⟨floor total totalOk, ?_⟩
    rw [value]
    exact max_le unit ceiling

/-- Two states reached from a guarded state within its window have totals within three halves. -/
theorem total_band_of_guard {g x y z : ForkedBeaconState preset} {high : ℕ}
    -- A run reaches the guarded state `x` from the genesis state `g`.
    (shared : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset meets the direct safety conditions.
    (parameters : DirectSafety.Parameters preset)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The pin's guard holds at `x` for the horizon `high`.
    (guard : pinGuardAt config x high)
    -- A run reaches the state `y` from `x`.
    (toY : Run config checks x y)
    -- The state `y` is before Gloas if `x` is.
    (yFlag : x.fork < .glamsterdam → y.fork < .glamsterdam)
    -- From Gloas the registry of `y` has at most `2^40` validators.
    (ySmall : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (yPq : DirectSafety.Apriori.Internal.PqGuard shared toY)
    -- The state `y` is at an epoch of at most `high + 1`.
    (yWithin : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- A run reaches the state `z` from `x`.
    (toZ : Run config checks x z)
    -- The state `z` is before Gloas if `x` is.
    (zFlag : x.fork < .glamsterdam → z.fork < .glamsterdam)
    -- From Gloas the registry of `z` has at most `2^40` validators.
    (zSmall : .glamsterdam ≤ z.fork → z.state.validators.data.size ≤ 2 ^ 40)
    (zPq : DirectSafety.Apriori.Internal.PqGuard shared toZ)
    -- The state `z` is at an epoch of at most `high + 1`.
    (zWithin : (getCurrentEpoch z.state).toNat ≤ high + 1)
    -- The total active balances of `y` and `z`.
    {yTotal zTotal : Gwei}
    -- The total active balance of `y` is `yTotal`.
    (yOk : getTotalActiveBalance y.state = .ok yTotal)
    -- The total active balance of `z` is `zTotal`.
    (zOk : getTotalActiveBalance z.state = .ok zTotal) :
    -- Twice the total of `z` is at most three times the total of `y`.
    2 * zTotal.toNat ≤ 3 * yTotal.toNat := by
  -- The guard asks that twice the last ceiling be at most three times the last floor.
  have ratio := PinDrift.Internal.ratio_of_pinGuard guard
  -- Both totals lie between the window's last floor and ceiling.
  obtain ⟨yLow, -⟩ := PinDrift.Internal.total_within_guard shared genesis parameters caps aligned
    twoSlots guard toY yFlag ySmall yPq yWithin yOk
  obtain ⟨-, zHigh⟩ := PinDrift.Internal.total_within_guard shared genesis parameters caps aligned
    twoSlots guard toZ zFlag zSmall zPq zWithin zOk
  -- Both indices are at most the window's last index.
  have yAnti := PinDrift.Internal.stakeFloorAtWith_anti (config := config)
    (gloas := decide (.glamsterdam ≤ x.fork)) (x := x) (high := high)
    (show ix x y ≤ high + 1 - (getCurrentEpoch x.state).toNat by simp only [ix]; omega)
  have zMono := PinDrift.Internal.stakeCeilingAtWith_mono (config := config)
    (gloas := decide (.glamsterdam ≤ x.fork)) (x := x) (high := high)
    (show ix x z ≤ high + 1 - (getCurrentEpoch x.state).toNat by simp only [ix]; omega)
  -- So the band follows from the guard, and nothing assumes it.
  omega

end PinDrift.Internal

/-- The preset facts that the pin and its drift bound need.

Each field is a fact about the preset alone, and a deployed preset has it.

The slashing facts hold at every fork, as the pin needs them before Electra too. -/
structure PinPresetFacts (preset : Preset) : Prop where
  /-- (preset fact) An increment is at least 900 times the slashings vector.

  On mainnet they are `10^9` gwei and `2^13` epochs.

  The Phase 0 beacon chain specification sets them, §Presets, Gwei values and State list lengths.
  -/
  rounding : 900 * preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  /-- (preset fact) At every fork an increment is at least 14 times the slashing quotient.

  On mainnet the largest quotient is `2^12`, in Electra.

  The Electra beacon chain specification sets it, §Presets, Rewards and penalties. -/
  slash : ∀ fork : Fork,
    14 * (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ≤
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  /-- (preset fact) The slashings vector has at least four epochs. -/
  vector : 4 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat
  /-- (preset fact) At every fork the slashing quotient is at least two. -/
  quotient : ∀ fork : Fork,
    2 ≤ (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
  /-- (preset fact) At every fork the margin leaves room to climb after losing a third of the stake.

  It reads the maximum effective balance, the band, and the slashing quotient. -/
  margin : ∀ fork : Fork, 2400 * (2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
      preset.MAX_EFFECTIVE_BALANCE.toNat /
        (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
      preset.downwardBand - 1) + 2400 * preset.downwardBand +
    2400 * ((preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand +
      (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat - 1) /
        (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat) ≤
    1591 * (preset.MAX_EFFECTIVE_BALANCE.toNat + preset.downwardBand)
  /-- (preset fact) Ten upward bands fit in the maximum effective balance. -/
  band : 10 * preset.upwardBand ≤ preset.MAX_EFFECTIVE_BALANCE.toNat
  /-- (preset fact) The upward band is at most the downward band and one increment. -/
  upward : preset.upwardBand ≤ preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  /-- (preset fact) At every fork eleven largest slashing penalties fit in ten times the drop.

  The drop is the penalty and the downward band, rounded up to whole increments. -/
  slashGain : ∀ fork : Fork, 11 * PinTerms.slashPenaltyAt preset fork <
    10 * (PinTerms.slashUnitsAt preset fork * preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
  /-- (preset fact) At every fork the floor of a new key is at least an increment. -/
  newKey : ∀ fork : Fork, preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
    2 * preset.MAX_EFFECTIVE_BALANCE.toNat / 3 -
      preset.MAX_EFFECTIVE_BALANCE.toNat /
        (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat -
      preset.downwardBand - preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  /-- (preset fact) At every fork the whistleblower quotient is at least thirty. -/
  whistleblower : ∀ fork : Fork,
    30 ≤ (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  /-- (preset fact) A large penalty is at most one gwei above its drop less one increment.

  A penalty is large when it is an increment or more. -/
  slashRound : ∀ fork : Fork,
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ PinTerms.slashPenaltyAt preset fork →
      PinTerms.slashPenaltyAt preset fork ≤
        (PinTerms.slashUnitsAt preset fork - 1) * preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1
  /-- (preset fact) The whistleblower quotient is thirty times a slashing's increments or more. -/
  whistleSlash : ∀ fork : Fork, 30 * PinTerms.slashUnitsAt preset fork ≤
    (EthLib.Consensus.parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  /-- (preset fact) The increment times the base reward factor is `2 ^ 35` or more, never small.

  On mainnet they are `10^9` gwei and `2^6`.

  The Phase 0 beacon chain specification sets them, §Presets, Gwei values and Rewards and penalties.
  -/
  rewardScale : 2 ^ 35 ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat
  /-- (preset fact) An increment is at least `10 ^ 8` gwei, which excludes a small increment.

  On mainnet it is `10^9` gwei: Phase 0 beacon chain specification, §Presets, Gwei values. -/
  incrementSize : 10 ^ 8 ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  /-- (preset fact) A sync committee period has at least one epoch. -/
  syncPeriod : preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD ≠ 0
  /-- (preset fact) Four downward bands fit in an increment. -/
  quarterBand : 4 * preset.downwardBand ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  /-- (preset fact) The proposer lookahead ends before activity stops being fixed. -/
  covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat
  /-- (preset fact) The increment times the base reward factor does not overflow a `Gwei`. -/
  fits : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64
  /-- (preset fact) An increment is at most four downward bands, which rules out a tiny band. -/
  bandLow : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ 4 * preset.downwardBand
  /-- (preset fact) The activation balance is at most the largest effective balance before Electra.

  With the cap order, the two are equal, as the upgrade to Electra needs. -/
  activation : ActivationWithinMaxEffective preset
  /-- (preset fact) The registry limit is at most `2^40`, the bound that the pin's setting reads.

  It equals `2^40` on mainnet and minimal. -/
  registryLimit : preset.VALIDATOR_REGISTRY_LIMIT.toNat ≤ 2 ^ 40

namespace PinDrift.Internal

/-- The downward band is below an increment.

Four bands fit in an increment, and an increment is positive. -/
theorem PinPresetFacts.below (facts : PinPresetFacts preset) :
    preset.downwardBand < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  have := facts.quarterBand
  have := facts.incrementSize
  omega

/-- A slashing's largest penalty and the downward band fit in the increments that it drops. -/
theorem PinPresetFacts.slashBand (facts : PinPresetFacts preset) (fork : Fork) :
    PinTerms.slashPenaltyAt preset fork + preset.downwardBand ≤
      PinTerms.slashUnitsAt preset fork * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  have := facts.incrementSize
  unfold PinTerms.slashUnitsAt
  generalize PinTerms.slashPenaltyAt preset fork + preset.downwardBand = a
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat = inc at *
  have split := Nat.div_add_mod (a + inc - 1) inc
  have small := Nat.mod_lt (a + inc - 1) (show 0 < inc by omega)
  have most := Nat.mul_le_mul_right inc (le_max_right 1 ((a + inc - 1) / inc))
  rw [Nat.mul_comm] at split
  omega

/-- The base reward factor is positive, since its product with an increment is at least `2 ^ 35`. -/
theorem PinPresetFacts.reward (facts : PinPresetFacts preset) :
    1 ≤ preset.BASE_REWARD_FACTOR.toNat := by
  have scale := facts.rewardScale
  rcases Nat.eq_zero_or_pos preset.BASE_REWARD_FACTOR.toNat with zero | positive
  · rw [zero, Nat.mul_zero] at scale
    exact absurd scale (by decide)
  · exact positive

/-- Forty-four slashings vectors fit in three increments.

It compares epochs with gwei, since the unit gain adds two gwei of rounding for each epoch.

An increment is at least 900 slashings vectors. -/
theorem PinPresetFacts.vectorSmall (facts : PinPresetFacts preset) :
    44 * preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  have := facts.rounding
  omega

end PinDrift.Internal

/-- The mainnet preset has the preset facts of the pin. -/
theorem PinPresetFacts.mainnet : PinPresetFacts Preset.mainnet :=
  ⟨by decide, fun fork => by cases fork <;> decide, by decide,
    fun fork => by cases fork <;> decide, fun fork => by cases fork <;> decide, by decide,
    by decide, fun fork => by cases fork <;> decide, fun fork => by cases fork <;> decide,
    fun fork => by cases fork <;> decide, fun fork => by cases fork <;> decide,
    fun fork => by cases fork <;> decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ActivationWithinMaxEffective.mainnet, by decide⟩

/-- The minimal preset has the preset facts of the pin.

On minimal, the slashings vector is 64 epochs, so half of it is 32 epochs.

The minimal Phase 0 preset sets the vector, §State list lengths.

So the pin's guard holds only at a call at most 27 epochs past the finalized state. -/
theorem PinPresetFacts.minimal : PinPresetFacts Preset.minimal :=
  ⟨by decide, fun fork => by cases fork <;> decide, by decide,
    fun fork => by cases fork <;> decide, fun fork => by cases fork <;> decide, by decide,
    by decide, fun fork => by cases fork <;> decide, fun fork => by cases fork <;> decide,
    fun fork => by cases fork <;> decide, fun fork => by cases fork <;> decide,
    fun fork => by cases fork <;> decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ActivationWithinMaxEffective.minimal, by decide⟩

namespace PinDrift.Internal

/-- Under the pin's guard, the floor of the window at its start leaves room for the window. -/
theorem first_floor_of_guard {g x : ForkedBeaconState preset} {high : ℕ}
    -- A run reaches the guarded state `x` from the state `g`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- Each largest effective balance is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The pin's guard holds at `x` for the horizon `high`.
    (guard : pinGuardAt config x high)
    -- No two keys of the run derive one legacy key at the upgrade to PQ.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- The preset meets the pin's facts, such as an increment of at least 900 slashings vectors.
    (facts : PinPresetFacts preset) :
    -- The first floor, with Gloas churns if `x` is Gloas, is at least 600 per epoch of the window.
    600 * (high + 2 - (getCurrentEpoch x.state).toNat) ≤
        stakeFloorAtWith config (decide (.glamsterdam ≤ x.fork)) x high 0 ∧
      -- It is also at least 9 minimum slashing penalty quotients of the fork of `x`.
      9 * (EthLib.Consensus.parameters preset x.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ≤
        stakeFloorAtWith config (decide (.glamsterdam ≤ x.fork)) x high 0 := by
  -- The first floor is at least two thirds of an increment, at every fork from Altair.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, window, -⟩ := id guard.1
  -- The guard asks that twice the last ceiling be at most three times the last floor.
  have ratio := PinDrift.Internal.ratio_of_pinGuard guard
  -- The ceiling is at least an increment.
  have first : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      stakeCeilingAtWith config (decide (.glamsterdam ≤ x.fork)) x high 0 := by
    by_cases gloas : .glamsterdam ≤ x.fork
    · have apriori := guard.1
      rw [decide_eq_true gloas] at apriori ⊢
      exact ceiling_unit_of_guardWith shared genesis keys aligned (Nat.le_trans (by decide) gloas)
        apriori
    · rw [decide_eq_false gloas]
      exact DirectSafety.increment_le_ceiling_of_guard shared genesis caps aligned
        (guard.apriori (Nat.lt_of_not_le gloas)) keys
  -- The ceiling grows and the floor falls with the epoch of the window.
  have unit := first.trans (PinDrift.Internal.stakeCeilingAtWith_mono
    (Nat.zero_le (high + 1 - (getCurrentEpoch x.state).toNat)))
  have anti := PinDrift.Internal.stakeFloorAtWith_anti (config := config)
    (gloas := decide (.glamsterdam ≤ x.fork)) (x := x) (high := high)
    (Nat.zero_le (high + 1 - (getCurrentEpoch x.state).toNat))
  have rounding := facts.rounding
  have slash := facts.slash x.fork
  simp only [stakeCeilingAtWith, stakeFloorAtWith] at unit anti ratio ⊢
  unfold driftHorizon at window
  constructor <;> omega

end PinDrift.Internal

end Band

namespace PinDrift.Internal

/-! ## Credits to exiting keys -/

/-- A pending deposit leaves a balance alone unless its key is first found at that position. -/
private theorem applyPendingDeposit_frame {s s' : BeaconState preset fork}
    -- The pending deposit that is applied.
    {deposit : PendingDeposit}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- Applying the deposit to the state `s` gives the state `s'`.
    (computed : applyPendingDeposit config checks s deposit = .ok s')
    -- The position `i` is in the registry of `s`.
    {i : ℕ}
    (inside : i < s.validators.data.size)
    -- The first validator with the deposit's public key is not at position `i`.
    (other : s.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey) ≠
      some i) :
    -- The balance at position `i` stays.
    s'.balances.data[i]? = s.balances.data[i]? ∧
      s'.validators.data[i]? = s.validators.data[i]? := by
  cases found : s.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey)
    with
  | some position =>
    -- A top-up raises the balance at the position of the key only.
    have ne : i ≠ position := fun same => other (same ▸ found)
    exact ⟨applyPendingDeposit_known_others found computed i ne,
      by rw [(applyPendingDeposit_known_registry found computed).1]⟩
  | none =>
    refine ⟨DirectSafety.Apriori.Internal.applyPendingDeposit_absent_balances altair found
      computed inside, ?_⟩
    rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
    · rfl
    · rw [increaseBalance_validators raised]
    · rw [addValidatorToRegistry_validators_eq_push added, Array.getElem?_push_lt inside,
        Array.getElem?_eq_getElem inside]

/-- A pass over pending deposits leaves a balance alone while its key exits and is not withdrawn.

The pass postpones each deposit whose key first finds that validator. -/
private theorem passPendingDeposits_exited_balance (altair : .altair ≤ fork) {i : ℕ}
    {v : Validator} (exited : v.exitEpoch.toNat < 2 ^ 64 - 1) {nextEpoch : Epoch}
    (held : nextEpoch.toNat ≤ v.withdrawableEpoch.toNat) {stop : PendingDeposit → Bool}
    {available : Gwei} :
    ∀ {deposits : List PendingDeposit} {s : BeaconState preset fork} {processed : Gwei}
      {count : ℕ} {postponed : Array PendingDeposit} {pass},
      passPendingDeposits config checks stop nextEpoch available s processed count postponed
        deposits = .ok pass →
      s.validators.data[i]? = some v →
      pass.1.state.balances.data[i]? = s.balances.data[i]? ∧
        pass.1.state.validators.data[i]? = some v
  | [], _, _, _, _, _, computed, at_i => by
    simp only [passPendingDeposits, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, at_i⟩
  | deposit :: rest, s, processed, count, postponed, pass, computed, at_i => by
    unfold passPendingDeposits at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨rfl, at_i⟩
    simp only [bind_ok_iff, pure, Except.pure] at computed
    obtain ⟨⟨exits, withdrawn⟩, statusOk, computed⟩ := computed
    dsimp only at computed
    have inside : i < s.validators.data.size := (Array.getElem?_eq_some_iff.mp at_i).1
    -- A deposit whose key first finds the position reads that it exits and is not withdrawn.
    have target (hit : s.validators.data.findIdx?
        (·.pubkey == depositRegistryKey fork deposit.pubkey) = some i) :
        exits = true ∧ withdrawn = false := by
      have status := depositTargetStatus_of_ok (liftAccessor_ok.mp statusOk)
      simp only [Array.find?_eq_bind_findIdx?_getElem?, hit, Option.bind_some, at_i,
        Prod.mk.injEq] at status
      obtain ⟨rfl, rfl⟩ := status
      exact ⟨decide_eq_true exited, decide_eq_false (by omega)⟩
    -- A deposit applied there goes to another position, so it keeps this one.
    have applied {t : BeaconState preset fork}
        (step : applyPendingDeposit config checks s deposit = .ok t)
        (cond : exits = false ∨ withdrawn = true) :
        t.balances.data[i]? = s.balances.data[i]? ∧ t.validators.data[i]? = some v := by
      obtain ⟨kept, same⟩ := applyPendingDeposit_frame altair step inside fun hit => by
        obtain ⟨one, two⟩ := target hit
        rcases cond with c | c <;> simp [one, two] at c
      exact ⟨kept, same.trans at_i⟩
    split at computed
    · rename_i isWithdrawn
      obtain ⟨t, step, next, recurse, ret⟩ := bind_ok_iff.mp computed |>.imp fun _ =>
        And.imp_right bind_ok_iff.mp
      obtain rfl := (Except.ok.inj ret)
      obtain ⟨one, at_t⟩ := applied step (.inr isWithdrawn)
      obtain ⟨two, final⟩ := passPendingDeposits_exited_balance altair exited held recurse at_t
      exact ⟨two.trans one, final⟩
    split at computed
    · -- A deposit to a validator that exits and is not withdrawn waits.
      obtain ⟨next, recurse, ret⟩ := bind_ok_iff.mp computed
      obtain rfl := (Except.ok.inj ret)
      have final := passPendingDeposits_exited_balance altair exited held recurse at_i
      exact final
    rename_i notExits
    obtain ⟨total, -, rest⟩ := bind_ok_iff.mp computed
    split at rest
    · obtain rfl := (Except.ok.inj rest)
      exact ⟨rfl, at_i⟩
    obtain ⟨t, step, next, recurse, ret⟩ := bind_ok_iff.mp rest |>.imp fun _ =>
      And.imp_right bind_ok_iff.mp
    obtain rfl := (Except.ok.inj ret)
    obtain ⟨one, at_t⟩ := applied step (.inl (by simpa using notExits))
    obtain ⟨two, final⟩ := passPendingDeposits_exited_balance altair exited held recurse at_t
    exact ⟨two.trans one, final⟩

/-- From Electra, the pending deposits of an epoch leave a key's balance alone.

This holds while the key exits and is not yet withdrawable.

The deposit queue postpones deposits to such a key. -/
theorem processPendingDeposits_exited_balance {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork}
    (computed : processPendingDeposits config checks state electra = .ok after)
    {i : ℕ} {v : Validator} (found : state.validators.data[i]? = some v)
    (exited : v.exitEpoch.toNat < 2 ^ 64 - 1)
    (held : (getCurrentEpoch state).toNat < v.withdrawableEpoch.toNat) :
    after.balances.data[i]? = state.balances.data[i]? := by
  obtain ⟨nextEpoch, churn, available, finalizedSlot, pass, nextOk, churnOk, availableOk,
    finalizedOk, passed, -, balances, -, -⟩ :=
    processPendingDeposits_pass computed
  -- The pass reads the epoch after the current one.
  have next := (addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
  have one : (1 : UInt64).toNat = 1 := rfl
  rw [balances]
  exact (passPendingDeposits_exited_balance (Nat.le_trans (by decide) electra) exited
    (by omega) passed found).1

end PinDrift.Internal

end EthLib.Consensus.Models.Network
