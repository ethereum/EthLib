module

public import EthLib.Consensus.Proofs.DirectSafety.Apriori.Ownership
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.Slot
import Batteries.Data.UInt

/-!
# The supported branch and the first drop of a key

A supported branch meets the premises of the bound.

Along it, this module follows each key to the first drop of its effective balance.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety.Apriori.Internal

open Base Classical Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

noncomputable section

section RunContracts
variable {g x y : ForkedBeaconState preset}

def Supported (_shared : Run config checks g x) (_tail : Run config checks x y) (high : Nat) :
    Prop :=
  Genesis (config := config) (checks := checks) g ∧ Parameters preset ∧ CapOrder preset ∧
    MaxEffectiveBalancesAligned preset ∧ y.fork < .glamsterdam ∧
    (getCurrentEpoch y.state).toNat ≤ high + 1 ∧ aprioriGuardAt config x high

/-- The PQ guard of a branch: a shared run, then a tail that does not cross into PQ.

The upgrade to PQ rewrites the key of every validator, so the tail may not cross it.

No two keys of the branch may derive one legacy key at that upgrade.

Such a pair would be a collision of SHAKE256 at 40 bytes.

From PQ it assumes the delay for unregistered validators is at least the least withdrawal delay.

From PQ it also assumes that each backlog of the shared run before PQ fits that delay. -/
def PqGuard (shared : Run config checks g x) (tail : Run config checks x y) : Prop :=
  PqUncrossed x.fork y.fork ∧ ¬ LegacyKeyCollision (shared.append tail).legacyKeys ∧
    (.pq ≤ y.fork → config.WithdrawalDelaysOrdered) ∧
    (.pq ≤ y.fork → shared.ConsolidationBacklogsBounded)

/-- A branch that ends before PQ meets the PQ guard. -/
theorem PqGuard.of_lt_pq {shared : Run config checks g x} {tail : Run config checks x y}
    (early : y.fork < .pq) : PqGuard shared tail :=
  ⟨.of_lt_pq early, (shared.append tail).not_legacyKeyCollision_of_lt_pq early,
    fun late => absurd early (Nat.not_lt_of_le late),
    fun late => absurd early (Nat.not_lt_of_le late)⟩

/-- A branch meets the PQ guard from conditions on its shared run and the start of its tail.

The tail does not cross into PQ, and no two keys of the shared run derive one legacy key.

From PQ at the start of the tail, the delays are in order and the backlogs fit. -/
theorem PqGuard.of_start {shared : Run config checks g x} {tail : Run config checks x y}
    (within : PqUncrossed x.fork y.fork) (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (delays : .pq ≤ x.fork → config.WithdrawalDelaysOrdered)
    (backlog : .pq ≤ x.fork → shared.ConsolidationBacklogsBounded) : PqGuard shared tail :=
  ⟨within, shared.not_legacyKeyCollision_append tail keys within,
    fun late => delays (within.resolve_left (Nat.not_lt_of_le late)),
    fun late => backlog (within.resolve_left (Nat.not_lt_of_le late))⟩

/-- No two keys of the shared run of a guarded branch derive one legacy key. -/
theorem PqGuard.sharedKeys {shared : Run config checks g x} {tail : Run config checks x y}
    (guard : PqGuard shared tail) : ¬ LegacyKeyCollision shared.legacyKeys :=
  shared.not_legacyKeyCollision_prefix tail guard.2.1

/-- A run from the start of a guarded tail, with a run on to its end, is guarded. -/
theorem PqGuard.before {z : ForkedBeaconState preset} {shared : Run config checks g x}
    {tail : Run config checks x y} (guard : PqGuard shared tail) (pre : Run config checks x z)
    (post : Run config checks z y) : PqGuard shared pre := by
  have fork := fork_le_of_chainSteps post.chainSteps
  have within := post.pqUncrossed_prefix guard.1
  exact ⟨within, shared.not_legacyKeyCollision_append pre guard.sharedKeys within,
    fun late => guard.2.2.1 (Nat.le_trans late fork),
    fun late => guard.2.2.2 (Nat.le_trans late fork)⟩

/-- A supported branch with the Gloas flag `gloas`.

With the flag off, its end is before Gloas.

From Gloas, the registry at its end has at most `2^40` keys, the flag of a builder index.

It meets the PQ guard. -/
def SupportedWith (gloas : Bool) (shared : Run config checks g x) (tail : Run config checks x y)
    (high : Nat) : Prop :=
  Genesis (config := config) (checks := checks) g ∧ Parameters preset ∧ CapOrder preset ∧
    MaxEffectiveBalancesAligned preset ∧ (gloas = false → y.fork < .glamsterdam) ∧
    (getCurrentEpoch y.state).toNat ≤ high + 1 ∧ aprioriGuardAtWith config gloas x high ∧
    (.glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40) ∧ PqGuard shared tail

/-- A supported branch is a supported branch with the Gloas flag off. -/
theorem Supported.toWith {shared : Run config checks g x} {tail : Run config checks x y}
    {high : Nat} (supported : Supported shared tail high) :
    SupportedWith false shared tail high :=
  ⟨supported.1, supported.2.1, supported.2.2.1, supported.2.2.2.1,
    fun _ => supported.2.2.2.2.1, supported.2.2.2.2.2.1, supported.2.2.2.2.2.2,
    fun gloas => absurd supported.2.2.2.2.1 (Nat.not_lt_of_le gloas),
    .of_lt_pq (Nat.lt_trans supported.2.2.2.2.1 (by decide))⟩

/-- A supported branch with the Gloas flag off is a supported branch. -/
theorem SupportedWith.toSupported {shared : Run config checks g x} {tail : Run config checks x y}
    {high : Nat} (supported : SupportedWith false shared tail high) :
    Supported shared tail high :=
  ⟨supported.1, supported.2.1, supported.2.2.1, supported.2.2.2.1, supported.2.2.2.2.1 rfl,
    supported.2.2.2.2.2.1, supported.2.2.2.2.2.2.1⟩

/-- A supported branch meets the PQ guard. -/
theorem SupportedWith.guard {gloas : Bool} {shared : Run config checks g x}
    {tail : Run config checks x y} {high : Nat} (supported : SupportedWith gloas shared tail high) :
    PqGuard shared tail :=
  supported.2.2.2.2.2.2.2.2

/-- The tail of a supported branch does not cross into PQ. -/
theorem SupportedWith.within {gloas : Bool} {shared : Run config checks g x}
    {tail : Run config checks x y} {high : Nat} (supported : SupportedWith gloas shared tail high) :
    PqUncrossed x.fork y.fork :=
  supported.guard.1

/-- A prefix of a supported branch is supported, with the same flag. -/
theorem SupportedWith.prefix {gloas : Bool} {z : ForkedBeaconState preset}
    {shared : Run config checks g x} {pre : Run config checks x z} {post : Run config checks z y}
    {high : Nat} (supported : SupportedWith gloas shared (pre.append post) high) :
    SupportedWith gloas shared pre high := by
  have fork := fork_le_of_chainSteps post.chainSteps
  have order := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps post.chainSteps)
  exact ⟨supported.1, supported.2.1, supported.2.2.1, supported.2.2.2.1,
    fun off => Nat.lt_of_le_of_lt fork (supported.2.2.2.2.1 off),
    order.trans supported.2.2.2.2.2.1, supported.2.2.2.2.2.2.1,
    fun later => (registryGrows_of_chainSteps post.chainSteps).trans
      (supported.2.2.2.2.2.2.2.1 (Nat.le_trans later fork)),
    supported.guard.before pre post⟩

/-- Before Gloas the registry bound of a builder index holds vacuously. -/
theorem registry_small_of_early (early : y.fork < .glamsterdam) :
    .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40 :=
  fun gloas => absurd early (Nat.not_lt_of_le gloas)

def FirstDown (tail : Run config checks x y) (i : Nat) : Prop :=
  ∃ j before after, tail.balancePath[j]? = some before ∧
    tail.balancePath[j + 1]? = some after ∧ effectiveAt after i < effectiveAt before i ∧
    ∀ k u v, k < j → tail.balancePath[k]? = some u →
      tail.balancePath[k + 1]? = some v → effectiveAt u i ≤ effectiveAt v i
/-- A trace from an account keeps the floor, less the penalty of a slash if it holds one.

The penalty is the slash term of the trace at the high-water mark of the slash. -/
theorem FloorTrace.balance_floor_general
    {low base quotient : Nat} {a b : FloorAccount}
    (trace : FloorTrace low base quotient a b) (initial : low ≤ a.balance + a.debt) :
    low ≤ b.balance + b.debt +
      b.slashedHigh.elim 0 (fun h => base / quotient + (h - base)) := by
  induction trace with
  | nil => exact Nat.le_trans initial (Nat.le_add_right _ _)
  | credit prior paid ih =>
    dsimp only at *
    omega
  | debit prior paid ih =>
    dsimp only at *
    omega
  | sweep prior paid ih =>
    dsimp only at *
    omega
  | update prior backed ih => exact ih
  | slash prior unused paid cap ih =>
    rename_i b balance penalty
    dsimp only at *
    rw [unused] at ih
    simp only [Option.elim] at ih ⊢
    omega
theorem FloorTrace.unslashed_balance_floor
    {low base quotient : Nat} {a b : FloorAccount}
    (trace : FloorTrace low base quotient a b)
    (initial : low ≤ a.balance + a.debt) (unslashed : b.slashedHigh = none) :
    low ≤ b.balance + b.debt := by
  simpa [unslashed] using trace.balance_floor_general initial
theorem FloorTrace.unslashed_high_deficit
    {low base quotient : Nat} {a b : FloorAccount}
    (trace : FloorTrace low base quotient a b) (unslashed : b.slashedHigh = none) :
    b.high - b.balance ≤ (a.high - a.balance) + b.debt := by
  induction trace with
  | nil => omega
  | credit prior paid ih =>
    have bound := ih unslashed
    dsimp only at *
    omega
  | debit prior paid ih =>
    have bound := ih unslashed
    dsimp only at *
    omega
  | sweep prior paid ih =>
    dsimp only at *
    omega
  | update prior backed ih =>
    have bound := ih unslashed
    dsimp only at *
    omega
  | slash prior unused paid cap ih => cases unslashed
/-- An unslashed trace bounds the deficit under a covered value by the starting slack and debits. -/
private theorem FloorTrace.replay_deficit_resources
    {x middle : ForkedBeaconState preset} {i old : Nat}
    {prefixEvents events : List (BalanceEvent preset)}
    {low base quotient : Nat} {account : FloorAccount}
    -- A floor trace leads to `account` from the balance and effective balance at `x`.
    (trace : FloorTrace low base quotient
      { balance := actualBalanceAt x i, debt := 0, high := effectiveAt x i, slashedHigh := none }
          account)
    -- It holds no slash mark.
    (clean : account.slashedHigh = none)
    -- Its balance is the balance at `middle`.
    (balance : account.balance = actualBalanceAt middle i)
    -- Its high-water mark covers `old`.
    (effective : old ≤ account.high)
    -- Its debt is the penalty, inactivity and sync debits and partial withdrawals of the events.
    (debt : account.debt =
      ((prefixEvents ++ events).map (floorPenaltyDebit i)).sum +
      ((prefixEvents ++ events).map (floorPartialDebit (UInt64.ofNat i))).sum) :
    -- The deficit of the balance at `middle` under `old` is at most the slack at `x` and two sums.
    old - actualBalanceAt middle i ≤ (effectiveAt x i - actualBalanceAt x i) +
      -- The first sum is the penalty, inactivity and sync debits of the events.
      ((prefixEvents ++ events).map (floorPenaltyDebit i)).sum +
      -- The second sum is the partial withdrawals of the events.
      ((prefixEvents ++ events).map (floorPartialDebit (UInt64.ofNat i))).sum := by
  have bound := FloorTrace.unslashed_high_deficit trace clean
  dsimp only at bound
  rw [balance, debt] at bound
  omega
/-- A slot step extends the floor trace through its events, before the effective-balance update. -/
private theorem floor_slot_before_update {g x m y : ForkedBeaconState preset}
    -- The shared run leads from `g` to `x`, and the run `pre` from `x` to `m`.
    (shared : Run config checks g x) (pre : Run config checks x m)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- A slot, with its upgrades, leads from `m` to `y`.
    (ok : advanceSlotAcross config checks m = .ok y)
    -- From Gloas, the registry at `y` has at most `2 ^ 40` keys.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed m.fork y.fork)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The slot step replays its balance events as `events`.
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events)
    (i : ValidatorIndex) (v u w : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- The key is `u` at `m`.
    (middle : m.state.validators.data[i.toNat]? = some u)
    -- The key is `w` at `y`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- The key is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
    (short : (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat)
    -- The step ends at an epoch of at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The exit epoch of the key at `y` is after `high + 1`.
    (retained : high + 1 < w.exitEpoch.toNat)
    -- The step records no event of the upgrade into Electra.
    (noCrossing : ∀ e ∈ events, e.source ≠ .crossing)
    -- A floor trace leads from an account `a` to an account `b`.
    {low base quotient : Nat} {a b : FloorAccount} (trace : FloorTrace low base quotient a b)
    -- The balance of `b` is the balance at `m`.
    (balance : b.balance = actualBalanceAt m i.toNat)
    -- The slash mark of `b` and the new slashes of the key in `events` count at most one.
    (budget : (if b.slashedHigh.isSome then 1 else 0) +
      events.countP (floorSlash i.toNat) ≤ 1)
    -- The key's largest effective balance at `m` covers the floor and the high-water mark of `b`.
    (capped : max low b.high ≤ (maxEffectiveBalanceAtFork preset m.fork u).toNat) :
    -- The trace extends from `a` to an account `before`.
    ∃ before advanced, FloorTrace low base quotient a before ∧
      -- The slot of `m`, before the upgrades, gives `advanced`.
      advanceSlot config checks m.state = .ok advanced ∧
      -- The balance of `before` is the balance at `advanced`.
      before.balance = actualBalanceAt ⟨m.fork, advanced⟩ i.toNat ∧
      -- Its debt adds the penalty, inactivity and sync debits and partial withdrawals of `events`.
      before.debt = b.debt + (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- Its high-water mark is that of `b`.
      before.high = b.high ∧
      -- Its slash mark counts that of `b` and the new slashes of the key in `events`.
      (if before.slashedHigh.isSome then 1 else 0) =
        (if b.slashedHigh.isSome then 1 else 0) + events.countP (floorSlash i.toNat) := by
  let step := Step.slot ok
  have holds := (run_justified_separated (shared.append pre) genesis).1
  obtain ⟨advanced, advanceOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain ⟨p, first, second, path, split, empty, start, ends, linked,
    _empty', _, _, _, crossed⟩ := step.balanceChain replayed
  have pathEq : step.balancePath = [m, ⟨m.fork, advanced⟩, y] := by
    simp [step, Step.balancePath, advanceOk, Except.toOption]
  have point : p = ⟨m.fork, advanced⟩ := by
    rw [pathEq] at path
    rcases path with ⟨impossible, _⟩ | same
    · simp at impossible
    · simpa using same.symm
  subst p
  have none : second = [] := List.eq_nil_iff_forall_not_mem.mpr (fun e member =>
    noCrossing e (split ▸ List.mem_append_right first member) (crossed pathEq e member))
  subst second
  simp only [List.append_nil] at split
  subst first
  have sites := step.balanceEvents_sites_any_fork within holds caps.compounding replayed
  have slash := slot_delayed_slashing_nondebit pre ok within caps holds delay replayed
    i v u initial middle unslashed short
  obtain ⟨before, folded, nil, finish, debt, kept, used⟩ := FloorTrace.step_events step caps
    small within holds replayed i u w middle final high
    (fun e member => (sites e member).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans endEpoch)
    (fun e member pending => by
      have bound := (sites e member).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pending
      omega) retained noCrossing (List.Sublist.refl events)
    (linked.imp (fun _ _ h => h i.toNat))
    trace (fun e member => balance.trans (start e member i.toNat).symm) budget capped
    (fun e member source c prior balance _ _ => by
      obtain ⟨paid, validators⟩ := slash e member source
      have zero : floorSlash i.toNat e = false := by
        simp only [floorSlash, validators]
        cases found : e.before.state.validators.data[i.toNat]? with
        | none => simp
        | some z => cases z.slashed <;> simp
      exact ⟨{ c with balance := actualBalanceAt e.after i.toNat },
        prior.credit (by omega), rfl, by simp [floorPenaltyDebit, penaltyDebit,
          floorPartialDebit, source], rfl, by simp [zero]⟩)
  have atBefore : before.balance = actualBalanceAt ⟨m.fork, advanced⟩ i.toNat := by
    cases events with
    | nil => exact (nil rfl).trans (balance.trans (empty rfl i.toNat).symm)
    | cons e rest =>
      have found := List.getLast?_eq_some_getLast (l := e :: rest) (by simp)
      exact (finish _ found).trans (ends _ found i.toNat)
  exact ⟨before, advanced, folded, advanceOk, atBefore, debt, kept, used⟩
/-- In a slot step, the deficit under the effective balance stays within the slack and debits. -/
theorem slot_update_deficit_resources {g x m y : ForkedBeaconState preset}
    -- The shared run leads from `g` to `x`, and the run `pre` from `x` to `m`.
    (shared : Run config checks g x) (pre : Run config checks x m)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- A slot, with its upgrades, leads from `m` to `y`.
    (ok : advanceSlotAcross config checks m = .ok y)
    -- From Gloas, the registry at `y` has at most `2 ^ 40` keys.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed m.fork y.fork)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {prefixEvents events : List (BalanceEvent preset)}
    -- The slot step replays its balance events as `events`.
    (replayed : (Step.slot ok).balanceEvents = .ok events)
    (i : ValidatorIndex) (v u w : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- The key is `u` at `m`.
    (located : m.state.validators.data[i.toNat]? = some u)
    -- The key is `w` at `y`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- The key is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- The key is unslashed at `y`.
    (clean : w.slashed = false)
    -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
    (short : (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
        (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat)
    -- The step ends at an epoch of at most `high + 1`.
    (high : Nat) (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The exit epoch of the key at `y` is after `high + 1`.
    (retained : high + 1 < w.exitEpoch.toNat)
    -- The step records no event of the upgrade into Electra.
    (noCrossing : ∀ e ∈ events, e.source ≠ .crossing)
    {low base quotient : Nat} {account : FloorAccount}
    -- A floor trace leads to `account` from the balance and effective balance at `x`.
    (trace : FloorTrace low base quotient
      { balance := actualBalanceAt x i.toNat
        debt := 0
        high := effectiveAt x i.toNat
        slashedHigh := none } account)
    -- Its balance is the balance at `m`.
    (balance : account.balance = actualBalanceAt m i.toNat)
    -- It holds no slash mark.
    (unmarked : account.slashedHigh = none)
    -- Its debt is the penalty, inactivity, sync and partial withdrawal debits of `prefixEvents`.
    (debt : account.debt = (prefixEvents.map (floorPenaltyDebit i.toNat)).sum +
      (prefixEvents.map (floorPartialDebit i)).sum)
    -- The largest effective balance of the key at `m` covers the floor and the high-water mark.
    (capped : max low account.high ≤ (maxEffectiveBalanceAtFork preset m.fork u).toNat)
    -- The high-water mark covers the effective balance at `m`.
    (covered : effectiveAt m i.toNat ≤ account.high)
    {advanced middle : BeaconState preset m.fork}
    -- The slot of `m`, before the upgrades, gives `advanced`.
    (advanceOk : advanceSlot config checks m.state = .ok advanced)
    -- The state `middle` has the balances of `advanced`.
    (middleBalance : advanced.balances = middle.balances) :
    -- The deficit of the balance at `middle` under the effective balance at `m` is bounded.
    effectiveAt m i.toNat - actualBalanceAt ⟨m.fork, middle⟩ i.toNat ≤
      -- The bound starts from the slack of the effective balance over the balance at `x`.
      (effectiveAt x i.toNat - actualBalanceAt x i.toNat) +
        -- It adds the penalty, inactivity and sync debits of both lists of events.
        ((prefixEvents ++ events).map (floorPenaltyDebit i.toNat)).sum +
        -- It adds the partial withdrawals of both lists of events.
        ((prefixEvents ++ events).map (floorPartialDebit i)).sum := by
  have holds := (run_justified_separated (shared.append pre) genesis).1
  have count := floorSlash_step_bound (.slot ok) caps within holds replayed
    i.toNat u w located final
  have zero : events.countP (floorSlash i.toNat) = 0 := by
    simp only [clean, Bool.false_eq_true, ↓reduceIte] at count
    omega
  have budget : (if account.slashedHigh.isSome then 1 else 0) +
      events.countP (floorSlash i.toNat) ≤ 1 := by simp [unmarked, zero]
  obtain ⟨before, actual, folded, actualOk, atBefore, exactDebt, sameHigh, used⟩ :=
    floor_slot_before_update shared pre genesis caps ok small within delay replayed i v u w
      initial located final unslashed short high endEpoch retained noCrossing trace balance
      budget capped
  have same : actual = advanced := Except.ok.inj (actualOk.symm.trans advanceOk)
  subst actual
  have beforeClean : before.slashedHigh = none := by
    simp only [unmarked, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, zero,
      Nat.zero_add] at used
    cases flag : before.slashedHigh with
    | none => rfl
    | some n => simp [flag] at used
  have atMiddle : before.balance = actualBalanceAt ⟨m.fork, middle⟩ i.toNat := by
    simpa only [actualBalanceAt, middleBalance] using atBefore
  have totalDebt : before.debt =
      ((prefixEvents ++ events).map (floorPenaltyDebit i.toNat)).sum +
      ((prefixEvents ++ events).map (floorPartialDebit (UInt64.ofNat i.toNat))).sum := by
    simp only [UInt64.ofNat_toNat, List.map_append, List.sum_append]
    omega
  have bound := FloorTrace.replay_deficit_resources folded beforeClean atMiddle
    (covered.trans (Nat.le_of_eq sameHigh.symm)) totalDebt
  simpa only [UInt64.ofNat_toNat] using bound
/-- A key whose balance and debt keep a floor loses less than its slack, debt and an increment. -/
private theorem effective_loss_le_of_routed_floor
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The increment of effective balance is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The key is `v` at `x`.
    (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The key has an assigned activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (debt : Nat)
    -- At each state on the balance path, the balance plus `debt` stays at or above a lower bound.
    (floor : ∀ p ∈ tail.balancePath,
      -- That bound is the smaller of the key's effective balance and balance at `x`.
      min (effectiveAt x i) (actualBalanceAt x i) ≤ actualBalanceAt p i + debt) :
    -- The effective balance at `x` is at most the one at `y` plus its slack at `x` and `debt`.
    effectiveAt x i ≤ effectiveAt y i + (effectiveAt x i - actualBalanceAt x i) + debt +
      -- The rounding to an increment adds at most one increment less one Gwei.
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) := by
  let amount := min (effectiveAt x i) (actualBalanceAt x i) - debt
  let rounded := amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have amount_le : amount ≤ v.effectiveBalance.toNat := by
    have effective : effectiveAt x i = v.effectiveBalance.toNat := by simp [effectiveAt, found]
    dsimp [amount]
    omega
  have rounded_le : rounded ≤ amount := Nat.sub_le _ _
  have small : rounded < 2 ^ 64 := lt_of_le_of_lt (rounded_le.trans amount_le)
    v.effectiveBalance.toNat_lt
  let reference : Gwei := rounded.toUInt64
  have value : reference.toNat = rounded := by
    dsimp [reference]
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  have capped := shared.effectiveBalance_capped genesis caps v
    (Array.mem_of_getElem? found)
  have bound := tail.effectiveAt_ge_of_balanceFloor caps i v found activated reference
    (by
      rw [value]
      dsimp [rounded]
      have division := Nat.mod_add_div amount preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      have equal : amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT.toNat =
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
            (amount / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by omega
      rw [equal, Nat.mul_mod_right])
    (fun p member => by
      have funded := floor p member
      rw [value]
      dsimp [rounded, amount]
      omega)
    (by rw [value]; dsimp [rounded, amount]; omega)
    (UInt64.le_iff_toNat_le.mpr (by
      have cap := UInt64.le_iff_toNat_le.mp capped
      rw [value]
      omega))
  have remainder := Nat.mod_lt amount increment
  rw [value] at bound
  dsimp [rounded, amount] at *
  omega
theorem balanceEvents_eq_of_endpoint_le
    (tail : Run config checks x y)
    (one : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (two : (getCurrentEpoch y.state).toNat ≤ localHigh + 1) :
    tail.balanceEvents high = tail.balanceEvents localHigh := by
  induction tail with
  | nil => rfl
  | @snoc m n pre step ih =>
    have order := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have first := order.trans one
    have second := order.trans two
    simp only [Run.balanceEvents, ih first second, first, second, ↓reduceIte]
/-- For a key active at the end, the replay one epoch before the end agrees, and it exits later. -/
theorem retained_local_replay
    {i : Nat} (tail : Run config checks x y) (caps : CapOrder preset)
    -- The branch ends after epoch 0.
    (positive : 0 < (getCurrentEpoch y.state).toNat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The branch replays its balance events as `events`, at the horizon `high`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The key `i` is `w` at `y`.
    (w : Validator) (final : y.state.validators.data[i]? = some w)
    -- Its exit epoch is after the epoch of `y`.
    (active : (getCurrentEpoch y.state).toNat < w.exitEpoch.toNat) :
    -- With the horizon one epoch before the end, the branch replays the same events.
    tail.balanceEvents ((getCurrentEpoch y.state).toNat - 1) = .ok events ∧
      -- Take any state `m` with a run to `y`, where the key is `v`.
      ∀ {m : ForkedBeaconState preset} (_rest : Run config checks m y) (v : Validator),
        m.state.validators.data[i]? = some v →
        -- The exit epoch of `v` is after that horizon plus one.
        (getCurrentEpoch y.state).toNat - 1 + 1 < v.exitEpoch.toNat := by
  constructor
  · rw [← balanceEvents_eq_of_endpoint_le tail endpoint (by omega)]
    exact replayed
  · intro m rest v found
    have cutoff := prefix_exit_gt_of_endpoint rest caps v w found final active
    omega
/-- Up to a selected stop, the replay at the stop's epoch agrees, and the key exits later. -/
private theorem Stop.selected_local_replay
    -- The stop of the key on the branch is the state before the step that charges its exit.
    {tail : Run config checks x y} (stop : Stop tail i)
    -- The stop selects the charge `c`.
    (chosen : stop.charge = some c) (caps : CapOrder preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The stop is at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch stop.state.state).toNat ≤ high + 1)
    -- The run up to the stop replays its balance events as `events`, at the horizon `high`.
    (replayed : stop.pre.balanceEvents high = .ok events) :
    -- With the epoch of the stop as the horizon, the run up to the stop replays the same events.
    stop.pre.balanceEvents (getCurrentEpoch stop.state.state).toNat = .ok events ∧
      -- Take any state `m` with a run to the stop, where the key is `v`.
      ∀ {m : ForkedBeaconState preset} (_rest : Run config checks m stop.state)
        (v : Validator), m.state.validators.data[i]? = some v →
        -- The exit epoch of `v` is after the epoch of the stop plus one.
        (getCurrentEpoch stop.state.state).toNat + 1 < v.exitEpoch.toNat := by
  constructor
  · rw [← balanceEvents_eq_of_endpoint_le stop.pre endpoint (by omega)]
    exact replayed
  · intro m rest v found
    exact stop.selected_prefix_exit_gt chosen rest caps v found
      (getCurrentEpoch_succ_lt_farFuture twoSlots stop.state.state)
/-- The effective balance of a key reached from genesis is at most its largest. -/
theorem effectiveAt_le_withdrawalMax (shared : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    {i : Nat} {v : Validator}
    (initial : x.state.validators.data[i]? = some v) :
    effectiveAt x i ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat := by
  have cap := shared.effectiveBalance_capped genesis caps v
    (Array.mem_of_getElem? initial)
  simpa [effectiveAt, initial] using UInt64.le_iff_toNat_le.mp cap

/-- A step that crosses no epoch keeps the closed form and the bound on the effective balance. -/
private theorem potential_stay (ρn ρd k d e u g cap EB Pm Pn : ℕ) (gcap : g ≤ cap)
    (ebcap : EB ≤ cap) (eb : EB ≤ Pm + d + e)
    (ih : (ρd - ρn * k) * (g + d) ≤ ρd * (Pm + d) + u) (floor : min Pm cap ≤ Pn) :
    (ρd - ρn * k) * (g + d) ≤ ρd * (Pn + d) + u ∧ EB ≤ Pn + d + e := by
  by_cases kept : Pm ≤ Pn
  · refine ⟨le_trans ih (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _), by omega⟩
  · have capped : cap ≤ Pn := by omega
    refine ⟨?_, by omega⟩
    calc (ρd - ρn * k) * (g + d) ≤ ρd * (g + d) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ ρd * (Pn + d) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ ρd * (Pn + d) + u := Nat.le_add_right _ _

/-- A step that crosses an epoch loses at most its pass penalty.

The effective balance bounds the pass penalty. -/
private theorem potential_cross (ρn ρd k d e u t g cap EB Pm Pn pen : ℕ) (gcap : g ≤ cap)
    (ebcap : EB ≤ cap) (eb : EB ≤ Pm + d + e)
    (ih : (ρd - ρn * k) * (g + d) ≤ ρd * (Pm + d) + u) (floor : min Pm cap ≤ Pn + pen)
    (rate : ρd * pen ≤ ρn * EB) (carry : ρd * (ρn * e) + (ρd - ρn) * u ≤ ρd * t) :
    (ρd - ρn * (k + 1)) * (g + d) ≤ ρd * (Pn + d) + t := by
  by_cases big : ρd ≤ ρn * (k + 1)
  · rw [Nat.sub_eq_zero_of_le big]
    simp
  have small : ρn * (k + 1) < ρd := Nat.lt_of_not_ge big
  have rho : ρn ≤ ρd := Nat.le_trans (Nat.le_mul_of_pos_right ρn (Nat.succ_pos k)) small.le
  have hpos : 0 < ρd := by omega
  by_cases kept : Pm ≤ Pn + pen
  · have first : (ρd - ρn) * (Pm + d) ≤ ρd * (Pn + d) + ρn * e := by
      have h2 : (ρd - ρn) * (Pm + d) + ρn * (Pm + d) = ρd * (Pm + d) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel rho]
      have h3 : ρd * pen ≤ ρn * (Pm + d) + ρn * e := by
        calc ρd * pen ≤ ρn * EB := rate
          _ ≤ ρn * (Pm + d + e) := Nat.mul_le_mul_left _ eb
          _ = ρn * (Pm + d) + ρn * e := by ring
      have h4 : ρd * (Pm + d) ≤ ρd * (Pn + d) + ρd * pen := by
        calc ρd * (Pm + d) ≤ ρd * (Pn + pen + d) := Nat.mul_le_mul_left _ (by omega)
          _ = ρd * (Pn + d) + ρd * pen := by ring
      omega
    have second : (ρd - ρn) * ((ρd - ρn * k) * (g + d)) ≤
        (ρd - ρn) * (ρd * (Pm + d) + u) := Nat.mul_le_mul_left _ ih
    have split : ρn * (k + 1) = ρn * k + ρn := by ring
    obtain ⟨a, ha⟩ : ∃ a, ρd = ρn * k + a := ⟨ρd - ρn * k, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, ρd = ρn * (k + 1) + b := ⟨ρd - ρn * (k + 1), by omega⟩
    have e1 : ρd - ρn * k = a := by omega
    have e2 : ρd - ρn * (k + 1) = b := by omega
    obtain ⟨c, hc⟩ : ∃ c, ρd = ρn + c := ⟨ρd - ρn, by omega⟩
    have e4 : ρd - ρn = c := by omega
    have hab : b + ρn = a := by omega
    rw [e1] at second
    rw [e4] at first second carry
    have hbc : b ≤ c := by omega
    have : ρd * b ≤ c * a := by
      calc ρd * b = ρn * b + c * b := by rw [hc]; ring
        _ ≤ ρn * c + c * b := Nat.add_le_add_right (Nat.mul_le_mul_left _ hbc) _
        _ = c * a := by rw [← hab]; ring
    have third : ρd * ((ρd - ρn * (k + 1)) * (g + d)) ≤ ρd * (ρd * (Pn + d) + t) := by
      rw [e2]
      calc ρd * (b * (g + d)) = (ρd * b) * (g + d) := by ring
        _ ≤ (c * a) * (g + d) := Nat.mul_le_mul_right _ this
        _ = c * (a * (g + d)) := by ring
        _ ≤ c * (ρd * (Pm + d) + u) := second
        _ = ρd * (c * (Pm + d)) + c * u := by ring
        _ ≤ ρd * (ρd * (Pn + d) + ρn * e) + c * u :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ first) _
        _ = ρd * (ρd * (Pn + d)) + (ρd * (ρn * e) + c * u) := by ring
        _ ≤ ρd * (ρd * (Pn + d)) + ρd * t := Nat.add_le_add_left carry _
        _ = ρd * (ρd * (Pn + d) + t) := by ring
    exact Nat.le_of_mul_le_mul_left third hpos
  · have capLe : cap ≤ Pn + pen := by omega
    have h3 : ρd * pen ≤ ρn * cap := le_trans rate (Nat.mul_le_mul_left _ ebcap)
    have h4 : (ρd - ρn) * (cap + d) ≤ ρd * (Pn + d) := by
      have h2 : (ρd - ρn) * (cap + d) + ρn * (cap + d) = ρd * (cap + d) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel rho]
      have h5 : ρd * (cap + d) ≤ ρd * (Pn + d) + ρd * pen := by
        calc ρd * (cap + d) ≤ ρd * (Pn + pen + d) := Nat.mul_le_mul_left _ (by omega)
          _ = ρd * (Pn + d) + ρd * pen := by ring
      have h6 : ρn * cap ≤ ρn * (cap + d) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      omega
    calc (ρd - ρn * (k + 1)) * (g + d) ≤ (ρd - ρn) * (g + d) :=
          Nat.mul_le_mul_right _
            (Nat.sub_le_sub_left (Nat.le_mul_of_pos_right ρn (Nat.succ_pos k)) _)
      _ ≤ (ρd - ρn) * (cap + d) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ ρd * (Pn + d) := h4
      _ ≤ ρd * (Pn + d) + t := Nat.le_add_right _ _

/-- A slash step turns the closed form into the one over the slash.

The penalty is at most the stale effective balance over the quotient.

The effective balance stays stale until the next epoch update.

The stale balance is bounded by the balance and the quotient. -/
private theorem potential_slash (ρn ρd M k c e d g cap EB Pm Pn : ℕ) (gcap : g ≤ cap)
    (ebcap : EB ≤ cap) (eb : EB ≤ Pm + d + e)
    (ih : (ρd - ρn * k) * (g + d) ≤ ρd * (Pm + d) + c) (floor : min Pm cap ≤ Pn + EB / M) :
    (M - 1) * ((ρd - ρn * k) * (g + d)) ≤ M * (ρd * (Pn + d) + c) + ρd * (d + e) ∧
      (M - 1) * EB ≤ M * (Pn + d + e) := by
  have bound : (ρd - ρn * k) * (g + d) ≤ ρd * (cap + d) :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_left _ (by omega))
  generalize (ρd - ρn * k) * (g + d) = X at ih bound ⊢
  obtain ⟨m, rfl⟩ | rfl : (∃ m, M = m + 1) ∨ M = 0 := by
    cases M with
    | zero => exact .inr rfl
    | succ m => exact .inl ⟨m, rfl⟩
  · have hq : (m + 1) * (EB / (m + 1)) ≤ EB := Nat.mul_div_le _ _
    generalize EB / (m + 1) = q at floor hq
    simp only [Nat.add_sub_cancel]
    have X1 := Nat.mul_le_mul_left m ih
    have X2 := Nat.mul_le_mul_left m bound
    have X3 := Nat.mul_le_mul_left m eb
    by_cases kept : Pm ≤ cap
    · have h2 := Nat.mul_le_mul_left (m + 1) (show Pm ≤ Pn + q by omega)
      have h4 : m * Pm ≤ (m + 1) * Pn + d + e := by ring_nf at h2 hq eb ⊢; omega
      have h3 := Nat.mul_le_mul_left ρd h4
      constructor <;> ring_nf at X1 X3 h4 h3 ⊢ <;> omega
    · have h2 := Nat.mul_le_mul_left (m + 1) (show cap ≤ Pn + q by omega)
      have h4 : m * cap ≤ (m + 1) * Pn := by ring_nf at h2 hq ⊢; omega
      have h3 := Nat.mul_le_mul_left ρd h4
      have h5 := Nat.mul_le_mul_left m ebcap
      constructor <;> ring_nf at X2 h4 h3 h5 ⊢ <;> omega
  · simp

/-- The closed form of the potential after a slash.

It loses a share `1 / M` of the potential, and the effective balance is stale or updated. -/
private def SlashedPotential (ρn ρd s M k g d P EB : ℕ) : Prop :=
  -- While it is stale, a pass can lose the rate times a stale balance.
  --
  -- That balance is at most `M / (M - 1)` times the potential.
  --
  -- So the form charges the epochs without the spare pass.
  ((M - 1) * ((ρd - ρn * k) * (g + d)) ≤
      M * (ρd * (P + d) + if k = 0 then 0 else ρn * s) + ρd * (d + s) ∧
    (M - 1) * EB ≤ M * (P + d + if k = 0 then s else 0)) ∨
  -- After the update the form charges one spare pass, as the stale pass already took it.
  (0 < k ∧ (M - 1) * ((ρd - ρn * (k + 1)) * (g + d)) ≤
      M * (ρd * (P + d) + ρn * s) + ρd * (d + s) ∧ EB ≤ P + d)

/-- A step that crosses no epoch keeps the closed form after a slash. -/
private theorem slashed_stay (ρn ρd s M k d g cap EB Pm Pn : ℕ) (gcap : g ≤ cap)
    (ebcap : EB ≤ cap) (ih : SlashedPotential ρn ρd s M k g d Pm EB)
    (floor : min Pm cap ≤ Pn) : SlashedPotential ρn ρd s M k g d Pn EB := by
  by_cases kept : Pm ≤ Pn
  · rcases ih with ⟨a, b⟩ | ⟨pos, a, b⟩
    · exact .inl ⟨a.trans (by gcongr), b.trans (by gcongr)⟩
    · exact .inr ⟨pos, a.trans (by gcongr), b.trans (by omega)⟩
  · have capped : cap ≤ Pn := by omega
    have pair : ∀ X c f : ℕ, X ≤ ρd → (M - 1) * (X * (g + d)) ≤
        M * (ρd * (Pn + d) + c) + f := fun X c f hX => by
      calc (M - 1) * (X * (g + d)) ≤ M * (ρd * (Pn + d)) := by gcongr <;> omega
        _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    unfold SlashedPotential
    rcases ih with ⟨_, _⟩ | ⟨pos, _, _⟩
    · exact .inl ⟨pair _ _ _ (Nat.sub_le _ _), (Nat.mul_le_mul_left _ ebcap).trans
        ((Nat.mul_le_mul_left _ capped).trans (by gcongr <;> omega))⟩
    · exact .inr ⟨pos, pair _ _ _ (Nat.sub_le _ _), by omega⟩

/-- A step that crosses an epoch loses at most its pass penalty after a slash.

A stale effective balance bounds the pass penalty by twice the potential.

So one spare pass is charged.

The updated effective balance is bounded by the balance. -/
private theorem slashed_cross (ρn ρd s M k d g cap EB Pm Pn pen EB' : ℕ) (hM : 2 ≤ M)
    (gcap : g ≤ cap) (ebcap : EB ≤ cap) (ih : SlashedPotential ρn ρd s M k g d Pm EB)
    (floor : min Pm cap ≤ Pn + pen) (rate : ρd * pen ≤ ρn * EB) (fresh : EB' ≤ Pn + d) :
    SlashedPotential ρn ρd s M (k + 1) g d Pn EB' := by
  refine .inr ⟨Nat.succ_pos k, ?_, fresh⟩
  by_cases big : ρd ≤ ρn * (k + 1 + 1)
  · rw [Nat.sub_eq_zero_of_le big]
    simp
  have hsplit : ρn * (k + 1 + 1) = ρn * k + 2 * ρn := by ring
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have m1 : 1 ≤ m := by omega
  obtain ⟨b, hb⟩ : ∃ b, ρd = ρn * k + 2 * ρn + b := ⟨ρd - ρn * k - 2 * ρn, by omega⟩
  obtain ⟨c1, hc1⟩ : ∃ c, ρd = c + ρn := ⟨ρd - ρn, by omega⟩
  obtain ⟨c2, hc2⟩ : ∃ c, ρd = c + 2 * ρn := ⟨ρd - 2 * ρn, by omega⟩
  have bc1 : b ≤ c1 := by omega
  have bc2 : b ≤ c2 := by omega
  have bpos : 0 < ρd := by omega
  have e0 : ρd - ρn * (k + 1 + 1) = b := by omega
  have e1 : ρd - ρn * k = b + 2 * ρn := by omega
  have e2 : ρd - ρn * (k + 1) = b + ρn := by rw [Nat.mul_succ]; omega
  rw [e0]
  unfold SlashedPotential at ih
  simp only [e1, e2, Nat.add_sub_cancel] at ih ⊢
  clear hsplit hb big e0 e1 e2
  by_cases kept : Pm ≤ Pn + pen
  · generalize g + d = G at ih ⊢
    have hk := Nat.mul_le_mul_left ρd (show Pm + d ≤ Pn + d + pen by omega)
    have lift : ∀ c a : ℕ, ρd * b ≤ c * a → ∀ T, m * (a * G) ≤ T →
        ρd * (m * (b * G)) ≤ c * T := fun c a ra T hT =>
      calc ρd * (m * (b * G)) = m * (ρd * b) * G := by ring
        _ ≤ m * (c * a) * G := by gcongr
        _ = c * (m * (a * G)) := by ring
        _ ≤ c * T := Nat.mul_le_mul_left _ hT
    rcases ih with ⟨a0, ebm⟩ | ⟨-, a1, ebm⟩
    · have rho2 : ρd * b ≤ c2 * (b + 2 * ρn) := by
        have : ρd * b = c2 * b + 2 * (ρn * b) := by rw [hc2]; ring
        have : c2 * (b + 2 * ρn) = c2 * b + 2 * (ρn * c2) := by ring
        have := Nat.mul_le_mul_left ρn bc2
        omega
      have hx : ∀ X, ρd * X = c2 * X + 2 * (ρn * X) := fun X => by rw [hc2]; ring
      have stale : ∀ c e : ℕ,
          m * ((b + 2 * ρn) * G) ≤ (m + 1) * (ρd * (Pm + d) + c) + ρd * (d + s) →
          m * EB ≤ (m + 1) * (Pm + d + e) →
          ρd * (ρn * ((m + 1) * ((m + 1) * e))) + m * (c2 * ((m + 1) * c + ρd * (d + s))) ≤
            m * (ρd * ((m + 1) * (ρn * s) + ρd * (d + s))) →
          m * (b * G) ≤ (m + 1) * (ρd * (Pn + d) + ρn * s) + ρd * (d + s) := by
        intro c e a0 ebm carry
        have L := lift c2 (b + 2 * ρn) rho2 _ a0
        have P2 : m * (c2 * (Pm + d)) ≤ m * (ρd * (Pn + d)) + ρn * ((m + 1) * e) := by
          have A1 := Nat.mul_le_mul_left m rate
          have A2 := Nat.mul_le_mul_left ρn ebm
          have A3 := Nat.mul_le_mul_left m hk
          have A4 := Nat.mul_le_mul_left (ρn * (Pm + d)) (show m + 1 ≤ 2 * m by omega)
          have A5 := hx (m * (Pm + d))
          ring_nf at A1 A2 A3 A4 A5 ⊢
          omega
        have P3 := Nat.mul_le_mul_left (ρd * (m + 1)) P2
        refine Nat.le_of_mul_le_mul_left (c := m * ρd) ?_ (Nat.mul_pos (by omega) bpos)
        calc m * ρd * (m * (b * G)) = m * (ρd * (m * (b * G))) := by ring
          _ ≤ m * (c2 * ((m + 1) * (ρd * (Pm + d) + c) + ρd * (d + s))) := Nat.mul_le_mul_left m L
          _ = ρd * (m + 1) * (m * (c2 * (Pm + d))) + m * (c2 * ((m + 1) * c + ρd * (d + s))) := by
            ring
          _ ≤ ρd * (m + 1) * (m * (ρd * (Pn + d)) + ρn * ((m + 1) * e)) +
              m * (c2 * ((m + 1) * c + ρd * (d + s))) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ P2) _
          _ = ρd * (m + 1) * (m * (ρd * (Pn + d))) + (ρd * (ρn * ((m + 1) * ((m + 1) * e))) +
              m * (c2 * ((m + 1) * c + ρd * (d + s)))) := by ring
          _ ≤ ρd * (m + 1) * (m * (ρd * (Pn + d))) +
              m * (ρd * ((m + 1) * (ρn * s) + ρd * (d + s))) := Nat.add_le_add_left carry _
          _ = m * ρd * ((m + 1) * (ρd * (Pn + d) + ρn * s) + ρd * (d + s)) := by ring
      by_cases first : k = 0
      · refine stale 0 s (by simpa [first] using a0) (by simpa [first] using ebm) ?_
        have hc : (m + 1) * s ≤ 2 * (m * (d + s)) := by
          have := Nat.mul_le_mul_right s (show m + 1 ≤ 2 * m by omega)
          have := Nat.mul_le_mul_left m (show s ≤ d + s by omega)
          ring_nf at *
          omega
        have B := Nat.mul_le_mul_left (ρd * ρn) hc
        have A5 := hx (m * (ρd * (d + s)))
        ring_nf at B A5 ⊢
        omega
      · refine stale (ρn * s) 0 (by simpa [first] using a0) (by simpa [first] using ebm) ?_
        have : c2 ≤ ρd := by omega
        have := Nat.mul_le_mul_right ((m + 1) * (ρn * s) + ρd * (d + s)) this
        have := Nat.mul_le_mul_left m this
        ring_nf at *
        omega
    · have first : c1 * (Pm + d) ≤ ρd * (Pn + d) := by
        have q1 := Nat.mul_le_mul_left ρn ebm
        have : ρd * (Pm + d) = c1 * (Pm + d) + ρn * (Pm + d) := by rw [hc1]; ring
        have : ρd * (Pn + d + pen) = ρd * (Pn + d) + ρd * pen := by ring
        omega
      have step := lift c1 (b + ρn) (by
        have : ρd * b = c1 * b + ρn * b := by rw [hc1]; ring
        have : c1 * (b + ρn) = c1 * b + ρn * c1 := by ring
        have := Nat.mul_le_mul_left ρn bc1
        omega) _ a1
      have f1 := Nat.mul_le_mul_left ((m + 1) * ρd) first
      have f2 : c1 * ((m + 1) * (ρn * s) + ρd * (d + s)) ≤
          ρd * ((m + 1) * (ρn * s) + ρd * (d + s)) :=
        Nat.mul_le_mul_right _ (by omega)
      refine Nat.le_of_mul_le_mul_left (step.trans ?_) bpos
      ring_nf at f1 f2 ⊢
      omega
  · have capped : cap ≤ Pn + pen := by omega
    have h3 : ρd * pen ≤ ρn * cap := rate.trans (Nat.mul_le_mul_left _ ebcap)
    have h5 := Nat.mul_le_mul_left ρd (show cap + d ≤ Pn + pen + d by omega)
    have h6 : ρn * cap ≤ ρn * (cap + d) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have h4 : c1 * (cap + d) ≤ ρd * (Pn + d) := by
      have : ρd * (cap + d) = c1 * (cap + d) + ρn * (cap + d) := by rw [hc1]; ring
      have : ρd * (Pn + pen + d) = ρd * (Pn + d) + ρd * pen := by ring
      omega
    have h7 : m * (b * (g + d)) ≤ m * (ρd * (Pn + d)) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul bc1 (by omega)).trans h4)
    refine h7.trans ?_
    ring_nf
    omega

/-- A step that crosses an epoch is a slot step. -/
theorem slot_of_crossing {m n : ForkedBeaconState preset} (step : Step config checks m n)
    (crossing : (getCurrentEpoch m.state).toNat < (getCurrentEpoch n.state).toNat) :
    advanceSlotAcross config checks m = .ok n :=
  let ⟨ok, _⟩ := step.eq_slot_of_crossing (UInt64.lt_iff_toNat_lt.mpr crossing)
  ok

/-- Events with no penalty or inactivity source debit no key as a penalty. -/
theorem penaltyDebit_sum_zero_of_free {events : List (BalanceEvent preset)}
    (free : PenaltyFree events) (i : ℕ) : (events.map (penaltyDebit i)).sum = 0 := by
  apply List.sum_eq_zero
  intro d member
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp member
  have := free e mem
  simp [penaltyDebit, this.1, this.2]

/-- The debits of a key in a list of events that are no pass penalties: sync and partials. -/
private def nonPassDebt (i : ValidatorIndex) (events : List (BalanceEvent preset)) : ℕ :=
  (events.map (floorPenaltyDebit i.toNat)).sum + (events.map (floorPartialDebit i)).sum -
    (events.map (penaltyDebit i.toNat)).sum

/-- A pass penalty is part of the gross penalty debit of the same event. -/
private theorem penaltyDebit_le_floor (i : ℕ) (events : List (BalanceEvent preset)) :
    (events.map (penaltyDebit i)).sum ≤ (events.map (floorPenaltyDebit i)).sum :=
  List.sum_le_sum fun e _ => by unfold floorPenaltyDebit; omega

/-- The balance plus non-pass debits bounds the effective balance up to the band and initial slack.

A key unslashed at the start has a closed floor for either final slashing status.

The bound applies if the run starts from Fulu or stays on one fork. -/
private def PotentialFloor {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (i : ValidatorIndex) (v : Validator) (events : List (BalanceEvent preset)) (M : ℕ) : Prop :=
  ∀ ρn ρd slack : ℕ,
    -- This bound applies on a fixed fork or to a run starting from Fulu.
    (.fusaka ≤ x.fork ∨ y.fork ≤ x.fork) →
    preset.IncrementWithinUpwardBand → v.slashed = false →
    effectiveAt x i.toNat ≤ actualBalanceAt x i.toNat + (preset.downwardBand + slack) →
    -- The rate bounds a pass penalty by a fraction of the effective balance.
    (∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ evs, step.balanceEvents = .ok evs →
        (evs.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt m i.toNat / ρd) →
    ∀ w, y.state.validators.data[i.toNat]? = some w →
      (w.slashed = false →
        -- The slack of the effective balance at the start is charged once, at the first epoch.
        effectiveAt y i.toNat ≤ actualBalanceAt y i.toNat + nonPassDebt i events +
          (preset.downwardBand + if (getCurrentEpoch y.state).toNat -
            (getCurrentEpoch x.state).toNat = 0 then slack else 0) ∧
        -- Its closed form loses at most the pass rate for each epoch.
        --
        -- It vanishes if that loss reaches one.
        (ρd - ρn * ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat)) *
            (min (actualBalanceAt x i.toNat) (maxEffectiveBalanceAtFork preset x.fork v).toNat +
              preset.downwardBand) ≤
          ρd * (actualBalanceAt y i.toNat + nonPassDebt i events + preset.downwardBand) +
            if (getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat = 0 then 0
            else ρn * slack) ∧
      -- If it is slashed at the end, the closed form is the one after a slash.
      --
      -- That form uses the quotient `M`.
      (w.slashed = true → 2 ≤ M →
        SlashedPotential ρn ρd slack M
          ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat)
          (min (actualBalanceAt x i.toNat) (maxEffectiveBalanceAtFork preset x.fork v).toNat)
          preset.downwardBand (actualBalanceAt y i.toNat + nonPassDebt i events)
          (effectiveAt y i.toNat))

/-- A slot step that crosses an epoch ends within the bands of hysteresis.

It holds on one fork, or from Electra through any later upgrade before PQ.

It assumes a positive increment within the upward band. -/
theorem hysteresis_of_crossing_slot_from_electra {m n : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks m = .ok n) (within : PqUncrossed m.fork n.fork)
    (bands : preset.IncrementWithinUpwardBand)
    (stable : n.fork ≤ m.fork ∨ .pectra ≤ m.fork)
    (crossing : (getCurrentEpoch m.state).toNat < (getCurrentEpoch n.state).toNat) :
    Hysteresis n.state := by
  -- This generalizes the shared crossing-slot lemma of the effective balances.
  --
  -- That lemma ends before Gloas; it could take this premise and this proof.
  obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
  have boundary := nextSlot_boundary_of_crossing (advanceSlotAcross_cases ok).1
    (by simpa only [getCurrentEpoch_toNat] using crossing)
  have slot : n.state.slot = next.slot := processUpgrades_slot upgraded
  have banded := hysteresis_of_advanceSlot bands advanced (slot ▸ boundary)
  rcases stable with fixed | electra
  · obtain rfl := processUpgrades_eq_of_fork_le upgraded fixed
    exact banded
  · have target : Fork.pectra ≤ n.fork := Nat.le_trans electra
      (processUpgrades_fork_le (forked := ⟨m.fork, next⟩) upgraded)
    obtain ⟨validators, balances, -⟩ :=
      processUpgrades_retained_data (s := ⟨m.fork, next⟩) electra within upgraded target
    exact banded.of_data validators balances fun _ => by
      simp only [maxEffectiveBalanceAtFork, target, electra, ↓reduceIte]

/-- The trace accounts for the branch debits and bounds its high-water and slash marks. -/
private theorem FloorTrace.run_of_le_cap_with_potential
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas, the registry at `y` has at most `2 ^ 40` keys, and `high` is the horizon.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed x.fork y.fork) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (i : ValidatorIndex) (v : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- The key has an assigned activation, or the run starts from Electra or stays on one fork.
    (route : (v.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .pectra ≤ x.fork) ∨
      y.fork ≤ x.fork)
    -- The floor is at most the key's largest effective balance at the start.
    (low base quotient : Nat) (low_le : low ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat)
    -- The slash term of the floor trace has a positive quotient.
    (positive : 0 < quotient)
    -- Each step of the branch, from `m` to `n`, meets guards on the key `w` after it.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[i.toNat]? = some w →
      -- The exit epoch after the step, or the withdrawable epoch before it, is after `high + 1`.
      (high + 1 < w.exitEpoch.toNat ∨
        ∀ u, m.state.validators.data[i.toNat]? = some u → high + 1 < u.withdrawableEpoch.toNat) ∧
      -- If the key is unslashed at `x`, the step starts before the penalty of a later slash is due.
      ((v.slashed = false → (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) ∧
        -- If it is slashed at `x`, its delayed penalty falls due after the step starts.
        (v.slashed = true → (getCurrentEpoch m.state).toNat +
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < v.withdrawableEpoch.toNat)) ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing)
    -- The branch replays its balance events as `events`, at the horizon `high`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- A floor trace leads to `last` from the balance and effective balance at `x`, with no debt.
    ∃ last, FloorTrace low base quotient
        { balance := actualBalanceAt x i.toNat
          debt := 0
          high := effectiveAt x i.toNat
          slashedHigh := none } last ∧
      -- Its balance is the balance at `y`.
      last.balance = actualBalanceAt y i.toNat ∧
      -- Its debt is the penalty, inactivity and sync debits and partial withdrawals of `events`.
      last.debt = (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- Its high-water mark covers the effective balance at `y`.
      effectiveAt y i.toNat ≤ last.high ∧
      -- The key is `w` at `y`.
      ∃ w, y.state.validators.data[i.toNat]? = some w ∧
        -- Its largest effective balance at `y` covers the floor and the high-water mark.
        max low last.high ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat ∧
        -- The trace is marked slashed only if the key ends the branch slashed.
        (if last.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) ∧
        -- Each state `p` on the balance path has a trace to an account `c`.
        (∀ p ∈ tail.balancePath, ∃ c, FloorTrace low base quotient
            { balance := actualBalanceAt x i.toNat
              debt := 0
              high := effectiveAt x i.toNat
              slashedHigh := none } c ∧
          -- Its balance is the balance at `p`, and its debt is at most that of `last`.
          c.balance = actualBalanceAt p i.toNat ∧ c.debt ≤ last.debt ∧
          -- It is marked slashed only if the key ends the branch slashed.
          (if c.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0)) ∧
        -- Take a bound on the effective balance at `x`.
        (∀ bound, effectiveAt x i.toNat ≤ bound →
          -- Suppose it also bounds the effective balance at the start of each step.
          (∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
            (step : Step config checks m n) (post : Run config checks n y),
            (pre.snoc step).append post = tail → effectiveAt m i.toNat ≤ bound) →
          -- The high-water mark is at most the larger of the bound and `y`'s effective balance.
          last.high ≤ max bound (effectiveAt y i.toNat) ∧
            -- Any slash mark is at most the bound.
            ∀ h, last.slashedHigh = some h → h ≤ bound) ∧
        -- A key slashed at `x` leaves no slash mark on the trace.
        (v.slashed = true → last.slashedHigh = none) ∧
        -- The balance and the non-pass debits bound the effective balance, up to band and slack.
        PotentialFloor tail i v events quotient := by
  have assignedStart : v.slashed = true → v.exitEpoch ≠ FAR_FUTURE_EPOCH := fun slashed =>
    run_slashed_exit_assigned shared genesis caps delay i.toNat v initial slashed
  induction tail generalizing events with
  | nil =>
    have empty : events = [] := Except.ok.inj replayed.symm
    subst events
    have cap := shared.effectiveBalance_capped genesis caps
      v (Array.mem_of_getElem? initial)
    have capped : max low (effectiveAt x i.toNat) ≤
        (maxEffectiveBalanceAtFork preset x.fork v).toNat := by
      have atStart : effectiveAt x i.toNat = v.effectiveBalance.toNat := by
        simp [effectiveAt, initial]
      have numeric := UInt64.le_iff_toNat_le.mp cap
      omega
    refine ⟨⟨actualBalanceAt x i.toNat, 0, effectiveAt x i.toNat, none⟩,
      .nil, rfl, by simp, le_rfl, v, initial, capped, by simp, ?_,
      fun bound atStart _ => ⟨atStart.trans (Nat.le_max_left _ _), nofun⟩, fun _ => rfl, ?_⟩
    · intro p member
      have same : p = x := List.mem_singleton.mp member
      subst p
      exact ⟨_, .nil, rfl, le_rfl, by simp⟩
    · intro ρn ρd slack fulu bands unslashed start pass w found
      obtain rfl := Option.some.inj (initial.symm.trans found)
      refine ⟨fun _ => ?_, fun marked => absurd marked (by simp [unslashed])⟩
      simp only [nonPassDebt, List.map_nil, List.sum_nil, Nat.add_zero, Nat.sub_self,
        Nat.sub_zero, Nat.mul_zero, ↓reduceIte]
      refine ⟨by omega, Nat.mul_le_mul_left _ ?_⟩
      omega
  | @snoc m n pre step ih =>
    have middleEpoch := (UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)).trans endEpoch
    have middleSmall : .glamsterdam ≤ m.fork → m.state.validators.data.size ≤ 2 ^ 40 :=
      fun gloas => (registryGrows_of_chainSteps (Run.nil.snoc step).chainSteps).trans
        (small (Nat.le_trans gloas step.chainStep.fork_le))
    have middleWithin := within.prefix step.chainStep.fork_le
    have stepWithin := within.suffix (fork_le_of_chainSteps pre.chainSteps)
    obtain ⟨prior, priorOk, _⟩ := pre.balanceEvents_prefix (Run.nil.snoc step) high events
      (by simpa [Run.append] using replayed)
    obtain ⟨added, addedOk⟩ := step.balanceEvents_ok_any_fork
    have exactEvents : events = prior ++ added := by
      simp only [Run.balanceEvents, priorOk, middleEpoch, ↓reduceIte, addedOk,
        bind, Except.bind, pure, Except.pure, Except.ok.injEq] at replayed
      exact replayed.symm
    have priorGuards : ∀ {a b : ForkedBeaconState preset} (head : Run config checks x a)
        (edge : Step config checks a b) (rest : Run config checks b m),
        (head.snoc edge).append rest = pre → ∀ w,
        b.state.validators.data[i.toNat]? = some w →
        (high + 1 < w.exitEpoch.toNat ∨
          ∀ u, a.state.validators.data[i.toNat]? = some u → high + 1 < u.withdrawableEpoch.toNat) ∧
        ((v.slashed = false → (getCurrentEpoch a.state).toNat < (getCurrentEpoch x.state).toNat +
          preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
            (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) ∧
          (v.slashed = true → (getCurrentEpoch a.state).toNat +
            (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < v.withdrawableEpoch.toNat)) ∧
        quotient ≤ (EthLib.Consensus.parameters preset a.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
        ∀ events, edge.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing := by
      intro a b head edge rest split w found
      apply guards head edge (rest.snoc step)
      · simp only [Run.append, split]
      · exact found
    obtain ⟨before, trace, balance, debt, effective, u, middle, capped, flagged, earlier,
      priorHigh, priorNone, priorPot⟩ := ih middleSmall middleWithin middleEpoch
        (route.imp_right (Nat.le_trans step.chainStep.fork_le)) priorGuards priorOk
    obtain ⟨w, final, _⟩ :=
      ((Run.nil.snoc step).registryLifecycle stepWithin).validators i.toNat u middle
    obtain ⟨retained, window, quotient_le, noCrossing⟩ := guards pre step .nil rfl w final
    obtain ⟨old, located, life⟩ :=
      (pre.registryLifecycle middleWithin).validators i.toNat v initial
    have same := Option.some.inj (located.symm.trans middle)
    subst old
    have assigned : (u.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .pectra ≤ m.fork) ∨ n.fork ≤ m.fork :=
      route.elim (fun act => .inl (act.imp (fun far => by rwa [life.activationEpoch far])
          (fun electra => Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps))))
        (fun fixed => .inr (Nat.le_trans fixed (fork_le_of_chainSteps pre.chainSteps)))
    obtain ⟨last, done, atEnd, exactDebt, highBound, capBound, used, later, stepHigh, marks,
      stepNone⟩ :=
      FloorTrace.step_general_of_route shared pre genesis caps step
        small stepWithin delay addedOk i v u w
        initial middle final assignedStart assigned
        (by
          cases flag : v.slashed
          · exact .inl ⟨rfl, window.1 flag⟩
          · exact .inr ⟨rfl, window.2 flag⟩)
        high endEpoch (retained.imp_right (· u middle))
        (noCrossing added addedOk) trace balance flagged capped effective positive quotient_le
    -- A key slashed by `m` stays slashed at `n`.
    have persists : (if u.slashed then 1 else 0) ≤ (if w.slashed then 1 else 0) := by
      cases flag : u.slashed with
      | false => simp
      | true =>
        obtain ⟨z, located, marked⟩ :=
          (Run.nil.snoc step).slashedPersistence i.toNat u middle flag
        have equal := Option.some.inj (located.symm.trans final)
        subst z
        simp [marked]
    refine ⟨last, done, atEnd, ?_, highBound, w, final, capBound, used, ?_, ?_, ?_, ?_⟩
    · simp only [exactEvents, List.map_append, List.sum_append]
      omega
    · intro p member
      rcases List.mem_append.mp member with member | member
      · obtain ⟨c, traced, atState, spent, flag⟩ := earlier p member
        exact ⟨c, traced, atState, by omega, flag.trans persists⟩
      · obtain ⟨c, traced, atState, spent, flag⟩ := later p member
        exact ⟨c, traced, atState, spent, flag.trans used⟩
    · intro bound atStart strict
      have prior := priorHigh bound atStart fun {_ _} head edge rest split =>
        strict head edge (rest.snoc step) (by simp only [Run.append, split])
      have atMiddle : effectiveAt m i.toNat ≤ bound := strict pre step .nil rfl
      have priorTop : before.high ≤ bound := (prior.1).trans (max_le le_rfl atMiddle)
      refine ⟨stepHigh.trans (max_le_max priorTop le_rfl), fun h hh => ?_⟩
      rcases marks h hh with seen | top
      · exact prior.2 h seen
      · exact top ▸ priorTop
    · intro slashed
      obtain ⟨z, located', marked⟩ := pre.slashedPersistence i.toNat v initial slashed
      have equal := Option.some.inj (located'.symm.trans middle)
      subst z
      exact stepNone marked (priorNone slashed)
    · intro ρn ρd slack fulu bands unslashed start pass w' found'
      obtain rfl := Option.some.inj (final.symm.trans found')
      have passPre : ∀ {a b : ForkedBeaconState preset} (head : Run config checks x a)
          (edge : Step config checks a b) (rest : Run config checks b m),
          (head.snoc edge).append rest = pre → ∀ evs, edge.balanceEvents = .ok evs →
            (evs.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt a i.toNat / ρd := by
        intro a b head edge rest split evs evsOk
        exact pass head edge (rest.snoc step) (by simp only [Run.append, split]) evs evsOk
      have priorBoth := priorPot ρn ρd slack (fulu.imp_right (Nat.le_trans step.chainStep.fork_le))
          bands unslashed start passPre u middle
      have stable : n.fork ≤ m.fork ∨ .fusaka ≤ m.fork :=
        fulu.elim (fun f => .inr (Nat.le_trans f (fork_le_of_chainSteps pre.chainSteps)))
          (fun fixed => .inl (Nat.le_trans fixed (fork_le_of_chainSteps pre.chainSteps)))
      have room : i.toNat < m.state.validators.data.size :=
        Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp initial).1 pre.validators_size_le
      have ebCap : effectiveAt m i.toNat ≤ (maxEffectiveBalanceAtFork preset m.fork u).toNat :=
        effectiveAt_le_withdrawalMax (shared.append pre) genesis caps middle
      have capMono : (maxEffectiveBalanceAtFork preset x.fork v).toNat ≤
          (maxEffectiveBalanceAtFork preset m.fork u).toNat := by
        obtain ⟨z, located', mono⟩ := pre.validatorCap_mono caps
          i.toNat v initial
        obtain rfl := Option.some.inj (located'.symm.trans middle)
        exact UInt64.le_iff_toNat_le.mp mono
      let fresh : FloorAccount := ⟨actualBalanceAt m i.toNat, 0, effectiveAt m i.toNat, none⟩
      obtain ⟨last2, done2, balance2, debt2, -, -, used2, -, -, marks2, none2⟩ :=
        FloorTrace.step_general_of_route shared pre genesis caps step
          small stepWithin delay addedOk i v u w
          initial middle final assignedStart assigned
          (by
            cases flag : v.slashed
            · exact .inl ⟨rfl, window.1 flag⟩
            · exact .inr ⟨rfl, window.2 flag⟩)
          high endEpoch (retained.imp_right (· u middle)) (noCrossing added addedOk)
          (low := min (actualBalanceAt m i.toNat)
            (maxEffectiveBalanceAtFork preset m.fork u).toNat)
          (base := effectiveAt m i.toNat) (quotient := quotient) (a := fresh) (b := fresh) .nil rfl
          (by simp [fresh]) (max_le (Nat.min_le_right _ _) ebCap) le_rfl positive quotient_le
      -- A key that was unslashed and is slashed loses at most its stale balance over the quotient.
      have stepFloor : min (actualBalanceAt m i.toNat)
            (maxEffectiveBalanceAtFork preset m.fork u).toNat ≤
          actualBalanceAt n i.toNat + ((added.map (floorPenaltyDebit i.toNat)).sum +
            (added.map (floorPartialDebit i)).sum) +
            if u.slashed = false ∧ w.slashed = true then
              effectiveAt m i.toNat / quotient else 0 := by
        have h := FloorTrace.balance_floor_general done2 (by simp [fresh])
        rw [balance2, debt2] at h
        simp only [fresh] at h
        cases flag : last2.slashedHigh with
        | none => simp only [flag, Option.elim] at h; omega
        | some top =>
          have hu : u.slashed = false := by
            cases hu : u.slashed
            · rfl
            · simp [none2 hu rfl] at flag
          have hw : w.slashed = true := by
            cases hw : w.slashed <;> simp [flag, hw] at used2 ⊢
          obtain rfl : top = effectiveAt m i.toNat := by
            rcases marks2 top flag with seen | seen
            · simp [fresh] at seen
            · exact seen
          simp only [flag, Option.elim, hu, hw, and_self, ↓reduceIte, Nat.sub_self,
            Nat.add_zero] at h ⊢
          omega
      have penLe := penaltyDebit_le_floor i.toNat added
      have penLePrior := penaltyDebit_le_floor i.toNat prior
      have debtN : nonPassDebt i events = nonPassDebt i prior +
          ((added.map (floorPenaltyDebit i.toNat)).sum +
            (added.map (floorPartialDebit i)).sum - (added.map (penaltyDebit i.toNat)).sum) := by
        simp only [nonPassDebt, exactEvents, List.map_append, List.sum_append]
        omega
      have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
      have uCleanOf : w.slashed = false → u.slashed = false := fun wClean => by
        cases hu : u.slashed
        · rfl
        · simp [hu, wClean] at persists
      -- The slash step: the stale effective balance and the potential before it give the form.
      have slash : u.slashed = false → ∀ P, min (actualBalanceAt m i.toNat + nonPassDebt i prior)
          (maxEffectiveBalanceAtFork preset m.fork u).toNat ≤
            P + effectiveAt m i.toNat / quotient →
          SlashedPotential ρn ρd slack quotient
            ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat)
            (min (actualBalanceAt x i.toNat) (maxEffectiveBalanceAtFork preset x.fork v).toNat)
            preset.downwardBand P (effectiveAt m i.toNat) := fun hu P floor => by
        obtain ⟨ebPre, closedPre⟩ := priorBoth.1 hu
        obtain ⟨first, second⟩ := potential_slash ρn ρd quotient _
          (if (getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat = 0 then 0
            else ρn * slack)
          (if (getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat = 0 then slack
            else 0) preset.downwardBand _ _ _ _ P (Nat.le_trans (Nat.min_le_right _ _) capMono)
          ebCap (by omega) closedPre floor
        exact .inl ⟨first.trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by split <;> omega)) _), second⟩
      have gcap := Nat.le_trans (Nat.min_le_right (actualBalanceAt x i.toNat)
        (maxEffectiveBalanceAtFork preset x.fork v).toNat) capMono
      by_cases sameEpoch : (getCurrentEpoch n.state).toNat ≤ (getCurrentEpoch m.state).toNat
      · have eq : getCurrentEpoch n.state = getCurrentEpoch m.state :=
          UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr sameEpoch)
            (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
        have free := step_same_epoch_penaltyFree step eq addedOk
        have ebEq := step_same_epoch_effective step eq i.toNat room
        have penZero := penaltyDebit_sum_zero_of_free free i.toNat
        have epochEq := congrArg UInt64.toNat eq
        rw [epochEq, ebEq]
        cases wClean : w.slashed
        refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
        have uClean := uCleanOf wClean
        obtain ⟨ebPre, closedPre⟩ := priorBoth.1 uClean
        simp only [wClean, Bool.false_eq_true, and_false, ↓reduceIte, Nat.add_zero] at stepFloor
        by_cases first : (getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat = 0
        · rw [ite_eq_left first] at ebPre closedPre
          rw [ite_eq_left first, ite_eq_left first]
          obtain ⟨stayClosed, stayEB⟩ := potential_stay ρn ρd
            ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat)
            preset.downwardBand slack 0
            (min (actualBalanceAt x i.toNat) (maxEffectiveBalanceAtFork preset x.fork v).toNat)
            (maxEffectiveBalanceAtFork preset m.fork u).toNat (effectiveAt m i.toNat)
            (actualBalanceAt m i.toNat + nonPassDebt i prior)
            (actualBalanceAt n i.toNat + nonPassDebt i events)
            (Nat.le_trans (Nat.min_le_right _ _) capMono) ebCap (by omega) closedPre (by omega)
          exact ⟨by omega, stayClosed⟩
        · rw [ite_eq_right first] at ebPre closedPre
          rw [ite_eq_right first, ite_eq_right first]
          obtain ⟨stayClosed, stayEB⟩ := potential_stay ρn ρd
            ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat)
            preset.downwardBand 0 (ρn * slack)
            (min (actualBalanceAt x i.toNat) (maxEffectiveBalanceAtFork preset x.fork v).toNat)
            (maxEffectiveBalanceAtFork preset m.fork u).toNat (effectiveAt m i.toNat)
            (actualBalanceAt m i.toNat + nonPassDebt i prior)
            (actualBalanceAt n i.toNat + nonPassDebt i events)
            (Nat.le_trans (Nat.min_le_right _ _) capMono) ebCap (by omega) closedPre (by omega)
          exact ⟨by omega, stayClosed⟩
        refine ⟨fun h => absurd h (by simp), fun _ hM => ?_⟩
        cases hu : u.slashed
        · simp only [hu, wClean, and_self, ↓reduceIte] at stepFloor
          exact slash hu _ (by omega)
        · exact slashed_stay ρn ρd slack quotient _ _ _ _ _ _ _ gcap ebCap (priorBoth.2 hu hM)
            (by simp only [hu, Bool.true_eq_false, false_and, ↓reduceIte] at stepFloor; omega)
      · have crossing : (getCurrentEpoch m.state).toNat < (getCurrentEpoch n.state).toNat := by
          omega
        have ok := slot_of_crossing step crossing
        have succ := (ChainStep.slot ok).epoch_le_succ
        have hyst := hysteresis_of_crossing_slot_from_electra ok stepWithin bands
          (stable.imp_right (Nat.le_trans (by decide))) crossing
        have matched : n.state.balances.data.size = n.state.validators.data.size :=
          reachable_balancesMatch (shared.append (pre.snoc step)) genesis
        have insideN : i.toNat < n.state.validators.data.size :=
          (Array.getElem?_eq_some_iff.mp final).1
        have readN : n.state.balances.data[i.toNat]? = some n.state.balances.data[i.toNat] :=
          Array.getElem?_eq_getElem (by rw [matched]; exact insideN)
        have ebN : effectiveAt n i.toNat ≤ actualBalanceAt n i.toNat + preset.downwardBand := by
          have := hyst.down i.toNat w _ final readN
          simpa [effectiveAt, actualBalanceAt, final, readN] using this
        have rate : ρd * (added.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt m i.toNat := by
          have p := pass pre step .nil rfl added addedOk
          by_cases zero : ρd = 0
          · simp [zero]
          · exact le_trans (Nat.mul_le_mul_left _ p) (Nat.mul_div_le _ _)
        have steps : (getCurrentEpoch n.state).toNat - (getCurrentEpoch x.state).toNat =
            (getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat + 1 := by omega
        rw [steps]
        cases wClean : w.slashed
        refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
        have uClean := uCleanOf wClean
        obtain ⟨ebPre, closedPre⟩ := priorBoth.1 uClean
        simp only [wClean, Bool.false_eq_true, and_false, ↓reduceIte, Nat.add_zero] at stepFloor
        rw [ite_eq_right (Nat.succ_ne_zero _), ite_eq_right (Nat.succ_ne_zero _)]
        refine ⟨by omega, ?_⟩
        by_cases first : (getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat = 0
        · rw [ite_eq_left first] at ebPre closedPre
          exact potential_cross ρn ρd
            ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat)
            preset.downwardBand slack 0 (ρn * slack)
            (min (actualBalanceAt x i.toNat) (maxEffectiveBalanceAtFork preset x.fork v).toNat)
            (maxEffectiveBalanceAtFork preset m.fork u).toNat (effectiveAt m i.toNat)
            (actualBalanceAt m i.toNat + nonPassDebt i prior)
            (actualBalanceAt n i.toNat + nonPassDebt i events)
            ((added.map (penaltyDebit i.toNat)).sum)
            (Nat.le_trans (Nat.min_le_right _ _) capMono) ebCap (by omega) closedPre (by omega)
            rate (by simp)
        · rw [ite_eq_right first] at ebPre closedPre
          exact potential_cross ρn ρd
            ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat)
            preset.downwardBand 0 (ρn * slack) (ρn * slack)
            (min (actualBalanceAt x i.toNat) (maxEffectiveBalanceAtFork preset x.fork v).toNat)
            (maxEffectiveBalanceAtFork preset m.fork u).toNat (effectiveAt m i.toNat)
            (actualBalanceAt m i.toNat + nonPassDebt i prior)
            (actualBalanceAt n i.toNat + nonPassDebt i events)
            ((added.map (penaltyDebit i.toNat)).sum)
            (Nat.le_trans (Nat.min_le_right _ _) capMono) ebCap (by omega) closedPre (by omega)
            rate (by simpa using Nat.mul_le_mul_right _ (Nat.sub_le ρd ρn))
        refine ⟨fun h => absurd h (by simp), fun _ hM => ?_⟩
        cases hu : u.slashed
        · simp only [hu, wClean, and_self, ↓reduceIte] at stepFloor
          exact slashed_cross ρn ρd slack quotient _ _ _ _ _ _ _ _ _ hM gcap ebCap
            (slash hu (actualBalanceAt n i.toNat + nonPassDebt i events +
              (added.map (penaltyDebit i.toNat)).sum) (by omega)) (Nat.min_le_left _ _) rate
            (by omega)
        · exact slashed_cross ρn ρd slack quotient _ _ _ _ _ _ _ _ _ hM gcap ebCap
            (priorBoth.2 hu hM)
            (by simp only [hu, Bool.true_eq_false, false_and, ↓reduceIte] at stepFloor; omega)
            rate (by omega)

/-- The per-key trace covers every balance-path state and bounds its high-water and slash marks. -/
theorem FloorTrace.run_of_le_cap_general_any_fork
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas, the registry at `y` has at most `2 ^ 40` keys, and `high` is the horizon.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed x.fork y.fork) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (i : ValidatorIndex) (v : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- The key has an assigned activation, or the run starts from Electra or stays on one fork.
    (route : (v.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .pectra ≤ x.fork) ∨
      y.fork ≤ x.fork)
    -- The floor is at most the key's largest effective balance at the start.
    (low base quotient : Nat) (low_le : low ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat)
    -- The slash term of the floor trace has a positive quotient.
    (positive : 0 < quotient)
    -- Each step of the branch, from `m` to `n`, meets guards on the key `w` after it.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[i.toNat]? = some w →
      -- The exit epoch after the step, or the withdrawable epoch before it, is after `high + 1`.
      (high + 1 < w.exitEpoch.toNat ∨
        ∀ u, m.state.validators.data[i.toNat]? = some u → high + 1 < u.withdrawableEpoch.toNat) ∧
      -- If the key is unslashed at `x`, the step starts before the penalty of a later slash is due.
      ((v.slashed = false → (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) ∧
        -- If it is slashed at `x`, its delayed penalty falls due after the step starts.
        (v.slashed = true → (getCurrentEpoch m.state).toNat +
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < v.withdrawableEpoch.toNat)) ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing)
    -- The branch replays its balance events as `events`, at the horizon `high`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- A floor trace leads to `last` from the balance and effective balance at `x`, with no debt.
    ∃ last, FloorTrace low base quotient
        { balance := actualBalanceAt x i.toNat
          debt := 0
          high := effectiveAt x i.toNat
          slashedHigh := none } last ∧
      -- Its balance is the balance at `y`.
      last.balance = actualBalanceAt y i.toNat ∧
      -- Its debt is the penalty, inactivity and sync debits and partial withdrawals of `events`.
      last.debt = (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- Its high-water mark covers the effective balance at `y`.
      effectiveAt y i.toNat ≤ last.high ∧
      -- The key is `w` at `y`.
      ∃ w, y.state.validators.data[i.toNat]? = some w ∧
        -- Its largest effective balance at `y` covers the floor and the high-water mark.
        max low last.high ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat ∧
        -- The trace is marked slashed only if the key ends the branch slashed.
        (if last.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) ∧
        -- Each state `p` on the balance path has a trace to an account `c`.
        (∀ p ∈ tail.balancePath, ∃ c, FloorTrace low base quotient
            { balance := actualBalanceAt x i.toNat
              debt := 0
              high := effectiveAt x i.toNat
              slashedHigh := none } c ∧
          -- Its balance is the balance at `p`, and its debt is at most that of `last`.
          c.balance = actualBalanceAt p i.toNat ∧ c.debt ≤ last.debt ∧
          -- It is marked slashed only if the key ends the branch slashed.
          (if c.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0)) ∧
        -- Take a bound on the effective balance at `x`.
        (∀ bound, effectiveAt x i.toNat ≤ bound →
          -- Suppose it also bounds the effective balance at the start of each step.
          (∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
            (step : Step config checks m n) (post : Run config checks n y),
            (pre.snoc step).append post = tail → effectiveAt m i.toNat ≤ bound) →
          -- The high-water mark is at most the larger of the bound and `y`'s effective balance.
          last.high ≤ max bound (effectiveAt y i.toNat) ∧
            -- Any slash mark is at most the bound.
            ∀ h, last.slashedHigh = some h → h ≤ bound) ∧
        -- A key slashed at `x` leaves no slash mark on the trace.
        (v.slashed = true → last.slashedHigh = none) := by
  -- The trace with the potential floor gives every part but that floor.
  obtain ⟨last, trace, balance, debt, effective, w, final, capped, used, path, marks, none, -⟩ :=
    FloorTrace.run_of_le_cap_with_potential shared tail genesis caps delay small within high
      endEpoch i v
      initial route low base quotient low_le positive guards replayed
  exact ⟨last, trace, balance, debt, effective, w, final, capped, used, path, marks, none⟩

/-- The per-key trace covers every balance-path state and bounds its high-water and slash marks. -/
theorem FloorTrace.run_of_le_cap_general
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The branch ends before Gloas, and `high` is the horizon.
    (early : y.fork < .glamsterdam) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (i : ValidatorIndex) (v : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- The key has an assigned activation, or the run starts from Electra or stays on one fork.
    (route : (v.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .pectra ≤ x.fork) ∨
      y.fork ≤ x.fork)
    -- The floor is at most the key's largest effective balance at the start.
    (low base quotient : Nat) (low_le : low ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat)
    -- The slash term of the floor trace has a positive quotient.
    (positive : 0 < quotient)
    -- Each step of the branch, from `m` to `n`, meets guards on the key `w` after it.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[i.toNat]? = some w →
      -- The exit epoch after the step, or the withdrawable epoch before it, is after `high + 1`.
      (high + 1 < w.exitEpoch.toNat ∨
        ∀ u, m.state.validators.data[i.toNat]? = some u → high + 1 < u.withdrawableEpoch.toNat) ∧
      -- If the key is unslashed at `x`, the step starts before the penalty of a later slash is due.
      ((v.slashed = false → (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) ∧
        -- If it is slashed at `x`, its delayed penalty falls due after the step starts.
        (v.slashed = true → (getCurrentEpoch m.state).toNat +
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < v.withdrawableEpoch.toNat)) ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing)
    -- The branch replays its balance events as `events`, at the horizon `high`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- A floor trace leads to `last` from the balance and effective balance at `x`, with no debt.
    ∃ last, FloorTrace low base quotient
        { balance := actualBalanceAt x i.toNat
          debt := 0
          high := effectiveAt x i.toNat
          slashedHigh := none } last ∧
      -- Its balance is the balance at `y`.
      last.balance = actualBalanceAt y i.toNat ∧
      -- Its debt is the penalty, inactivity and sync debits and partial withdrawals of `events`.
      last.debt = (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- Its high-water mark covers the effective balance at `y`.
      effectiveAt y i.toNat ≤ last.high ∧
      -- The key is `w` at `y`.
      ∃ w, y.state.validators.data[i.toNat]? = some w ∧
        -- Its largest effective balance at `y` covers the floor and the high-water mark.
        max low last.high ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat ∧
        -- The trace is marked slashed only if the key ends the branch slashed.
        (if last.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) ∧
        -- Each state `p` on the balance path has a trace to an account `c`.
        (∀ p ∈ tail.balancePath, ∃ c, FloorTrace low base quotient
            { balance := actualBalanceAt x i.toNat
              debt := 0
              high := effectiveAt x i.toNat
              slashedHigh := none } c ∧
          -- Its balance is the balance at `p`, and its debt is at most that of `last`.
          c.balance = actualBalanceAt p i.toNat ∧ c.debt ≤ last.debt ∧
          -- It is marked slashed only if the key ends the branch slashed.
          (if c.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0)) ∧
        -- Take a bound on the effective balance at `x`.
        (∀ bound, effectiveAt x i.toNat ≤ bound →
          -- Suppose it also bounds the effective balance at the start of each step.
          (∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
            (step : Step config checks m n) (post : Run config checks n y),
            (pre.snoc step).append post = tail → effectiveAt m i.toNat ≤ bound) →
          -- The high-water mark is at most the larger of the bound and `y`'s effective balance.
          last.high ≤ max bound (effectiveAt y i.toNat) ∧
            -- Any slash mark is at most the bound.
            ∀ h, last.slashedHigh = some h → h ≤ bound) ∧
        -- A key slashed at `x` leaves no slash mark on the trace.
        (v.slashed = true → last.slashedHigh = none) :=
  FloorTrace.run_of_le_cap_general_any_fork shared tail genesis caps delay
    (registry_small_of_early early) (.inl (Nat.lt_trans early (by decide))) high endEpoch i v
    initial route low base quotient low_le positive guards replayed

/-- An initially unslashed key has a floor trace covering each state on the balance path. -/
theorem FloorTrace.run_of_le_cap_of_route_any_fork
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas, the registry at `y` has at most `2 ^ 40` keys, and `high` is the horizon.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed x.fork y.fork) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (i : ValidatorIndex) (v : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- It is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- The key has an assigned activation, or the run starts from Electra or stays on one fork.
    (route : (v.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .pectra ≤ x.fork) ∨
      y.fork ≤ x.fork)
    -- The floor is at most the key's largest effective balance at the start.
    (low base quotient : Nat) (low_le : low ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat)
    -- The slash term of the floor trace has a positive quotient.
    (positive : 0 < quotient)
    -- Each step of the branch, from `m` to `n`, meets guards on the key `w` after it.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[i.toNat]? = some w →
      -- The exit epoch after the step, or the withdrawable epoch before it, is after `high + 1`.
      (high + 1 < w.exitEpoch.toNat ∨
        ∀ u, m.state.validators.data[i.toNat]? = some u → high + 1 < u.withdrawableEpoch.toNat) ∧
      -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing)
    -- The branch replays its balance events as `events`, at the horizon `high`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- A floor trace leads to `last` from the balance and effective balance at `x`, with no debt.
    ∃ last, FloorTrace low base quotient
        { balance := actualBalanceAt x i.toNat
          debt := 0
          high := effectiveAt x i.toNat
          slashedHigh := none } last ∧
      -- Its balance is the balance at `y`.
      last.balance = actualBalanceAt y i.toNat ∧
      -- Its debt is the penalty, inactivity and sync debits and partial withdrawals of `events`.
      last.debt = (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- Its high-water mark covers the effective balance at `y`.
      effectiveAt y i.toNat ≤ last.high ∧
      -- The key is `w` at `y`.
      ∃ w, y.state.validators.data[i.toNat]? = some w ∧
        -- Its largest effective balance at `y` covers the floor and the high-water mark.
        max low last.high ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat ∧
        -- The trace is marked slashed only if the key ends the branch slashed.
        (if last.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) ∧
        -- Each state `p` on the balance path has a trace to an account `c`.
        ∀ p ∈ tail.balancePath, ∃ c, FloorTrace low base quotient
            { balance := actualBalanceAt x i.toNat
              debt := 0
              high := effectiveAt x i.toNat
              slashedHigh := none } c ∧
          -- Its balance is the balance at `p`, and its debt is at most that of `last`.
          c.balance = actualBalanceAt p i.toNat ∧ c.debt ≤ last.debt ∧
          -- It is marked slashed only if the key ends the branch slashed.
          (if c.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) := by
  obtain ⟨last, trace, balance, debt, effective, w, final, capped, used, path, -⟩ :=
    FloorTrace.run_of_le_cap_general_any_fork shared tail genesis caps delay small within high
      endEpoch i v
      initial route low base quotient low_le positive
      (fun pre step post split w found => by
        obtain ⟨retained, short, quotient_le, noCrossing⟩ := guards pre step post split w found
        exact ⟨retained, ⟨fun _ => short, fun h => absurd h (by simp [unslashed])⟩, quotient_le,
          noCrossing⟩) replayed
  exact ⟨last, trace, balance, debt, effective, w, final, capped, used, path⟩

/-- An initially unslashed key has a floor trace covering each state on the balance path. -/
theorem FloorTrace.run_of_le_cap_of_route
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The branch ends before Gloas, and `high` is the horizon.
    (early : y.fork < .glamsterdam) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (i : ValidatorIndex) (v : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- It is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- The key has an assigned activation, or the run starts from Electra or stays on one fork.
    (route : (v.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .pectra ≤ x.fork) ∨
      y.fork ≤ x.fork)
    -- The floor is at most the key's largest effective balance at the start.
    (low base quotient : Nat) (low_le : low ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat)
    -- The quotient of the slash allowance is positive.
    (positive : 0 < quotient)
    -- Each step of the branch, from `m` to `n`, meets guards on the key `w` after it.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[i.toNat]? = some w →
      -- The exit epoch after the step, or the withdrawable epoch before it, is after `high + 1`.
      (high + 1 < w.exitEpoch.toNat ∨
        ∀ u, m.state.validators.data[i.toNat]? = some u → high + 1 < u.withdrawableEpoch.toNat) ∧
      -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing)
    -- The branch replays its balance events as `events`, at the horizon `high`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- A floor trace leads to `last` from the balance and effective balance at `x`, with no debt.
    ∃ last, FloorTrace low base quotient
        { balance := actualBalanceAt x i.toNat
          debt := 0
          high := effectiveAt x i.toNat
          slashedHigh := none } last ∧
      -- Its balance is the balance at `y`.
      last.balance = actualBalanceAt y i.toNat ∧
      -- Its debt is the penalty, inactivity and sync debits and partial withdrawals of `events`.
      last.debt = (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- Its high-water mark covers the effective balance at `y`.
      effectiveAt y i.toNat ≤ last.high ∧
      -- The key is `w` at `y`.
      ∃ w, y.state.validators.data[i.toNat]? = some w ∧
        -- Its largest effective balance at `y` covers the floor and the high-water mark.
        max low last.high ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat ∧
        -- The trace is marked slashed only if the key ends the branch slashed.
        (if last.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) ∧
        -- Each state `p` on the balance path has a trace to an account `c`.
        ∀ p ∈ tail.balancePath, ∃ c, FloorTrace low base quotient
            { balance := actualBalanceAt x i.toNat
              debt := 0
              high := effectiveAt x i.toNat
              slashedHigh := none } c ∧
          -- Its balance is the balance at `p`, and its debt is at most that of `last`.
          c.balance = actualBalanceAt p i.toNat ∧ c.debt ≤ last.debt ∧
          -- It is marked slashed only if the key ends the branch slashed.
          (if c.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) :=
  FloorTrace.run_of_le_cap_of_route_any_fork shared tail genesis caps delay
    (registry_small_of_early early) (.inl (Nat.lt_trans early (by decide))) high endEpoch i v
    initial unslashed route low base quotient low_le positive guards replayed

/-- A key that ends unslashed pays the initial effective-balance slack at most once. -/
theorem FloorTrace.run_potential_floor_once_any_fork
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas, the registry at `y` has at most `2 ^ 40` keys.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed x.fork y.fork)
    -- The branch starts from Fulu, or it stays on one fork.
    (route : .fusaka ≤ x.fork ∨ y.fork ≤ x.fork)
    -- The increment is positive and at most the upward band, and `high` is the horizon.
    (bands : preset.IncrementWithinUpwardBand) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (i : ValidatorIndex) (v : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- The key is unslashed at `y`.
    (clean : ∀ w, y.state.validators.data[i.toNat]? = some w → w.slashed = false)
    -- The quotient is positive.
    (quotient : Nat) (positive : 0 < quotient)
    -- Each step of the branch, from `m` to `n`, meets guards on the key `w` after it.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[i.toNat]? = some w →
      -- The exit epoch after the step, or the withdrawable epoch before it, is after `high + 1`.
      (high + 1 < w.exitEpoch.toNat ∨
        ∀ u, m.state.validators.data[i.toNat]? = some u → high + 1 < u.withdrawableEpoch.toNat) ∧
      -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing)
    -- The run replays the events of each step that starts at an epoch of at most `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (slack ρn ρd : Nat)
    -- The starting effective balance exceeds the balance by at most the band plus `slack`.
    (start : effectiveAt x i.toNat ≤ actualBalanceAt x i.toNat + (preset.downwardBand + slack))
    -- A step's pass penalties are at most `ρn / ρd` of the effective balance at `m`, rounded down.
    (pass : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ evs, step.balanceEvents = .ok evs →
        (evs.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt m i.toNat / ρd) :
    -- Some `D` plus the pass penalties of `events` equals their penalty, sync and partial debits.
    ∃ D, D + (events.map (penaltyDebit i.toNat)).sum =
          (events.map (floorPenaltyDebit i.toNat)).sum + (events.map (floorPartialDebit i)).sum ∧
      -- The factor is `ρd` less `ρn` for each epoch from `x` to `y`.
      (ρd - ρn * ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat)) *
          -- It scales the balance at `x`, capped at the key's largest effective balance, plus band.
          (min (actualBalanceAt x i.toNat) (maxEffectiveBalanceAtFork preset x.fork v).toNat +
            preset.downwardBand) ≤
        -- The product is at most `ρd * (b + D + band) + ρn * slack`, with `b` the balance at `y`.
        ρd * (actualBalanceAt y i.toNat + D + preset.downwardBand) + ρn * slack := by
  have unslashed : v.slashed = false := by
    cases flag : v.slashed
    · rfl
    · obtain ⟨z, found, marked⟩ := tail.slashedPersistence i.toNat v initial flag
      have := clean z found
      simp [marked] at this
  obtain ⟨last, -, -, -, -, w, -, -, -, -, -, -, potential⟩ :=
    FloorTrace.run_of_le_cap_with_potential shared tail genesis caps delay small within high
      endEpoch i v
      initial (route.elim (fun f => .inl (.inr (Nat.le_trans (by decide : Fork.pectra ≤ .fusaka)
          f))) Or.inr) 0 0 quotient (Nat.zero_le _) positive
      (fun pre step post split w found => by
        obtain ⟨retained, short, quotient_le, noCrossing⟩ := guards pre step post split w found
        exact ⟨retained, ⟨fun _ => short, fun h => absurd h (by simp [unslashed])⟩,
          quotient_le, noCrossing⟩) replayed
  obtain ⟨w, found, -⟩ := (tail.registryLifecycle within).validators i.toNat v initial
  obtain ⟨-, closed⟩ := (potential ρn ρd slack route bands unslashed start pass w found).1
    (clean w found)
  refine ⟨nonPassDebt i events, ?_, ?_⟩
  · have := penaltyDebit_le_floor i.toNat events
    unfold nonPassDebt
    omega
  · refine Nat.le_trans closed (Nat.add_le_add_left ?_ _)
    split <;> simp

/-- A key that ends unslashed pays the initial effective-balance slack at most once. -/
theorem FloorTrace.run_potential_floor_once
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The branch ends before Gloas.
    (early : y.fork < .glamsterdam)
    -- The branch starts from Fulu, or it stays on one fork.
    (route : .fusaka ≤ x.fork ∨ y.fork ≤ x.fork)
    -- The increment is positive and at most the upward band, and `high` is the horizon.
    (bands : preset.IncrementWithinUpwardBand) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (i : ValidatorIndex) (v : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- The key is unslashed at `y`.
    (clean : ∀ w, y.state.validators.data[i.toNat]? = some w → w.slashed = false)
    -- The quotient is positive.
    (quotient : Nat) (positive : 0 < quotient)
    -- Each step of the branch, from `m` to `n`, meets guards on the key `w` after it.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[i.toNat]? = some w →
      -- The exit epoch after the step, or the withdrawable epoch before it, is after `high + 1`.
      (high + 1 < w.exitEpoch.toNat ∨
        ∀ u, m.state.validators.data[i.toNat]? = some u → high + 1 < u.withdrawableEpoch.toNat) ∧
      -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing)
    -- The run replays the events of each step that starts at an epoch of at most `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (slack ρn ρd : Nat)
    -- The starting effective balance exceeds the balance by at most the band plus `slack`.
    (start : effectiveAt x i.toNat ≤ actualBalanceAt x i.toNat + (preset.downwardBand + slack))
    -- A step's pass penalties are at most `ρn / ρd` of the effective balance at `m`, rounded down.
    (pass : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ evs, step.balanceEvents = .ok evs →
        (evs.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt m i.toNat / ρd) :
    -- Some `D` plus the pass penalties of `events` equals their penalty, sync and partial debits.
    ∃ D, D + (events.map (penaltyDebit i.toNat)).sum =
          (events.map (floorPenaltyDebit i.toNat)).sum + (events.map (floorPartialDebit i)).sum ∧
      -- The factor is `ρd` less `ρn` for each epoch from `x` to `y`.
      (ρd - ρn * ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat)) *
          -- It scales the balance at `x`, capped at the key's largest effective balance, plus band.
          (min (actualBalanceAt x i.toNat) (maxEffectiveBalanceAtFork preset x.fork v).toNat +
            preset.downwardBand) ≤
        -- The product is at most `ρd * (b + D + band) + ρn * slack`, with `b` the balance at `y`.
        ρd * (actualBalanceAt y i.toNat + D + preset.downwardBand) + ρn * slack :=
  FloorTrace.run_potential_floor_once_any_fork shared tail genesis caps delay
    (registry_small_of_early early) (.inl (Nat.lt_trans early (by decide))) route bands high
    endEpoch i v initial clean quotient positive guards replayed slack ρn ρd start pass

/-- An initially unslashed key satisfies the floor with one slash and one extra pass allowed. -/
theorem FloorTrace.run_potential_floor_slash_any_fork
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas, the registry at `y` has at most `2 ^ 40` keys.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed x.fork y.fork)
    -- The branch starts from Fulu, or it stays on one fork.
    (route : .fusaka ≤ x.fork ∨ y.fork ≤ x.fork)
    -- The increment is positive and at most the upward band, and `high` is the horizon.
    (bands : preset.IncrementWithinUpwardBand) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (i : ValidatorIndex) (v : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- It is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- The quotient is at least 2.
    (quotient : Nat) (two : 2 ≤ quotient)
    -- Each step of the branch, from `m` to `n`, meets guards on the key `w` after it.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[i.toNat]? = some w →
      -- The exit epoch after the step, or the withdrawable epoch before it, is after `high + 1`.
      (high + 1 < w.exitEpoch.toNat ∨
        ∀ u, m.state.validators.data[i.toNat]? = some u → high + 1 < u.withdrawableEpoch.toNat) ∧
      -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing)
    -- The run replays the events of each step that starts at an epoch of at most `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (slack ρn ρd : Nat)
    -- The starting effective balance exceeds the balance by at most the band plus `slack`.
    (start : effectiveAt x i.toNat ≤ actualBalanceAt x i.toNat + (preset.downwardBand + slack))
    -- A step's pass penalties are at most `ρn / ρd` of the effective balance at `m`, rounded down.
    (pass : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ evs, step.balanceEvents = .ok evs →
        (evs.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt m i.toNat / ρd) :
    -- Some `D` plus the pass penalties of `events` equals their penalty, sync and partial debits.
    ∃ D, D + (events.map (penaltyDebit i.toNat)).sum =
          (events.map (floorPenaltyDebit i.toNat)).sum + (events.map (floorPartialDebit i)).sum ∧
      -- The factor is `quotient - 1` times `ρd` less `ρn` per epoch from `x` through `y` inclusive.
      (quotient - 1) * ((ρd - ρn * ((getCurrentEpoch y.state).toNat -
            (getCurrentEpoch x.state).toNat + 1)) *
          -- It scales the balance at `x`, capped at the key's largest effective balance, plus band.
          (min (actualBalanceAt x i.toNat) (maxEffectiveBalanceAtFork preset x.fork v).toNat +
            preset.downwardBand)) ≤
        -- The product is at most `quotient` times `ρd * (balance at y + D + band) + ρn * slack`.
        quotient * (ρd * (actualBalanceAt y i.toNat + D + preset.downwardBand) + ρn * slack) +
          -- The bound also adds `ρd` times the band plus `slack`.
          ρd * (preset.downwardBand + slack) := by
  obtain ⟨-, -, -, -, -, w, found, -, -, -, -, -, potential⟩ :=
    FloorTrace.run_of_le_cap_with_potential shared tail genesis caps delay small within high
      endEpoch i v
      initial (route.elim (fun f => .inl (.inr (Nat.le_trans (by decide : Fork.pectra ≤ .fusaka)
          f))) Or.inr) 0 0 quotient (Nat.zero_le _) (by omega)
      (fun pre step post split w found => by
        obtain ⟨retained, short, quotient_le, noCrossing⟩ := guards pre step post split w found
        exact ⟨retained, ⟨fun _ => short, fun h => absurd h (by simp [unslashed])⟩,
          quotient_le, noCrossing⟩) replayed
  obtain ⟨old, slashed⟩ := potential ρn ρd slack route bands unslashed start pass w found
  refine ⟨nonPassDebt i events, ?_, ?_⟩
  · have := penaltyDebit_le_floor i.toNat events
    unfold nonPassDebt
    omega
  · have fewer : ρd - ρn * ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat + 1) ≤
        ρd - ρn * ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) :=
      Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _
    have spare : ∀ c : Nat, c ≤ ρn * slack → ∀ X Y : Nat,
        (quotient - 1) * X ≤ quotient * (ρd * Y + c) + ρd * (preset.downwardBand + slack) →
        (quotient - 1) * X ≤ quotient * (ρd * Y + ρn * slack) +
          ρd * (preset.downwardBand + slack) := fun c hc X Y h =>
      h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hc _)) _)
    cases hw : w.slashed
    · obtain ⟨-, closed⟩ := old hw
      exact spare _ (by split <;> omega) _ _ ((Nat.mul_le_mul (Nat.sub_le _ _)
        (Nat.mul_le_mul_right _ fewer)).trans ((Nat.mul_le_mul_left _ closed).trans
          (Nat.le_add_right _ _)))
    · rcases slashed hw two with ⟨stale, -⟩ | ⟨-, fresh, -⟩
      · exact spare _ (by split <;> omega) _ _ ((Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ fewer)).trans stale)
      · exact fresh

/-- An initially unslashed key satisfies the floor with one slash and one extra pass allowed. -/
theorem FloorTrace.run_potential_floor_slash
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The branch ends before Gloas.
    (early : y.fork < .glamsterdam)
    -- The branch starts from Fulu, or it stays on one fork.
    (route : .fusaka ≤ x.fork ∨ y.fork ≤ x.fork)
    -- The increment is positive and at most the upward band, and `high` is the horizon.
    (bands : preset.IncrementWithinUpwardBand) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (i : ValidatorIndex) (v : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- It is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- The quotient is at least 2.
    (quotient : Nat) (two : 2 ≤ quotient)
    -- Each step of the branch, from `m` to `n`, meets guards on the key `w` after it.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[i.toNat]? = some w →
      -- The exit epoch after the step, or the withdrawable epoch before it, is after `high + 1`.
      (high + 1 < w.exitEpoch.toNat ∨
        ∀ u, m.state.validators.data[i.toNat]? = some u → high + 1 < u.withdrawableEpoch.toNat) ∧
      -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing)
    -- The run replays the events of each step that starts at an epoch of at most `high + 1`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (slack ρn ρd : Nat)
    -- The starting effective balance exceeds the balance by at most the band plus `slack`.
    (start : effectiveAt x i.toNat ≤ actualBalanceAt x i.toNat + (preset.downwardBand + slack))
    -- A step's pass penalties are at most `ρn / ρd` of the effective balance at `m`, rounded down.
    (pass : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ evs, step.balanceEvents = .ok evs →
        (evs.map (penaltyDebit i.toNat)).sum ≤ ρn * effectiveAt m i.toNat / ρd) :
    -- Some `D` plus the pass penalties of `events` equals their penalty, sync and partial debits.
    ∃ D, D + (events.map (penaltyDebit i.toNat)).sum =
          (events.map (floorPenaltyDebit i.toNat)).sum + (events.map (floorPartialDebit i)).sum ∧
      -- The factor is `quotient - 1` times `ρd` less `ρn` per epoch from `x` through `y` inclusive.
      (quotient - 1) * ((ρd - ρn * ((getCurrentEpoch y.state).toNat -
            (getCurrentEpoch x.state).toNat + 1)) *
          -- It scales the balance at `x`, capped at the key's largest effective balance, plus band.
          (min (actualBalanceAt x i.toNat) (maxEffectiveBalanceAtFork preset x.fork v).toNat +
            preset.downwardBand)) ≤
        -- The product is at most `quotient` times `ρd * (balance at y + D + band) + ρn * slack`.
        quotient * (ρd * (actualBalanceAt y i.toNat + D + preset.downwardBand) + ρn * slack) +
          -- The bound also adds `ρd` times the band plus `slack`.
          ρd * (preset.downwardBand + slack) :=
  FloorTrace.run_potential_floor_slash_any_fork shared tail genesis caps delay
    (registry_small_of_early early) (.inl (Nat.lt_trans early (by decide))) route bands high
    endEpoch i v initial unslashed quotient two guards replayed slack ρn ρd start pass

/-- The per-key accounting trace of a branch, from a floor. -/
private theorem FloorTrace.run_of_le_cap
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas, the registry at `y` has at most `2 ^ 40` keys, and `high` is the horizon.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed x.fork y.fork) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (i : ValidatorIndex) (v : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- It is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- It has an assigned activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The floor is at most the key's largest effective balance at the start.
    (low base quotient : Nat) (low_le : low ≤ (maxEffectiveBalanceAtFork preset x.fork v).toNat)
    -- The quotient of the slash allowance is positive.
    (positive : 0 < quotient)
    -- Each step of the branch, from `m` to `n`, meets guards on the key `w` after it.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[i.toNat]? = some w →
      -- The exit epoch of the key after the step is after `high + 1`.
      high + 1 < w.exitEpoch.toNat ∧
      -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing)
    -- The branch replays its balance events as `events`, at the horizon `high`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- A floor trace leads to `last` from the balance and effective balance at `x`, with no debt.
    ∃ last, FloorTrace low base quotient
        { balance := actualBalanceAt x i.toNat
          debt := 0
          high := effectiveAt x i.toNat
          slashedHigh := none } last ∧
      -- Its balance is the balance at `y`.
      last.balance = actualBalanceAt y i.toNat ∧
      -- Its debt is the penalty, inactivity and sync debits and partial withdrawals of `events`.
      last.debt = (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- Its high-water mark covers the effective balance at `y`.
      effectiveAt y i.toNat ≤ last.high ∧
      -- The key is `w` at `y`.
      ∃ w, y.state.validators.data[i.toNat]? = some w ∧
        -- Its largest effective balance at `y` covers the floor and the high-water mark.
        max low last.high ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat ∧
        -- The trace is marked slashed only if the key ends the branch slashed.
        (if last.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) ∧
        -- Each state `p` on the balance path has a trace to an account `c`.
        ∀ p ∈ tail.balancePath, ∃ c, FloorTrace low base quotient
            { balance := actualBalanceAt x i.toNat
              debt := 0
              high := effectiveAt x i.toNat
              slashedHigh := none } c ∧
          -- Its balance is the balance at `p`, and its debt is at most that of `last`.
          c.balance = actualBalanceAt p i.toNat ∧ c.debt ≤ last.debt ∧
          -- It is marked slashed only if the key ends the branch slashed.
          (if c.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) :=
  -- A sweep or a switch to compounding leaves at least the floor, and the largest only grows.
  --
  -- Each step extends the trace, keeping the carried account.
  FloorTrace.run_of_le_cap_of_route_any_fork shared tail genesis caps delay small within high
    endEpoch i v
    initial unslashed (Or.inl (Or.inl activated)) low base quotient low_le positive
    (fun pre step post split w found => by
      obtain ⟨retained, rest⟩ := guards pre step post split w found
      exact ⟨Or.inl retained, rest⟩) replayed

/-- The per-key accounting trace of a branch, through any slashing of the key. -/
theorem FloorTrace.run
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas, the registry at `y` has at most `2 ^ 40` keys, and `high` is the horizon.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed x.fork y.fork) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (i : ValidatorIndex) (v : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- It is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- It has an assigned activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The floor is at most the effective balance of the key at `x`.
    (low base quotient : Nat) (low_le : low ≤ effectiveAt x i.toNat)
    -- The quotient of the slash allowance is positive.
    (positive : 0 < quotient)
    -- Each step of the branch, from `m` to `n`, meets guards on the key `w` after it.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[i.toNat]? = some w →
      -- The exit epoch of the key after the step is after `high + 1`.
      high + 1 < w.exitEpoch.toNat ∧
      -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing)
    -- The branch replays its balance events as `events`, at the horizon `high`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- A floor trace leads to `last` from the balance and effective balance at `x`, with no debt.
    ∃ last, FloorTrace low base quotient
        { balance := actualBalanceAt x i.toNat
          debt := 0
          high := effectiveAt x i.toNat
          slashedHigh := none } last ∧
      -- Its balance is the balance at `y`.
      last.balance = actualBalanceAt y i.toNat ∧
      -- Its debt is the penalty, inactivity and sync debits and partial withdrawals of `events`.
      last.debt = (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- Its high-water mark covers the effective balance at `y`.
      effectiveAt y i.toNat ≤ last.high ∧
      -- The key is `w` at `y`.
      ∃ w, y.state.validators.data[i.toNat]? = some w ∧
        -- Its largest effective balance at `y` covers the floor and the high-water mark.
        max low last.high ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat ∧
        -- The trace is marked slashed only if the key ends the branch slashed.
        (if last.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) ∧
        -- Each state `p` on the balance path has a trace to an account `c`.
        ∀ p ∈ tail.balancePath, ∃ c, FloorTrace low base quotient
            { balance := actualBalanceAt x i.toNat
              debt := 0
              high := effectiveAt x i.toNat
              slashedHigh := none } c ∧
          -- Its balance is the balance at `p`, and its debt is at most that of `last`.
          c.balance = actualBalanceAt p i.toNat ∧ c.debt ≤ last.debt ∧
          -- It is marked slashed only if the key ends the branch slashed.
          (if c.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0) :=
  -- Each step extends the trace, keeping the carried account.
  FloorTrace.run_of_le_cap shared tail genesis caps delay small within high endEpoch i v initial
    unslashed
    activated low base quotient (low_le.trans (effectiveAt_le_withdrawalMax shared genesis caps
      initial)) positive
    guards replayed

/-- A key that stays unslashed has an unslashed floor trace on the branch, at each of its states. -/
theorem unslashed_floor_run
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas, the registry at `y` has at most `2 ^ 40` keys, and `high` is the horizon.
    (small : .glamsterdam ≤ y.fork → y.state.validators.data.size ≤ 2 ^ 40)
    (within : PqUncrossed x.fork y.fork) (high : Nat)
    -- The branch ends at an epoch of at most `high + 1`.
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (i : ValidatorIndex) (v : Validator)
    -- The key `i` is `v` at `x`.
    (initial : x.state.validators.data[i.toNat]? = some v)
    -- It is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- It has an assigned activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The floor is at most the effective balance of the key at `x`.
    (low base quotient : Nat) (low_le : low ≤ effectiveAt x i.toNat)
    -- The quotient of the slash allowance is positive.
    (positive : 0 < quotient)
    -- Each step of the branch, from `m` to `n`, meets guards on the key `w` after it.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n y),
      (pre.snoc step).append post = tail → ∀ w, n.state.validators.data[i.toNat]? = some w →
      -- Its exit epoch after the step is after `high + 1`.
      w.slashed = false ∧ high + 1 < w.exitEpoch.toNat ∧
      -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing)
    -- The branch replays its balance events as `events`, at the horizon `high`.
    (replayed : tail.balanceEvents high = .ok events) :
    -- A floor trace leads to `last` from the balance and effective balance at `x`, with no debt.
    ∃ last, FloorTrace low base quotient
        { balance := actualBalanceAt x i.toNat
          debt := 0
          high := effectiveAt x i.toNat
          slashedHigh := none } last ∧
      -- Its balance is the balance at `y`.
      last.balance = actualBalanceAt y i.toNat ∧
      -- Its debt is the penalty, inactivity and sync debits and partial withdrawals of `events`.
      last.debt = (events.map (floorPenaltyDebit i.toNat)).sum +
        (events.map (floorPartialDebit i)).sum ∧
      -- Its high-water mark covers the effective balance at `y`.
      effectiveAt y i.toNat ≤ last.high ∧ last.slashedHigh = none ∧
      -- The key is `w` at `y`.
      (∃ w, y.state.validators.data[i.toNat]? = some w ∧
        -- Its largest effective balance at `y` covers the floor and the high-water mark.
        max low last.high ≤ (maxEffectiveBalanceAtFork preset y.fork w).toNat) ∧
      -- Each state `p` on the balance path has a trace to an account `c`.
      ∀ p ∈ tail.balancePath, ∃ c, FloorTrace low base quotient
          { balance := actualBalanceAt x i.toNat
            debt := 0
            high := effectiveAt x i.toNat
            slashedHigh := none } c ∧
        -- Its balance is the balance at `p`, and its debt is at most that of `last`.
        c.balance = actualBalanceAt p i.toNat ∧ c.debt ≤ last.debt ∧ c.slashedHigh = none := by
  have noFlag {account : FloorAccount} {w : Validator} (clean : w.slashed = false)
      (bound : (if account.slashedHigh.isSome then 1 else 0) ≤ (if w.slashed then 1 else 0)) :
      -- It holds no slash mark.
      account.slashedHigh = none := by
    cases flag : account.slashedHigh with
    | none => rfl
    | some value => simp [flag, clean] at bound
  obtain ⟨last, trace, balance, debt, effective, w, final, capped, used, path⟩ :=
    FloorTrace.run shared tail genesis caps delay small within high endEpoch i v initial unslashed
      activated low base quotient low_le positive
      (fun pre step post split w found => (guards pre step post split w found).2) replayed
  -- The key ends the branch unslashed: at `x` itself, or after a step that keeps it clean.
  have clean : w.slashed = false := by
    cases tail with
    | nil =>
      have same := Option.some.inj (initial.symm.trans final)
      subst w
      exact unslashed
    | snoc pre step => exact (guards pre step .nil rfl w final).1
  refine ⟨last, trace, balance, debt, effective, noFlag clean used, ⟨w, final, capped⟩, ?_⟩
  intro p member
  obtain ⟨c, traced, atState, spent, flag⟩ := path p member
  exact ⟨c, traced, atState, spent, noFlag clean flag⟩

private theorem effectiveAt_le_of_not_firstDown
    (tail : Run config checks x y) (none : ¬ FirstDown tail i) :
    effectiveAt x i ≤ effectiveAt y i := by
  have ordered (j : Nat) (before after : ForkedBeaconState preset)
      (one : tail.balancePath[j]? = some before)
      (two : tail.balancePath[j + 1]? = some after) :
      effectiveAt before i ≤ effectiveAt after i := by
    by_contra decrease
    have existsDrop : ∃ j, ∃ before after, tail.balancePath[j]? = some before ∧
        tail.balancePath[j + 1]? = some after ∧ effectiveAt after i < effectiveAt before i :=
      ⟨j, before, after, one, two, by omega⟩
    obtain ⟨before, after, one, two, less⟩ := Nat.find_spec existsDrop
    apply none
    refine ⟨Nat.find existsDrop, before, after, one, two, less, ?_⟩
    intro k u v earlier atU atV
    have absent := Nat.find_min existsDrop earlier
    by_contra bad
    exact absent ⟨u, v, atU, atV, by omega⟩
  have starts : ∃ rest, tail.balancePath = x :: rest := by
    clear none ordered
    induction tail with
    | nil => exact ⟨[], rfl⟩
    | snoc pre step ih =>
      obtain ⟨rest, path⟩ := ih
      exact ⟨rest ++ step.balancePath, by simp [Run.balancePath, path]⟩
  obtain ⟨rest, starts⟩ := starts
  obtain ⟨pre, ends⟩ := Run.balancePath_last tail
  have first : tail.balancePath[0]? = some x := by simp [starts]
  have last : tail.balancePath[pre.length]? = some y := by simp [ends]
  have bound (n : Nat) : ∀ state, tail.balancePath[n]? = some state →
      effectiveAt x i ≤ effectiveAt state i := by
    induction n with
    | zero =>
      intro state atState
      have same := Option.some.inj (first.symm.trans atState)
      subst state
      exact le_rfl
    | succ n ih =>
      intro state atState
      have length : n < tail.balancePath.length := by
        obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp atState
        omega
      have atBefore : tail.balancePath[n]? = some tail.balancePath[n] :=
        List.getElem?_eq_getElem length
      exact (ih _ atBefore).trans (ordered n _ state atBefore atState)
  exact bound _ y last
/-- A drop in two joined lists that share their boundary state lies in one of the two lists. -/
private theorem adjacent_decrease_append
    (left right : List (ForkedBeaconState preset))
    -- The list `left` ends with `middle`.
    (last : left[left.length - 1]? = some middle)
    -- The list `right` starts with `middle`.
    (start : right[0]? = some middle)
    -- Position `j` of the joined list holds `before`.
    (one : (left ++ right)[j]? = some before)
    -- Position `j + 1` holds `after`.
    (two : (left ++ right)[j + 1]? = some after)
    -- The effective balance of the key `i` drops from `before` to `after`.
    (decreases : effectiveAt after i < effectiveAt before i) :
    -- Both positions are in `left`, at the same places.
    (j + 1 < left.length ∧ left[j]? = some before ∧ left[j + 1]? = some after) ∨
      -- Or both are in `right`, shifted by the length of `left`.
      (left.length ≤ j ∧ right[j - left.length]? = some before ∧
        right[j - left.length + 1]? = some after) := by
  by_cases within : j + 1 < left.length
  · exact Or.inl ⟨within, (List.getElem?_append_left (by omega)).symm.trans one,
      (List.getElem?_append_left within).symm.trans two⟩
  · by_cases beyond : left.length ≤ j
    · right
      refine ⟨beyond, (List.getElem?_append_right beyond).symm.trans one, ?_⟩
      have found := (List.getElem?_append_right (l₁ := left) (l₂ := right)
        (i := j + 1) (by omega)).symm.trans two
      have offset : j + 1 - left.length = j - left.length + 1 := by omega
      simpa only [offset] using found
    · have boundary : j + 1 = left.length := by omega
      have atBefore : left[left.length - 1]? = some before := by
        have found :=
            (List.getElem?_append_left (l₂ := right) (by omega : j < left.length)).symm.trans one
        simpa only [← boundary, Nat.add_sub_cancel] using found
      have atAfter : right[0]? = some after := by
        have found := (List.getElem?_append_right (l₁ := left) (l₂ := right)
          (i := j + 1) (by omega)).symm.trans two
        simpa only [boundary, Nat.sub_self] using found
      have equalBefore := Option.some.inj (last.symm.trans atBefore)
      have equalAfter := Option.some.inj (start.symm.trans atAfter)
      rw [← equalBefore, ← equalAfter] at decreases
      exact False.elim (Nat.lt_irrefl _ decreases)
/-- A drop between adjacent states of the balance path of a run lies inside one step. -/
theorem adjacent_decrease_step
    (tail : Run config checks x y)
    -- Position `j` of the balance path of the run holds `before`.
    (one : tail.balancePath[j]? = some before)
    -- Position `j + 1` holds `after`.
    (two : tail.balancePath[j + 1]? = some after)
    -- The effective balance of the key `i` drops from `before` to `after`.
    (decreases : effectiveAt after i < effectiveAt before i) :
    -- There are a step from `m` to `n` and the run `pre` before it.
    ∃ m n, ∃ (pre : Run config checks x m) (step : Step config checks m n),
      -- There are the run `post` after the step and a position `k` in it.
      ∃ (post : Run config checks n y) (k : Nat),
      -- The run is `pre`, then the step, then `post`.
      (pre.snoc step).append post = tail ∧
      -- Position `j` of the path of the run is position `k` of the path of the step.
      j = pre.balancePath.length + k ∧
      -- Positions `k` and `k + 1` of the path of the step hold `before` and `after`.
      step.balancePath[k]? = some before ∧ step.balancePath[k + 1]? = some after := by
  induction tail generalizing j with
  | nil =>
    have impossible := two
    simp [Run.balancePath] at impossible
  | @snoc m n pre step ih =>
    obtain ⟨rest, path⟩ := Run.balancePath_last pre
    have last : pre.balancePath[pre.balancePath.length - 1]? = some m := by
      simp [path]
    have start : step.balancePath[0]? = some m := by
      cases step with
      | block => rfl
      | slot ok =>
        obtain ⟨advanced, advanceOk, _⟩ := bind_ok_iff.mp ok
        simp [Step.balancePath, advanceOk, Except.toOption]
    rcases adjacent_decrease_append pre.balancePath step.balancePath last start one two decreases
        with
      earlier | latest
    · obtain ⟨a, b, head, actual, post, k, split, offset, found, next⟩ := ih earlier.2.1 earlier.2.2
      exact ⟨a, b, head, actual, post.snoc step, k,
        by simp only [Run.append, split], offset, found, next⟩
    · exact ⟨m, n, pre, step, Run.nil, j - pre.balancePath.length,
        rfl, by omega, latest.2.1, latest.2.2⟩
/-- Unless a step crosses into Electra, an effective balance drops in it only in slot processing. -/
theorem step_decrease_of_regime
    -- A step leads from `m` to `n`.
    (step : Step config checks m n)
    -- It starts from Electra, or ends before it.
    (regime : .pectra ≤ m.fork ∨ n.fork < .pectra)
    (within : PqUncrossed m.fork n.fork)
    -- The key `i` is in the registry of `m`.
    (inside : i < m.state.validators.data.size)
    -- Position `k` of the balance path of the step holds `before`.
    (one : step.balancePath[k]? = some before)
    -- Position `k + 1` holds `after`.
    (two : step.balancePath[k + 1]? = some after)
    -- The effective balance of the key drops from `before` to `after`.
    (decreases : effectiveAt after i < effectiveAt before i) :
    -- The step is a slot, with its upgrades.
    ∃ (ok : advanceSlotAcross config checks m = .ok n),
      step = Step.slot ok ∧ ∃ advanced,
        -- The slot of `m`, before the upgrades, gives `advanced`.
        advanceSlot config checks m.state = .ok advanced ∧
        -- It goes from `m` to `advanced`.
        k = 0 ∧ before = m ∧ after = ⟨m.fork, advanced⟩ := by
  cases step with
  | block engine signed due ok =>
    have index : k = 0 := by
      have length := (List.getElem?_eq_some_iff.mp two).1
      simp only [Step.balancePath, List.length_cons, List.length_nil] at length
      omega
    subst k
    simp only [Step.balancePath, List.getElem?_cons_zero, Option.some.injEq] at one
    simp only [Step.balancePath, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at two
    subst before
    subst after
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have kept := effectiveKept_processBlock run.processedOk i inside
    -- The result of the run is the state after the block.
    dsimp only [ApplySignedBlockRun.result] at decreases
    omega
  | slot ok =>
    obtain ⟨advanced, advanceOk, upgraded⟩ := bind_ok_iff.mp ok
    have path : (Step.slot ok).balancePath = [m, ⟨m.fork, advanced⟩, n] := by
      simp [Step.balancePath, advanceOk, Except.toOption]
    have bound : k ≤ 1 := by
      have length := (List.getElem?_eq_some_iff.mp two).1
      rw [path] at length
      simp only [List.length_cons, List.length_nil] at length
      omega
    have zero : k = 0 := by
      by_contra nonzero
      have index : k = 1 := by omega
      rw [path, index] at one two
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at one two
      subst before
      subst after
      have kept : effectiveAt n i = effectiveAt ⟨m.fork, advanced⟩ i := by
        rcases regime with electra | preElectra
        · have target : .pectra ≤ n.fork := Nat.le_trans electra
            (processUpgrades_fork_le (forked := ⟨m.fork, advanced⟩) upgraded)
          have data := processUpgrades_retained_data (s := ⟨m.fork, advanced⟩)
            electra within upgraded target
          simp only [effectiveAt, data]
        · have data := upgrades_validators upgraded preElectra
          simp only [effectiveAt, data]
      omega
    refine ⟨ok, rfl, advanced, advanceOk, zero, ?_, ?_⟩
    · simpa only [path, zero, List.getElem?_cons_zero, Option.some.injEq] using one.symm
    · simpa only [path, zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] using two.symm
/-- A slot that lowers an effective balance ends an epoch and runs its processing. -/
theorem advanceSlot_decrease_last
    {fork : Fork} {s t : BeaconState preset fork}
    -- The slot of `s`, with any epoch processing, gives `t`.
    (ok : advanceSlot config checks s = .ok t)
    -- The effective balance of the key `i` drops from `s` to `t`.
    (decreases : effectiveAt ⟨fork, t⟩ i < effectiveAt ⟨fork, s⟩ i) :
    -- There are a next slot, a state after the slot processing and one after the epoch.
    ∃ next cached epoched,
      -- The next slot is `next`, with no overflow.
      addChecked s.slot 1 = .ok next ∧
      -- The next slot starts an epoch.
      next % preset.SLOTS_PER_EPOCH = 0 ∧
      -- The slot processing of `s` gives `cached`.
      processSlot s = .ok cached ∧
      -- The epoch processing of `cached` gives `epoched`.
      processEpoch config checks cached = .ok epoched ∧
      -- The state `t` is `epoched` at the slot `next`.
      t = { epoched with slot := next } := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨last, epochOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · exact ⟨run.next, run.cached, run.epoched, run.nextOk, last, run.cachedOk, epochOk, rfl⟩
  · obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    simp only [effectiveAt, AdvanceSlotRun.result, same, cachedEq, Nat.lt_irrefl] at decreases
/-- A slot step into an epoch, with no event of the Electra upgrade, records its epoch replay. -/
theorem slot_epoch_events_eq
    {m y : ForkedBeaconState preset}
    -- A slot, with its upgrades, leads from `m` to `y`.
    (ok : advanceSlotAcross config checks m = .ok y)
    {cached middle advanced : BeaconState preset m.fork} {next : Slot}
    {events : List (BalanceEvent preset)}
    -- The slot processing of `m` gives `cached`.
    (cachedOk : processSlot m.state = .ok cached)
    -- The next slot is `next`, with no overflow.
    (nextOk : addChecked m.state.slot 1 = .ok next)
    -- The next slot starts an epoch.
    (last : next % preset.SLOTS_PER_EPOCH = 0)
    -- The replay of the epoch passes of `cached` ends at `middle` with `events`.
    (replayed : epochBalanceReplay (config := config) (checks := checks) cached =
      .ok (middle, events))
    -- The slot of `m`, with its epoch processing, gives `advanced`.
    (advancedOk : advanceSlot config checks m.state = .ok advanced)
    -- The slot step records no event of the upgrade into Electra.
    (noCrossing : ∀ found, (Step.slot ok).balanceEvents = .ok found →
      ∀ e ∈ found, e.source ≠ .crossing) :
    -- The balance events of the slot step are those of the epoch replay.
    (Step.slot ok).balanceEvents = .ok events := by
  obtain ⟨actual, advance, upgrades⟩ := bind_ok_iff.mp ok
  have same : actual = advanced := Except.ok.inj (advance.symm.trans advancedOk)
  subst actual
  obtain ⟨crossings, crossed, _bounded⟩ := upgradeBalanceReplay_bounded upgrades
  have checked : liftAccessor (liftArith (addChecked m.state.slot 1)) =
      (Except.ok next : Except TransitionError Slot) := by
    simp [nextOk, liftArith, liftAccessor, Except.mapError]
  have full := Step.balanceEvents_epoch_slot ok cachedOk checked last replayed advancedOk crossed
  have empty : crossings = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro e member
    exact noCrossing _ full e (List.mem_append_right events member)
      (upgradeBalanceReplay_crossing crossed e member))
  simpa only [empty, List.append_nil] using full
private theorem effectiveKept_epoch_replay_middle
    {fork : Fork} {s t middle : BeaconState preset fork}
    (ok : processEpoch config checks s = .ok t)
    (replayed : epochBalanceReplay (config := config) (checks := checks) s =
      .ok (middle, events)) : EffectiveKept s middle := by
  obtain ⟨actual, updated, recorded, replay, _update, _validators, _balances, processed⟩ :=
    epochBalanceReplay_result_before s t ok
  have same := Except.ok.inj (replay.symm.trans replayed)
  have stateEq : actual = middle := congrArg Prod.fst same
  subst actual
  exact effectiveKept_epochBeforePayments processed
/-- The epoch passes before the effective-balance updates keep every effective balance capped. -/
private theorem capped_epoch_replay_middle
    {fork : Fork} {s t middle : BeaconState preset fork}
    -- The epoch processing of `s` gives `t`.
    (ok : processEpoch config checks s = .ok t)
    -- The replay of the epoch passes ends at `middle`, before the effective-balance updates.
    (replayed : epochBalanceReplay (config := config) (checks := checks) s =
      .ok (middle, events))
    -- Each effective balance of `s` is at most the largest of its key.
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork v) :
    -- Each effective balance of `middle` is at most the largest of its key.
    ∀ v ∈ middle.validators.data,
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset fork v := by
  obtain ⟨actual, updated, recorded, replay, _update, _validators, _balances, processed⟩ :=
    epochBalanceReplay_result_before s t ok
  have same := Except.ok.inj (replay.symm.trans replayed)
  have stateEq : actual = middle := congrArg Prod.fst same
  subst actual
  exact capped_epochBeforePayments processed capped
private theorem slot_replay_middle_effective
    {fork : Fork} {s cached epoched middle : BeaconState preset fork}
    (cachedOk : processSlot s = .ok cached)
    (epochOk : processEpoch config checks cached = .ok epoched)
    (replayed : epochBalanceReplay (config := config) (checks := checks) cached =
      .ok (middle, events)) : EffectiveKept s middle := by
  have kept := effectiveKept_epoch_replay_middle epochOk replayed
  have same : cached.validators = s.validators := by
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    rfl
  intro i inside
  have valid : i < cached.validators.data.size := by simpa only [same] using inside
  simpa only [effectiveAt, same] using kept i valid
/-- Before the updates of an epoch, a reachable key's effective balance is whole and capped. -/
private theorem reachable_replay_middle_bounds
    {g outer : ForkedBeaconState preset}
    -- The shared run leads from `g` to `outer`.
    (shared : Run config checks g outer)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- Each cap is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    {cached epoched middle : BeaconState preset outer.fork}
    -- The slot processing of `outer` gives `cached`.
    (cachedOk : processSlot outer.state = .ok cached)
    -- The epoch processing of `cached` gives `epoched`.
    (epochOk : processEpoch config checks cached = .ok epoched)
    -- The replay of the epoch passes ends at `middle`, before the effective-balance updates.
    (replayed : epochBalanceReplay (config := config) (checks := checks) cached =
      .ok (middle, events))
    -- The key `i` is in the registry of `outer`.
    (inside : i < outer.state.validators.data.size)
    -- At `middle`, the key is `v`.
    (found : middle.validators.data[i]? = some v) :
    -- The effective balance of `v` is a whole number of increments.
    v.effectiveBalance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 ∧
      -- It is at most the key's largest effective balance.
      v.effectiveBalance ≤ maxEffectiveBalanceAtFork preset outer.fork v := by
  have same : cached.validators = outer.state.validators := by
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    rfl
  have originalCaps := shared.effectiveBalance_capped genesis caps
  have middleCaps := capped_epoch_replay_middle epochOk replayed
    (by simpa only [same] using originalCaps)
  refine ⟨?_, middleCaps v (Array.mem_of_getElem? found)⟩
  have kept := slot_replay_middle_effective cachedOk epochOk replayed i inside
  have original := reachable_effective_alignment shared genesis aligned
    outer.state.validators.data[i] (by simp)
  have originalRead := Array.getElem?_eq_getElem inside
  simp only [effectiveAt, found, originalRead, Option.map_some, Option.getD_some] at kept
  rw [kept]
  exact original
theorem effective_update_input_reads
    {fork : Fork} {middle updated : BeaconState preset fork}
    (update : processEffectiveBalanceUpdates middle = .ok updated)
    (inside : i < middle.validators.data.size) :
    ∃ v amount, middle.validators.data[i]? = some v ∧
      middle.balances.data[i]? = some amount := by
  obtain ⟨amount, read⟩ :=
    processEffectiveBalanceUpdates_owned update (Array.getElem?_eq_getElem inside)
  exact ⟨middle.validators.data[i], amount, Array.getElem?_eq_getElem inside, read⟩
/-- An update that lowers an effective balance finds the key and its balance in its input. -/
private theorem effective_update_decrease_reads
    {fork : Fork} {s middle updated : BeaconState preset fork}
    -- Each key of `s` keeps its effective balance at `middle`.
    (kept : EffectiveKept s middle)
    -- The effective-balance updates turn `middle` into `updated`.
    (update : processEffectiveBalanceUpdates middle = .ok updated)
    -- The key `i` is in the registry of `s`.
    (inside : i < s.validators.data.size)
    -- Its effective balance after the updates is below the one at `s`.
    (decreases : effectiveAt ⟨fork, updated⟩ i < effectiveAt ⟨fork, s⟩ i) :
    -- At `middle`, the key is some `v`.
    ∃ v amount, middle.validators.data[i]? = some v ∧
      -- At `middle`, its balance is some `amount`.
      middle.balances.data[i]? = some amount := by
  have preserved := kept i inside
  have valid : i < middle.validators.data.size := by
    by_contra missing
    have absent : middle.validators.data[i]? = none :=
      Array.getElem?_eq_none (by omega)
    have zero : effectiveAt ⟨fork, middle⟩ i = 0 := by
      simp only [effectiveAt, absent, Option.map_none, Option.getD_none]
    rw [zero] at preserved
    omega
  exact effective_update_input_reads update valid
/-- An update that lowers an effective balance applies hysteresis to the key it reads. -/
private theorem effective_update_decrease_at
    {fork : Fork} {s middle updated : BeaconState preset fork}
    -- Each key of `s` keeps its effective balance at `middle`.
    (kept : EffectiveKept s middle)
    -- The effective-balance updates turn `middle` into `updated`.
    (update : processEffectiveBalanceUpdates middle = .ok updated)
    -- At `middle`, the key `i` is `v`.
    (found : middle.validators.data[i]? = some v)
    -- At `middle`, its balance is `amount`.
    (balance : middle.balances.data[i]? = some amount)
    -- The key is in the registry of `s`.
    (inside : i < s.validators.data.size)
    -- Its effective balance after the updates is below the one at `s`.
    (decreases : effectiveAt ⟨fork, updated⟩ i < effectiveAt ⟨fork, s⟩ i) :
    -- There is a new effective balance `effective`.
    ∃ effective,
      -- After the updates, the key is `v` with the effective balance `effective`.
      updated.validators.data[i]? = some { v with effectiveBalance := effective } ∧
      -- The rule of hysteresis, under the key's largest effective balance, gives `effective`.
      updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset fork v)
        amount v.effectiveBalance = .ok effective ∧
      -- The new effective balance is below the old one.
      effective < v.effectiveBalance ∧
      -- The old one is the effective balance at `s`.
      v.effectiveBalance.toNat = effectiveAt ⟨fork, s⟩ i := by
  obtain ⟨effective, after, computed⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq update found balance
  have before := kept i inside
  simp only [effectiveAt, found, Option.map_some, Option.getD_some] at before
  have lower : effective.toNat < v.effectiveBalance.toNat := by
    simpa only [effectiveAt, after, Option.map_some, Option.getD_some, ← before] using decreases
  exact ⟨effective, after, computed, UInt64.lt_iff_toNat_lt.mpr lower, before⟩
/-- An update that lowers an effective balance reads the key and balance and applies hysteresis. -/
private theorem effective_update_decrease_witness
    {fork : Fork} {s middle updated : BeaconState preset fork}
    -- Each key of `s` keeps its effective balance at `middle`.
    (kept : EffectiveKept s middle)
    -- The effective-balance updates turn `middle` into `updated`.
    (update : processEffectiveBalanceUpdates middle = .ok updated)
    -- The key `i` is in the registry of `s`.
    (inside : i < s.validators.data.size)
    -- Its effective balance after the updates is below the one at `s`.
    (decreases : effectiveAt ⟨fork, updated⟩ i < effectiveAt ⟨fork, s⟩ i) :
    -- There are a key `v`, a balance `amount` and a new effective balance `effective`.
    ∃ v amount effective,
      -- At `middle`, the key is `v`.
      middle.validators.data[i]? = some v ∧
      -- At `middle`, its balance is `amount`.
      middle.balances.data[i]? = some amount ∧
      -- After the updates, the key is `v` with the effective balance `effective`.
      updated.validators.data[i]? = some { v with effectiveBalance := effective } ∧
      -- The rule of hysteresis, under the key's largest effective balance, gives `effective`.
      updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset fork v)
        amount v.effectiveBalance = .ok effective ∧
      -- The new effective balance is below the old one.
      effective < v.effectiveBalance ∧
      -- The old one is the effective balance at `s`.
      v.effectiveBalance.toNat = effectiveAt ⟨fork, s⟩ i := by
  obtain ⟨v, amount, found, balance⟩ :=
    effective_update_decrease_reads kept update inside decreases
  obtain ⟨effective, after, scalar, lower, before⟩ :=
    effective_update_decrease_at kept update found balance inside decreases
  exact ⟨v, amount, effective, found, balance, after, scalar, lower, before⟩
private theorem scalar_decrease_gap {largest amount old effective : Gwei}
    (aligned : old.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (capped : old ≤ largest)
    (computed : updatedEffectiveBalance preset largest amount old = .ok effective)
    (lower : effective < old) :
    preset.downwardBand < old.toNat - amount.toNat := by
  have lowerNat := UInt64.lt_iff_toNat_lt.mp lower
  have cappedNat := UInt64.le_iff_toNat_le.mp capped
  rcases updatedEffectiveBalance_split computed with ⟨same, _⟩ | ⟨rounded, down | up⟩
  · subst effective
    omega
  · omega
  · have below : old.toNat ≤ amount.toNat := by omega
    have quotient : old.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
        amount.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat := Nat.div_le_div_right below
    have product := Nat.mul_le_mul_right preset.EFFECTIVE_BALANCE_INCREMENT.toNat quotient
    rw [Nat.mul_comm (old.toNat / _), Nat.mul_comm (amount.toNat / _)] at product
    have oldDiv := Nat.mod_add_div old.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    have amountDiv := Nat.mod_add_div amount.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    have roundedNat := toNat_rounded (preset := preset) (balance := amount)
    have roundedLower : old ≤ amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT := by
      rw [UInt64.le_iff_toNat_le, roundedNat]
      omega
    have resultLower : old ≤ effective := by
      rw [rounded, UInt64.min_def]
      split
      · exact roundedLower
      · exact capped
    exact False.elim (by have := UInt64.le_iff_toNat_le.mp resultLower; omega)
/-- A reachable key's effective balance drops only when its balance falls past the downward band. -/
theorem reachable_update_decrease_gap
    {g outer : ForkedBeaconState preset}
    -- The shared run leads from `g` to `outer`.
    (shared : Run config checks g outer)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- Each cap is a whole number of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    {cached epoched middle updated : BeaconState preset outer.fork}
    -- The slot processing of `outer` gives `cached`.
    (cachedOk : processSlot outer.state = .ok cached)
    -- The epoch processing of `cached` gives `epoched`.
    (epochOk : processEpoch config checks cached = .ok epoched)
    -- The replay of the epoch passes ends at `middle`, before the effective-balance updates.
    (replayed : epochBalanceReplay (config := config) (checks := checks) cached =
      .ok (middle, events))
    -- The effective-balance updates turn `middle` into `updated`.
    (update : processEffectiveBalanceUpdates middle = .ok updated)
    -- The key `i` is in the registry of `outer`.
    (inside : i < outer.state.validators.data.size)
    -- Its effective balance after the updates is below the one at `outer`.
    (decreases : effectiveAt ⟨outer.fork, updated⟩ i < effectiveAt outer i) :
    -- There are a key `v`, a balance `amount` and a new effective balance `effective`.
    ∃ v amount effective,
      -- At `middle`, the key is `v`.
      middle.validators.data[i]? = some v ∧
      -- At `middle`, its balance is `amount`.
      middle.balances.data[i]? = some amount ∧
      -- After the updates, the key is `v` with the effective balance `effective`.
      updated.validators.data[i]? = some { v with effectiveBalance := effective } ∧
      -- The rule of hysteresis, under the key's largest effective balance, gives `effective`.
      updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset outer.fork v)
        amount v.effectiveBalance = .ok effective ∧
      -- The new effective balance is below the old one.
      effective < v.effectiveBalance ∧
      -- The old one is the effective balance at `outer`.
      v.effectiveBalance.toNat = effectiveAt outer i ∧
      -- The balance is more than the downward band below the old effective balance.
      preset.downwardBand < v.effectiveBalance.toNat - amount.toNat := by
  have kept := slot_replay_middle_effective cachedOk epochOk replayed
  obtain ⟨v, amount, effective, found, balance, after, scalar, lower, before⟩ :=
    effective_update_decrease_witness kept update inside decreases
  obtain ⟨whole, capped⟩ := reachable_replay_middle_bounds shared genesis caps aligned
    cachedOk epochOk replayed inside found
  exact ⟨v, amount, effective, found, balance, after, scalar, lower, before,
    scalar_decrease_gap whole capped scalar lower⟩
/-- With no drop before a position inside a step, the balance path before that step has no drop. -/
theorem noEarlier_of_localized_decrease
    -- The branch `tail` leads from `x` to `y`, and the run `pre` from `x` to `m`.
    (tail : Run config checks x y) (pre : Run config checks x m)
    -- A step leads from `m` to `n`, and the run `post` from `n` to `y`.
    (step : Step config checks m n) (post : Run config checks n y)
    -- The branch is `pre`, then the step from `m` to `n`, then `post`.
    (split : (pre.snoc step).append post = tail)
    -- Position `j` of the balance path of the branch is position `k` of the path of the step.
    (offset : j = pre.balancePath.length + k)
    -- The effective balance of the key does not drop between adjacent states before position `j`.
    (ordered : ∀ q u v, q < j → tail.balancePath[q]? = some u →
      tail.balancePath[q + 1]? = some v → effectiveAt u i ≤ effectiveAt v i) :
    -- It does not drop between any adjacent states of the balance path of `pre`.
    ∀ q u v, pre.balancePath[q]? = some u → pre.balancePath[q + 1]? = some v →
      effectiveAt u i ≤ effectiveAt v i := by
  have path := Run.balancePath_append (pre.snoc step) post
  rw [split, Run.balancePath, List.append_assoc] at path
  intro q u v one two
  have within : q + 1 < pre.balancePath.length := (List.getElem?_eq_some_iff.mp two).1
  apply ordered q u v (by omega)
  · rw [path, List.getElem?_append_left (by omega)]
    exact one
  · rw [path, List.getElem?_append_left within]
    exact two
/-- A key whose balance and debt keep a floor loses at most its slack, the debt and an increment. -/
theorem effective_loss_le_of_floor
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The increment of effective balance is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The key is `v` at `x`.
    (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The key has an assigned activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (debt : Nat)
    -- At each state on the balance path, the balance plus `debt` stays at or above a lower bound.
    (floor : ∀ p ∈ tail.balancePath,
      -- That bound is the smaller of the key's effective balance and balance at `x`.
      min (effectiveAt x i) (actualBalanceAt x i) ≤ actualBalanceAt p i + debt) :
    -- The effective balance at `x` is at most the one at `y` plus its slack at `x` and `debt`.
    effectiveAt x i ≤ effectiveAt y i + (effectiveAt x i - actualBalanceAt x i) + debt +
      -- The bound adds one increment if the effective balance drops on the branch.
      (if FirstDown tail i then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0) := by
  by_cases drop : FirstDown tail i
  · have bound := effective_loss_le_of_routed_floor shared tail genesis caps increment
      v found activated debt floor
    simp only [drop, ↓reduceIte]
    omega
  · have bound := effectiveAt_le_of_not_firstDown tail drop
    simp only [drop, ↓reduceIte]
    omega
/-- A key with unslashed traces on the branch loses at most its slack, the debt and an increment. -/
theorem effective_loss_le_of_unslashed_traces
    -- The shared run leads from `g` to `x`, and the branch from `x` to `y`.
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The increment of effective balance is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The key is `v` at `x`.
    (v : Validator) (found : x.state.validators.data[i]? = some v)
    -- The key has an assigned activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (debt base quotient : Nat)
    -- Each state `p` on the balance path has a trace to an account `c`.
    (traces : ∀ p ∈ tail.balancePath, ∃ c,
      -- The floor is the smaller of the effective balance and the balance at `x`.
      FloorTrace (min (effectiveAt x i) (actualBalanceAt x i)) base quotient
        { balance := actualBalanceAt x i, debt := 0, high := effectiveAt x i, slashedHigh := none }
            c ∧
      -- The account has the balance at `p`, and a debt of at most `debt`.
      c.balance = actualBalanceAt p i ∧ c.debt ≤ debt ∧
        -- It holds no slash mark.
        c.slashedHigh = none) :
    -- The effective balance at `x` is at most the one at `y`, the slack at `x` and `debt`.
    effectiveAt x i ≤ effectiveAt y i + (effectiveAt x i - actualBalanceAt x i) + debt +
      -- The bound adds one increment if the effective balance drops on the branch.
      (if FirstDown tail i then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0) :=
  effective_loss_le_of_floor shared tail genesis caps increment v found activated debt
    fun p member => by
      obtain ⟨c, trace, balance, used, clean⟩ := traces p member
      have lower := FloorTrace.unslashed_balance_floor trace (by dsimp only; omega) clean
      rw [balance] at lower
      omega
/-- Up to a selected stop, an unslashed key loses at most its slack, debits and an increment. -/
private theorem Stop.selected_effective_loss
    -- The stop of the key on the branch is the state before the step that charges its exit.
    {tail : Run config checks x y} (stop : Stop tail i.toNat)
    -- The stop selects the charge `c`.
    (chosen : stop.charge = some c)
    -- The shared run leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The increment of effective balance is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas, the registry at the stop has at most `2 ^ 40` keys.
    (small : .glamsterdam ≤ stop.state.fork →
      stop.state.state.validators.data.size ≤ 2 ^ 40) (within : PqUncrossed x.fork stop.state.fork)
    -- The key is `v` at `x`.
    (v w : Validator) (initial : x.state.validators.data[i.toNat]? = some v)
    -- The key is `w` at the stop.
    (final : stop.state.state.validators.data[i.toNat]? = some w)
    -- The key is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- The key is unslashed at the stop.
    (clean : w.slashed = false)
    -- The key has an assigned activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The stop is at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch stop.state.state).toNat ≤ high + 1)
    -- The run up to the stop replays its balance events as `events`, at the horizon `high`.
    (replayed : stop.pre.balanceEvents high = .ok events)
    -- The slash allowance has a base and a positive quotient.
    (base quotient : Nat) (positive : 0 < quotient)
    -- Each step of the run up to the stop meets three guards.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n stop.state),
      (pre.snoc step).append post = stop.pre →
      -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing) :
    -- The effective balance at `x` is at most the one at the stop, with three terms added.
    effectiveAt x i.toNat ≤ effectiveAt stop.state i.toNat +
      -- The first term is the slack of the effective balance over the balance at `x`.
      (effectiveAt x i.toNat - actualBalanceAt x i.toNat) +
      -- The second is the penalty, inactivity and sync debits and the partial withdrawals.
      ((events.map (floorPenaltyDebit i.toNat)).sum + (events.map (floorPartialDebit i)).sum) +
      -- The third is one increment if the effective balance drops on the run up to the stop.
      (if FirstDown stop.pre i.toNat then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0) := by
  obtain ⟨localReplay, exits⟩ :=
    stop.selected_local_replay chosen caps twoSlots endpoint replayed
  have localGuards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n stop.state),
      (pre.snoc step).append post = stop.pre → ∀ u,
      n.state.validators.data[i.toNat]? = some u →
      u.slashed = false ∧ (getCurrentEpoch stop.state.state).toNat + 1 < u.exitEpoch.toNat ∧
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing := by
    intro m n pre step post split u found
    obtain ⟨short, quotientBound, noCrossing⟩ := guards pre step post split
    have unmarked : u.slashed = false := by
      cases flag : u.slashed with
      | false => rfl
      | true =>
        obtain ⟨last, located, marked⟩ := post.slashedPersistence i.toNat u found flag
        have same := Option.some.inj (located.symm.trans final)
        subst last
        simp [clean] at marked
    exact ⟨unmarked, exits post u found, short, quotientBound, noCrossing⟩
  obtain ⟨last, _, _, debt, _, _, _, path⟩ := unslashed_floor_run shared stop.pre
    genesis caps delay small within
    (getCurrentEpoch stop.state.state).toNat (by omega)
    i v initial unslashed activated (min (effectiveAt x i.toNat) (actualBalanceAt x i.toNat))
    base quotient (Nat.min_le_left _ _) positive localGuards localReplay
  apply effective_loss_le_of_unslashed_traces shared stop.pre genesis caps increment
    v initial activated _ base quotient
  simpa only [debt] using path
theorem Stop.clean_read_of_endpoint
    {tail : Run config checks x y} (stop : Stop tail i)
    (v w : Validator) (initial : x.state.validators.data[i]? = some v)
    (final : y.state.validators.data[i]? = some w) (clean : w.slashed = false) :
    ∃ u, stop.state.state.validators.data[i]? = some u ∧ u.slashed = false := by
  -- The registry only grows, so the key has an entry at the stop.
  have inside := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp initial).1
    stop.pre.validators_size_le
  obtain ⟨u, found⟩ : ∃ u, stop.state.state.validators.data[i]? = some u :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  refine ⟨u, found, ?_⟩
  cases flag : u.slashed with
  | false => rfl
  | true =>
    obtain ⟨last, located, marked⟩ := stop.post.slashedPersistence i u found flag
    have same := Option.some.inj (located.symm.trans final)
    subst last
    simp [clean] at marked
/-- A stopped key loses at most its selected charge and debits. -/
theorem Stop.selected_charge_loss_of_small
    -- The stop of the key on the branch is the state before the step that charges its exit.
    {tail : Run config checks x y} (stop : Stop tail i.toNat)
    -- The stop selects the charge `c`, whose amount is the effective balance at the stop.
    (chosen : stop.charge = some c)
    -- The shared run leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The increment of effective balance is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- From Gloas, the registry at the stop has at most `2 ^ 40` keys.
    (small : .glamsterdam ≤ stop.state.fork →
      stop.state.state.validators.data.size ≤ 2 ^ 40) (within : PqUncrossed x.fork stop.state.fork)
    -- The key is `v` at `x`.
    (v w : Validator) (initial : x.state.validators.data[i.toNat]? = some v)
    -- The key is `w` at `y`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- The key is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- The key is unslashed at `y`.
    (clean : w.slashed = false)
    -- The key has an assigned activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The stop is at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch stop.state.state).toNat ≤ high + 1)
    -- The run up to the stop replays its balance events as `events`, at the horizon `high`.
    (replayed : stop.pre.balanceEvents high = .ok events)
    -- The slash allowance has a base and a positive quotient.
    (base quotient : Nat) (positive : 0 < quotient)
    -- Each step of the run up to the stop meets three guards.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n stop.state),
      (pre.snoc step).append post = stop.pre →
      -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing) :
    -- The effective balance at `x` is at most the charge plus its slack over the balance there.
    effectiveAt x i.toNat ≤ c.amount + (effectiveAt x i.toNat - actualBalanceAt x i.toNat) +
      -- The bound adds the penalty, inactivity and sync debits and the partial withdrawals.
      ((events.map (floorPenaltyDebit i.toNat)).sum + (events.map (floorPartialDebit i)).sum) +
      -- It adds one increment if the effective balance drops on the run up to the stop.
      (if FirstDown stop.pre i.toNat then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0) := by
  obtain ⟨u, found, unmarked⟩ := stop.clean_read_of_endpoint v w initial final clean
  have bound := stop.selected_effective_loss chosen shared genesis caps increment twoSlots
    delay small within v u initial found unslashed unmarked activated endpoint replayed
    base quotient positive guards
  have selected := stop.selected
  rw [chosen] at selected
  rwa [← selected.2.2.1] at bound
/-- A stopped key that ends unslashed loses at most its selected charge and debits, before Gloas. -/
theorem Stop.selected_charge_loss
    -- The stop of the key on the branch is the state before the step that charges its exit.
    {tail : Run config checks x y} (stop : Stop tail i.toNat)
    -- The stop selects the charge `c`, whose amount is the effective balance at the stop.
    (chosen : stop.charge = some c)
    -- The shared run leads from `g` to `x`.
    (shared : Run config checks g x)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps of effective balance.
    (caps : CapOrder preset)
    -- The increment of effective balance is positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The stop is before Gloas.
    (early : stop.state.fork < .glamsterdam)
    -- The key is `v` at `x`.
    (v w : Validator) (initial : x.state.validators.data[i.toNat]? = some v)
    -- The key is `w` at `y`.
    (final : y.state.validators.data[i.toNat]? = some w)
    -- The key is unslashed at `x`.
    (unslashed : v.slashed = false)
    -- The key is unslashed at `y`.
    (clean : w.slashed = false)
    -- The key has an assigned activation epoch.
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    -- The stop is at an epoch of at most `high + 1`.
    (endpoint : (getCurrentEpoch stop.state.state).toNat ≤ high + 1)
    -- The run up to the stop replays its balance events as `events`, at the horizon `high`.
    (replayed : stop.pre.balanceEvents high = .ok events)
    -- The slash allowance has a base and a positive quotient.
    (base quotient : Nat) (positive : 0 < quotient)
    -- Each step of the run up to the stop meets three guards.
    (guards : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (post : Run config checks n stop.state),
      (pre.snoc step).append post = stop.pre →
      -- The step starts before the delayed penalty of any slashing from `x` on can fall due.
      (getCurrentEpoch m.state).toNat < (getCurrentEpoch x.state).toNat +
        preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat -
          (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat ∧
      -- The quotient is at most the minimum slashing penalty quotient at the fork of `m`.
      quotient ≤ (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ∧
      -- The step records no event of the upgrade into Electra.
      ∀ events, step.balanceEvents = .ok events → ∀ e ∈ events, e.source ≠ .crossing) :
    -- The effective balance at `x` is at most the charge plus its slack over the balance there.
    effectiveAt x i.toNat ≤ c.amount + (effectiveAt x i.toNat - actualBalanceAt x i.toNat) +
      -- The bound adds the penalty, inactivity and sync debits and the partial withdrawals.
      ((events.map (floorPenaltyDebit i.toNat)).sum + (events.map (floorPartialDebit i)).sum) +
      -- It adds one increment if the effective balance drops on the run up to the stop.
      (if FirstDown stop.pre i.toNat then preset.EFFECTIVE_BALANCE_INCREMENT.toNat else 0) :=
  stop.selected_charge_loss_of_small chosen shared genesis caps increment twoSlots delay
    (registry_small_of_early early) (.inl (Nat.lt_trans early (by decide))) v w initial final
    unslashed clean activated endpoint replayed
    base quotient positive guards

end RunContracts

end

end EthLib.Consensus.DirectSafety.Apriori.Internal
