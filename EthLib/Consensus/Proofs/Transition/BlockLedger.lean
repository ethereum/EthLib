module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.Operations
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.EpochReads
public import EthLib.Consensus.Proofs.Transition.Totality.FlagsActive
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
public import EthLib.Consensus.Proofs.Transition.ParticipationFlagsKept
public import EthLib.Consensus.Proofs.Transition.SlashedPersistence
public import EthLib.Consensus.Proofs.Transition.BlockRewards
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.Requests
public import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
public import EthLib.Consensus.Proofs.Transition.WithdrawalAmounts
public import EthLib.Consensus.Proofs.Transition.Withdrawals
public import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
public import EthLib.Consensus.Proofs.Participation

/-!
# The balance ledger of a block

A ledger reads how the balances move from one state to another, validator by validator.

Each step of a block moves the balances within a ledger.

From Gloas the payload of the parent runs first.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

namespace BlockLedger

/-! ## The balance ledger of a block -/

/-- How the balances move from one state to another, read at each validator.

- A balance rises by at most its participant sync amount and its other credits.
- Off the paid and converted validators, a balance falls by at most the sum of two amounts.
- A converted validator falls only to the activation balance, and then rises by its credits.
- Off the converted validators, whether the credentials compound stays.
- A converted validator did not compound before, and compounds after.

The two amounts of a fall are the participant sync amount and the slashing penalty. -/
structure Ledger {fork : Fork} (s t : BeaconState preset fork)
    (paid conv : Finset ValidatorIndex) (sync other slash : ValidatorIndex → ℕ) : Prop where
  -- A balance rises by at most its participant sync amount and its other credits.
  up : ∀ v, actualBalanceAt ⟨fork, t⟩ v.toNat ≤
    actualBalanceAt ⟨fork, s⟩ v.toNat + sync v + other v
  -- Off the paid and converted validators, a balance falls by at most the sum of two amounts.
  --
  -- These are its participant sync amount and its slashing penalty.
  down : ∀ v, v ∉ paid → v ∉ conv →
    actualBalanceAt ⟨fork, s⟩ v.toNat ≤ actualBalanceAt ⟨fork, t⟩ v.toNat + sync v + slash v
  -- A converted validator rises from the activation balance by its credits.
  converted : ∀ v ∈ conv, actualBalanceAt ⟨fork, t⟩ v.toNat ≤
    preset.MIN_ACTIVATION_BALANCE.toNat + sync v + other v
  -- A converted validator falls only to the activation balance.
  lowered : ∀ v ∈ conv, v ∉ paid → min (actualBalanceAt ⟨fork, s⟩ v.toNat)
      preset.MIN_ACTIVATION_BALANCE.toNat ≤ actualBalanceAt ⟨fork, t⟩ v.toNat + sync v + slash v
  -- Off the converted validators, whether the credentials compound stays.
  kept : ∀ (v : ValidatorIndex) validator, v ∉ conv → s.validators.data[v.toNat]? = some validator →
    ∃ later, t.validators.data[v.toNat]? = some later ∧
      hasCompoundingWithdrawalCredential later = hasCompoundingWithdrawalCredential validator
  -- A converted validator did not compound before.
  fresh : ∀ v ∈ conv, ∀ validator, s.validators.data[v.toNat]? = some validator →
    hasCompoundingWithdrawalCredential validator = false
  -- A converted validator compounds after.
  switched : ∀ v ∈ conv, ∃ later, t.validators.data[v.toNat]? = some later ∧
    hasCompoundingWithdrawalCredential later = true

theorem Ledger.trans {fork : Fork} {s u t : BeaconState preset fork}
    {paid conv paid' conv' : Finset ValidatorIndex} {sync other slash sync' other' slash' :
      ValidatorIndex → ℕ}
    (one : Ledger s u paid conv sync other slash)
    (two : Ledger u t paid' conv' sync' other' slash') :
    Ledger s t (paid ∪ paid') (conv ∪ conv') (sync + sync') (other + other') (slash + slash') where
  up v := by have := one.up v; have := two.up v; simp only [Pi.add_apply]; omega
  down v notPaid notConv := by
    simp only [Finset.mem_union, not_or] at notPaid notConv
    have := one.down v notPaid.1 notConv.1
    have := two.down v notPaid.2 notConv.2
    simp only [Pi.add_apply]; omega
  converted v member := by
    simp only [Pi.add_apply]
    rcases Finset.mem_union.mp member with first | second
    · have := one.converted v first; have := two.up v; omega
    · have := two.converted v second; omega
  lowered v member notPaid := by
    simp only [Pi.add_apply]
    simp only [Finset.mem_union, not_or] at notPaid
    -- No validator is converted twice: the first conversion makes it compound.
    have apart : v ∈ conv → v ∉ conv' := by
      intro first second
      obtain ⟨later, found, compounds⟩ := one.switched v first
      rw [two.fresh v second later found] at compounds
      cases compounds
    rcases Finset.mem_union.mp member with first | second
    · have := one.lowered v first notPaid.1
      have := two.down v notPaid.2 (apart first)
      omega
    · have first : v ∉ conv := fun first => apart first second
      have := one.down v notPaid.1 first
      have := two.lowered v second notPaid.2
      omega
  kept v validator notConv found := by
    simp only [Finset.mem_union, not_or] at notConv
    obtain ⟨middle, middleFound, same⟩ := one.kept v validator notConv.1 found
    obtain ⟨later, laterFound, same'⟩ := two.kept v middle notConv.2 middleFound
    exact ⟨later, laterFound, same'.trans same⟩
  fresh v member validator found := by
    rcases Finset.mem_union.mp member with first | second
    · exact one.fresh v first validator found
    · by_cases converted : v ∈ conv
      · exact one.fresh v converted validator found
      · obtain ⟨middle, middleFound, same⟩ := one.kept v validator converted found
        rw [← same]
        exact two.fresh v second middle middleFound
  switched v member := by
    rcases Finset.mem_union.mp member with first | second
    · obtain ⟨middle, middleFound, compounds⟩ := one.switched v first
      by_cases again : v ∈ conv'
      · exact two.switched v again
      · obtain ⟨later, laterFound, same⟩ := two.kept v middle again middleFound
        exact ⟨later, laterFound, same.trans compounds⟩
    · exact two.switched v second

/-- A step that keeps every balance and whether each existing validator compounds. -/
private theorem Ledger.of_kept {fork : Fork} {s t : BeaconState preset fork}
    (balances : t.balances.data = s.balances.data)
    (kept : ∀ (v : ValidatorIndex) validator, s.validators.data[v.toNat]? = some validator →
      ∃ later, t.validators.data[v.toNat]? = some later ∧
        hasCompoundingWithdrawalCredential later = hasCompoundingWithdrawalCredential validator) :
    Ledger s t ∅ ∅ 0 0 0 where
  up v := by simp [actualBalanceAt, balances]
  down v _ _ := by simp [actualBalanceAt, balances]
  converted v member := absurd member (Finset.notMem_empty v)
  lowered v member := absurd member (Finset.notMem_empty v)
  kept v validator _ found := kept v validator found
  fresh v member := absurd member (Finset.notMem_empty v)
  switched v member := absurd member (Finset.notMem_empty v)

/-- A step that keeps every balance and every validator. -/
private theorem Ledger.of_eq {fork : Fork} {s t : BeaconState preset fork}
    (balances : t.balances.data = s.balances.data)
    (validators : t.validators.data = s.validators.data) : Ledger s t ∅ ∅ 0 0 0 :=
  Ledger.of_kept balances fun v validator found =>
    ⟨validator, by rw [validators]; exact found, rfl⟩

theorem Ledger.refl {fork : Fork} (s : BeaconState preset fork) : Ledger s s ∅ ∅ 0 0 0 :=
  Ledger.of_eq rfl rfl

/-- A ledger with larger sets and amounts. -/
private theorem Ledger.mono {fork : Fork} {s t : BeaconState preset fork}
    {paid conv : Finset ValidatorIndex} {sync other slash other' slash' : ValidatorIndex → ℕ}
    (ledger : Ledger s t paid conv sync other slash) (paid' : Finset ValidatorIndex)
    (morePaid : paid ⊆ paid') (moreOther : ∀ v, other v ≤ other' v)
    (moreSlash : ∀ v, slash v ≤ slash' v) : Ledger s t paid' conv sync other' slash' where
  up v := by have := ledger.up v; have := moreOther v; omega
  down v notPaid notConv := by
    have := ledger.down v (fun member => notPaid (morePaid member)) notConv
    have := moreSlash v; omega
  converted v member := by have := ledger.converted v member; have := moreOther v; omega
  lowered v member notPaid := by
    have := ledger.lowered v member (fun inside => notPaid (morePaid inside))
    have := moreSlash v; omega
  kept := ledger.kept
  fresh := ledger.fresh
  switched := ledger.switched

theorem Ledger.zero_left {fork : Fork} {s u t : BeaconState preset fork}
    {paid conv : Finset ValidatorIndex} {sync other slash : ValidatorIndex → ℕ}
    (one : Ledger s u ∅ ∅ 0 0 0) (two : Ledger u t paid conv sync other slash) :
    Ledger s t paid conv sync other slash := by
  simpa using one.trans two

theorem Ledger.zero_right {fork : Fork} {s u t : BeaconState preset fork}
    {paid conv : Finset ValidatorIndex} {sync other slash : ValidatorIndex → ℕ}
    (one : Ledger s u paid conv sync other slash) (two : Ledger u t ∅ ∅ 0 0 0) :
    Ledger s t paid conv sync other slash := by
  simpa using one.trans two

/-! ### Whether each validator compounds -/

/-- From one state to another, each validator keeps whether it compounds. -/
def CompoundingKept {fork : Fork} (s t : BeaconState preset fork) : Prop :=
  ∀ (v : ValidatorIndex) validator, s.validators.data[v.toNat]? = some validator →
    ∃ later, t.validators.data[v.toNat]? = some later ∧
      hasCompoundingWithdrawalCredential later = hasCompoundingWithdrawalCredential validator

theorem CompoundingKept.refl {fork : Fork} (s : BeaconState preset fork) : CompoundingKept s s :=
  fun _ validator found => ⟨validator, found, rfl⟩

theorem CompoundingKept.trans {fork : Fork} {s u t : BeaconState preset fork}
    (one : CompoundingKept s u) (two : CompoundingKept u t) : CompoundingKept s t := by
  intro v validator found
  obtain ⟨middle, atMiddle, same⟩ := one v validator found
  obtain ⟨later, atLater, same'⟩ := two v middle atMiddle
  exact ⟨later, atLater, same'.trans same⟩

/-- A step that keeps the registry keeps whether each validator compounds. -/
theorem CompoundingKept.of_validators {fork : Fork} {s t : BeaconState preset fork}
    (same : t.validators = s.validators) : CompoundingKept s t :=
  fun _ validator found => ⟨validator, by rw [same]; exact found, rfl⟩

/-- A ledger that converts no validator keeps whether each validator compounds. -/
theorem CompoundingKept.of_ledger {fork : Fork} {s t : BeaconState preset fork}
    {paid : Finset ValidatorIndex} {sync other slash : ValidatorIndex → ℕ}
    (ledger : Ledger s t paid ∅ sync other slash) : CompoundingKept s t :=
  fun v validator found => ledger.kept v validator (Finset.notMem_empty v) found

/-- The validator at a position keeps whether it compounds.

The position must fit a validator index. -/
theorem CompoundingKept.position {fork : Fork} {s t : BeaconState preset fork}
    (kept : CompoundingKept s t) {index : ℕ} (fits : index.toUInt64.toNat = index)
    {validator : Validator} (found : s.validators.data[index]? = some validator) :
    ∃ later, t.validators.data[index]? = some later ∧
      hasCompoundingWithdrawalCredential later = hasCompoundingWithdrawalCredential validator := by
  have read := kept index.toUInt64 validator (by rw [fits]; exact found)
  rwa [fits] at read

/-- Two states agree on the total when they agree on activity and the effective balances. -/
theorem activeBalanceTotal_eq {fork : Fork} {a s : BeaconState preset fork}
    (epoch : getCurrentEpoch s = getCurrentEpoch a)
    (active : ActiveKept (activityFixedEpoch a) a s) (kept : EffectiveKept a s)
    (size : a.validators.data.size ≤ s.validators.data.size) :
    activeBalanceTotal s = activeBalanceTotal a := by
  unfold activeBalanceTotal
  rw [epoch, activeSum_eq (fun i => active _ (getCurrentEpoch_le_activityFixedEpoch a) i) kept size]

/-- A successful read of the participant reward of the sync committee at a state. -/
def SyncRewardRead {fork : Fork} (a : BeaconState preset fork) : Prop :=
  ∃ reward : Gwei, syncParticipantReward a = .ok reward

/-- A successful read of the participant reward is its natural value, and a read. -/
theorem syncRewardRead_of_ok {fork : Fork} {a : BeaconState preset fork} {reward : Gwei}
    (computed : syncParticipantReward a = .ok reward) :
    reward.toNat = syncRewardAt a ∧ SyncRewardRead a :=
  ⟨syncParticipantReward_toNat computed, reward, computed⟩

/-- The participant reward reads only the total active balance. -/
theorem syncParticipantReward_congr {fork : Fork} {a s : BeaconState preset fork}
    (same : getTotalActiveBalance s = getTotalActiveBalance a) :
    syncParticipantReward s = syncParticipantReward a := by
  unfold syncParticipantReward
  rw [same]

/-- A successful participant reward has a successful proposer share.

The reward is at most the weighted base reward over the weight denominator.

So the product of the share fits in 64 bits. -/
theorem syncProposerReward_of_participant {fork : Fork} {a : BeaconState preset fork}
    {reward : Gwei} (computed : syncParticipantReward a = .ok reward) :
    ∃ share : Gwei, syncProposerReward reward = .ok share ∧
      share.toNat = reward.toNat * PROPOSER_WEIGHT.toNat /
        (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat) := by
  simp only [syncParticipantReward, bind_ok_iff, liftAccessor_ok, liftArith,
    mapError_ok_iff] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  obtain ⟨_, _, _, _, weighted, weightedOk, perEpoch, perEpochOk, perSlot, perSlotOk, rewardOk⟩ :=
    computed
  rw [divChecked_ok_iff] at perEpochOk perSlotOk rewardOk
  have below := weighted.toNat_lt
  have proposer : PROPOSER_WEIGHT.toNat = 8 := rfl
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := rfl
  have first := Nat.div_le_self perSlot.toNat preset.SYNC_COMMITTEE_SIZE.toNat
  have second := Nat.div_le_self perEpoch.toNat preset.SLOTS_PER_EPOCH.toNat
  rw [← rewardOk.2] at first
  rw [← perSlotOk.2] at second
  rw [perEpochOk.2, denominator] at second
  have fits : reward.toNat * PROPOSER_WEIGHT.toNat < 2 ^ 64 := by
    rw [proposer]
    omega
  have scaled := mulChecked_of_lt fits
  refine ⟨reward * PROPOSER_WEIGHT / (WEIGHT_DENOMINATOR - PROPOSER_WEIGHT), ?_, ?_⟩
  · simp only [syncProposerReward, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff]
    exact ⟨_, scaled, divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩⟩
  · rw [UInt64.toNat_div, UInt64.toNat_mul, Nat.mod_eq_of_lt fits]
    rfl

/-! ### Validators later in an epoch -/

section Lives

variable {fork : Fork} {s u t : BeaconState preset fork}

/-- One validator later inside an epoch keeps its activation epoch.

Once its exit is set, its withdrawable epoch only rises, and moves only when it is slashed.

Its slashed flag and its exit epoch are read from the frame and the registry lifecycle. -/
structure Later (old w : Validator) : Prop where
  activation : w.activationEpoch = old.activationEpoch
  withdrawable : old.exitEpoch ≠ FAR_FUTURE_EPOCH →
    old.withdrawableEpoch ≤ w.withdrawableEpoch ∧
      (w.slashed = true ∨ w.withdrawableEpoch = old.withdrawableEpoch)

/-- Every validator is later than itself. -/
private theorem Later.refl (v : Validator) : Later v v :=
  ⟨rfl, fun _ => ⟨UInt64.le_refl _, .inr rfl⟩⟩

/-- The withdrawable epoch of one validator over two steps. -/
private theorem withdrawable_trans {a b c : Validator}
    -- If `a` has an assigned exit, the first step does not lower the withdrawable epoch.
    (one : a.exitEpoch ≠ FAR_FUTURE_EPOCH → a.withdrawableEpoch ≤ b.withdrawableEpoch ∧
      -- Then also `b` is slashed, or the first step keeps the withdrawable epoch.
      (b.slashed = true ∨ b.withdrawableEpoch = a.withdrawableEpoch))
    -- If `b` has an assigned exit, the second step does not lower the withdrawable epoch.
    (two : b.exitEpoch ≠ FAR_FUTURE_EPOCH → b.withdrawableEpoch ≤ c.withdrawableEpoch ∧
      -- Then also `c` is slashed, or the second step keeps the withdrawable epoch.
      (c.slashed = true ∨ c.withdrawableEpoch = b.withdrawableEpoch))
    -- The first step keeps an assigned exit.
    (exit : a.exitEpoch ≠ FAR_FUTURE_EPOCH → b.exitEpoch = a.exitEpoch)
    -- The second step keeps a set slashed flag.
    (slashed : b.slashed = true → c.slashed = true)
    -- The validator `a` has an assigned exit.
    (far : a.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- Over both steps, the withdrawable epoch does not fall.
    a.withdrawableEpoch ≤ c.withdrawableEpoch ∧
      -- And `c` is slashed, or both steps keep the withdrawable epoch.
      (c.slashed = true ∨ c.withdrawableEpoch = a.withdrawableEpoch) := by
  obtain ⟨le, moved⟩ := one far
  obtain ⟨le', moved'⟩ := two (by rw [exit far]; exact far)
  refine ⟨UInt64.le_trans le le', ?_⟩
  rcases moved' with flag | same'
  · exact .inl flag
  · rcases moved with flag | same
    · exact .inl (slashed flag)
    · exact .inr (same'.trans same)

/-- Two later steps make one, given the exit kept by the first and the slash kept by the second. -/
private theorem Later.trans {a b c : Validator} (one : Later a b) (two : Later b c)
    (exit : a.exitEpoch ≠ FAR_FUTURE_EPOCH → b.exitEpoch = a.exitEpoch)
    (slashed : b.slashed = true → c.slashed = true) : Later a c where
  activation := two.activation.trans one.activation
  withdrawable := withdrawable_trans one.withdrawable two.withdrawable exit slashed

/-- A later registry inside an epoch keeps each old validator later.

Its new validators are not activated. -/
structure Lives (s t : BeaconState preset fork) : Prop where
  later : ∀ (index : ℕ) old w, s.validators.data[index]? = some old →
    t.validators.data[index]? = some w → Later old w
  fresh : ∀ (index : ℕ) w, s.validators.data[index]? = none →
    t.validators.data[index]? = some w → w.activationEpoch = FAR_FUTURE_EPOCH

/-- The withdrawable epochs of a later registry. -/
theorem Lives.withdrawableKept (lives : Lives s t) : WithdrawableKept s t :=
  fun i v w found read far => (lives.later i v w found read).withdrawable far

/-- Every state lives on in itself. -/
theorem Lives.refl (s : BeaconState preset fork) : Lives s s :=
  ⟨fun _ old w found read => by rw [found, Option.some.injEq] at read; exact read ▸ .refl old,
    fun _ _ none found => by rw [none] at found; cases found⟩

/-- Two later registries make one.

The exits of the first come from the registry lifecycle.

The slashes of the second come from its frame. -/
theorem Lives.trans (one : Lives s u) (two : Lives u t) (life : RegistryLifecycle s u)
    (slashed : SlashedPersistence u t) : Lives s t where
  later index old w found read := by
    obtain ⟨middle, middleFound, kept⟩ := life.validators index old found
    exact (one.later index old middle found middleFound).trans
      (two.later index middle w middleFound read) kept.exitEpoch fun flag => by
        obtain ⟨w', read', marked⟩ := slashed index middle middleFound flag
        rw [read, Option.some.injEq] at read'
        exact read' ▸ marked
  fresh index w none found := by
    cases middle : u.validators.data[index]? with
    | none => exact two.fresh index w middle found
    | some m =>
      rw [(two.later index m w middle found).activation]
      exact one.fresh index m none middle

/-- A registry that keeps every old position lives on, when its new validators are not active. -/
private theorem Lives.of_prefix
    (same : ∀ (index : ℕ) old, s.validators.data[index]? = some old →
      t.validators.data[index]? = some old)
    (fresh : ∀ (index : ℕ) w, s.validators.data[index]? = none →
      t.validators.data[index]? = some w → w.activationEpoch = FAR_FUTURE_EPOCH) : Lives s t :=
  ⟨fun index old w found read => by
    rw [same index old found, Option.some.injEq] at read; exact read ▸ .refl old, fresh⟩

/-- A state with the same validators lives on. -/
theorem Lives.of_data (same : t.validators.data = s.validators.data) : Lives s t :=
  Lives.of_prefix (fun _ _ found => by rw [same]; exact found)
    (fun _ _ none found => by rw [same, none] at found; cases found)

/-- A step before a state with the same validators. -/
theorem Lives.of_data_left (same : u.validators.data = s.validators.data)
    (two : Lives u t) : Lives s t :=
  ⟨fun index old w found => two.later index old w (by rw [same]; exact found),
    fun index w none => two.fresh index w (by rw [same]; exact none)⟩

/-- A step after a state with the same validators. -/
theorem Lives.of_data_right (one : Lives s u)
    (same : t.validators.data = u.validators.data) : Lives s t :=
  ⟨fun index old w found read => one.later index old w found (by rw [← same]; exact read),
    fun index w none read => one.fresh index w none (by rw [← same]; exact read)⟩

/-- A fold whose steps live on, keep the lifecycle and keep each slash, does all three. -/
private theorem Lives.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (each : ∀ a x b, step a x = .ok b →
      Lives a b ∧ RegistryLifecycle a b ∧ SlashedPersistence a b) {items : List α}
    (computed : items.foldlM step s = .ok t) : Lives s t :=
  (foldlM_ok_invariant (fun b => Lives s b ∧ RegistryLifecycle s b)
    (fun _ _ _ before ok => by
      obtain ⟨lives, life, slashed⟩ := each _ _ _ ok
      exact ⟨before.1.trans lives before.2 slashed, before.2.trans life⟩)
    ⟨Lives.refl s, .refl s⟩ computed).1

/-- Replacing a validator, read by its index, by one later than it. -/
theorem Lives.setValidator {index : ValidatorIndex} {old validator : Validator}
    (found : getValidator s index = .ok old) (set : s.setValidator index validator = .ok t)
    (step : Later old validator) : Lives s t := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read : s.validators.data[index.toNat]? = some old := getValidator_eq_ok_iff.mp found
  refine ⟨fun other v w found' read' => ?_, fun other w none read' => ?_⟩
  · simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at read'
    split at read'
    · rename_i same
      subst same
      rw [read, Option.some.injEq] at found'
      cases Option.some.inj read'
      exact found' ▸ step
    · rw [found', Option.some.injEq] at read'
      exact read' ▸ .refl v
  · simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set] at read'
    split at read'
    · rename_i same
      subst same
      rw [read] at none
      cases none
    · rw [none] at read'
      cases read'

private theorem lives_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config s index = .ok t) : Lives s t := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact Lives.refl _
  · have same := (exitQueue_validators_removed queue).1
    exact Lives.of_data_left (by rw [same]) <|
      Lives.setValidator ((getValidator_of_validators_eq same index).trans found) set
        ⟨rfl, fun set => absurd far set⟩

private theorem lives_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config s slashedIndex whistleblowerIndex = .ok t) : Lives s t := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have kept : t.validators = run.whistleblowerPaid.validators := by rw [done, run.validators_result]
  have same := kept.trans ((increaseBalance_validators run.whistleblowerPaidOk).trans
    ((increaseBalance_validators run.raisedOk).trans (decreaseBalance_validators run.loweredOk)))
  have later :
      run.validator.withdrawableEpoch ≤ max run.validator.withdrawableEpoch run.withdrawable := by
    rw [UInt64.max_def]
    split
    · assumption
    · exact UInt64.le_refl _
  -- The write marks the validator, so every slash stays.
  have slashed : SlashedPersistence run.exited run.marked := by
    obtain ⟨inside, marked⟩ := setValidator_ok run.markedOk
    rw [marked]
    intro j x read flag
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set]
    split
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨x, read, flag⟩
  exact ((lives_initiateValidatorExit run.exitedOk).trans
    (Lives.setValidator run.validatorOk run.markedOk ⟨rfl, fun _ => ⟨later, .inl rfl⟩⟩)
    (registryLifecycle_initiateValidatorExit run.exitedOk) slashed).of_data_right
      (congrArg (·.data) same)

theorem lives_processProposerSlashing {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks s slashing = .ok t) : Lives s t := by
  have slashed := slashValidator_of_processProposerSlashing computed
  exact lives_slashValidator slashed

private theorem lives_slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (computed : slashIfSlashable config step index = .ok next) :
    Lives step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps computed
  exact run.result_of slashedAny (Lives.refl _) fun _ _ slashed => lives_slashValidator slashed

theorem lives_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks s slashing = .ok t) : Lives s t := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  exact (foldlM_ok_invariant (fun step => Lives s step.1 ∧ RegistryLifecycle s step.1)
    (fun _ _ _ before ok => ⟨before.1.trans (lives_slashIfSlashable ok) before.2
        (.of_frame (frame_slashIfSlashable ok).toFrame),
      before.2.trans (registryLifecycle_slashIfSlashable ok)⟩)
    (show Lives s (s, false).1 ∧ RegistryLifecycle s (s, false).1 from
      ⟨Lives.refl s, .refl s⟩) folded).1

/-- A deposit keeps every old validator.

The new one keeps both of its epochs unassigned. -/
theorem lives_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before s deposit = .ok t) : Lives s t := by
  refine Lives.of_prefix ?_ fun index w none read =>
    (UnassignedKept.processDeposit computed s.validators.data.size (unassignedFrom_size s) index w
      (Nat.le_of_not_lt fun inside => by
        rw [Array.getElem?_eq_getElem inside] at none; cases none) read).1
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  intro index old found
  rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨-, pending⟩
  · exact found
  · exact found
  · have inside := (Array.getElem?_eq_some_iff.mp found).1
    simpa [addValidatorToRegistry_validators_eq_push added, Array.getElem?_push,
      Nat.ne_of_lt inside] using found
  · -- Before Electra the deposit raises a balance or adds a validator at the end.
    rcases applyPendingDeposit_cases pending with rfl | ⟨_, raised⟩ | ⟨-, added⟩
    · exact found
    · rw [increaseBalance_validators raised]
      exact found
    · have inside := (Array.getElem?_eq_some_iff.mp found).1
      simpa [addValidatorToRegistry_validators_eq_push added, Array.getElem?_push,
        Nat.ne_of_lt inside] using found

theorem lives_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks s signed = .ok t) : Lives s t :=
  lives_initiateValidatorExit (processVoluntaryExit_initiates computed)

private theorem lives_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config s electra request = .ok t) : Lives s t := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, requested⟩
  · exact Lives.refl _
  · exact lives_initiateValidatorExit exited
  · exact Lives.of_data (congrArg (·.data) (requestPartialWithdrawal_kept requested).1)

private theorem lives_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config s pq request = .ok t) : Lives s t := by
  rcases voluntaryExitRequest_cases computed with rfl | ⟨_, _, _, exited⟩
  · exact Lives.refl _
  · exact lives_initiateValidatorExit exited

private theorem lives_switchToCompoundingValidator {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : switchToCompoundingValidator s electra index = .ok t) : Lives s t := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  exact (Lives.setValidator run.validatorOk run.switchedOk
    ⟨rfl, fun _ => ⟨UInt64.le_refl _, .inr rfl⟩⟩).of_data_right
    (congrArg (·.data) (queueExcessActiveBalance_validators run.queuedOk))

private theorem lives_queueConsolidation {electra : .pectra ≤ fork} {sourceIndex : ValidatorIndex}
    {source : Validator} {targetIndex : ValidatorIndex}
    (found : s.validators.data[sourceIndex.toNat]? = some source)
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    (computed : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    Lives s t := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  have step := Lives.setValidator (old := source) (by simp [getValidator, found]) run.writtenOk
    ⟨rfl, fun set => absurd far set⟩
  exact (Lives.of_data_left (s := s) (by rfl) step).of_data_right rfl

private theorem lives_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config s electra request = .ok t) : Lives s t := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, -, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact Lives.refl _
  · exact lives_switchToCompoundingValidator switched
  · exact lives_queueConsolidation accepted.sourceAt accepted.sourceStays queued

/-- Deposit, withdrawal and consolidation requests, in turn, keep each old validator later. -/
private theorem lives_requests
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork} {deposits : List DepositRequest}
    {withdrawals : List WithdrawalRequest} {consolidations : List ConsolidationRequest}
    {deposited withdrawn : BeaconState preset fork}
    -- The deposit requests take `s` to `deposited`.
    (depositsOk : deposits.foldlM (processDepositRequest · electra ·) s = .ok deposited)
    -- The withdrawal requests take `deposited` to `withdrawn`.
    (withdrawalsOk :
      withdrawals.foldlM (processWithdrawalRequest config · electra ·) deposited = .ok withdrawn)
    -- The consolidation requests take `withdrawn` to `t`.
    (consolidationsOk : consolidations.foldlM (processConsolidationRequest config · electra ·)
      withdrawn = .ok t) :
    -- Each old validator is kept later, and no new validator is activated.
    Lives s t := by
  -- The deposit requests only queue, so they keep the registry.
  have deposits := foldlM_ok_rel (fun a b : BeaconState preset fork => b.validators = a.validators)
    (fun _ => rfl) (fun one two => two.trans one)
    (fun _ _ _ ok => validators_processDepositRequest ok) depositsOk
  have withdrawals := Lives.foldlM (fun _ _ _ ok => ⟨lives_processWithdrawalRequest ok,
    registryLifecycle_processWithdrawalRequest ok,
    .of_frame (frame_processWithdrawalRequest ok).toFrame⟩)
    withdrawalsOk
  have consolidations := Lives.foldlM (fun _ _ _ ok => ⟨lives_processConsolidationRequest ok,
    registryLifecycle_processConsolidationRequest ok,
    .of_frame (frame_processConsolidationRequest ok).toFrame⟩) consolidationsOk
  exact Lives.of_data_left (congrArg (·.data) deposits) <| withdrawals.trans consolidations
    (RegistryLifecycle.foldlM (fun _ _ _ ok => registryLifecycle_processWithdrawalRequest ok)
      withdrawalsOk)
    (.of_frame (Frame.foldlM (fun _ _ _ ok => (frame_processConsolidationRequest ok).toFrame)
      consolidationsOk))

theorem lives_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config s body electra = .ok t) : Lives s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := computed
  exact lives_requests depositsOk withdrawalsOk consolidationsOk

/-- From Gloas, after the payload of the parent, an old validator read at both ends is later.

A new validator is not activated. -/
theorem lives_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks s gloas body = .ok t) :
    Lives s t := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, consolidated, _, exited, validatorRegistrations, builderRegistrations,
      requested, bits, settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk,
      -, requestedOk, -, rfl⟩
  · exact Lives.refl _
  -- Settling the payment and the requests of builders keeps the registry of validators.
  have builders := foldlM_ok_invariant
    (fun u : BeaconState preset fork => u.validators = consolidated.validators)
    (fun _ _ _ before ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
      exact before) rfl buildersOk
  have exits := foldlM_ok_invariant
    (fun u : BeaconState preset fork => u.validators = consolidated.validators)
    (fun _ _ _ before ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact before) builders exitsOk
  have head : Lives s exited :=
    Lives.of_data_left (u := settled) (by rw [settleParentPayment_eq settledOk])
    ((lives_requests depositsOk withdrawalsOk consolidationsOk).of_data_right (t := exited)
      (congrArg (·.data) exits))
  -- From PQ the voluntary exits of validators follow the PQ registrations.
  have voluntary := processParentVoluntaryExits_rel
    (fun a b : BeaconState preset fork =>
      Lives a b ∧ RegistryLifecycle a b ∧ SlashedPersistence a b)
    (fun a => ⟨Lives.refl a, .refl a, .refl a⟩)
    (fun one two => ⟨one.1.trans two.1 one.2.1 two.2.2, one.2.1.trans two.2.1,
      one.2.2.trans two.2.2⟩)
    (fun ok => ⟨lives_processVoluntaryExitRequest ok,
      registryLifecycle_processVoluntaryExitRequest ok,
      .of_frame (frame_processVoluntaryExitRequest ok).toFrame⟩) requestedOk
  -- The steps before the voluntary exits keep the lifecycle of the registry.
  have life : RegistryLifecycle s exited :=
    (RegistryLifecycle.of_data (after := settled)
      (by rw [settleParentPayment_eq settledOk])).trans <|
    (RegistryLifecycle.foldlM (fun _ _ _ ok => registryLifecycle_processDepositRequest ok)
      depositsOk).trans <|
    (RegistryLifecycle.foldlM (fun _ _ _ ok => registryLifecycle_processWithdrawalRequest ok)
      withdrawalsOk).trans <|
    (RegistryLifecycle.foldlM (fun _ _ _ ok => registryLifecycle_processConsolidationRequest ok)
      consolidationsOk).trans (RegistryLifecycle.of_data (congrArg (·.data) exits))
  have tail : Lives exited { requested with
      executionPayloadAvailability := fun _ => ⟨bits⟩
      latestBlockHash := fun _ => (s.latestExecutionPayloadBid gloas).blockHash } :=
    (Lives.of_data_left (s := exited) (u := { exited with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations }) rfl voluntary.1).of_data_right rfl
  exact head.trans tail life
    ((SlashedPersistence.of_data (s := exited) (t := { exited with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations })).trans
      (voluntary.2.2.trans SlashedPersistence.of_data))

/-- An unslashed validator, active by an epoch, whose exit is unset or not yet withdrawable. -/
def Eligible (E : Epoch) (w : Validator) : Prop :=
  w.slashed = false ∧ w.activationEpoch ≤ E ∧ E < FAR_FUTURE_EPOCH ∧
    (w.exitEpoch = FAR_FUTURE_EPOCH ∨ E < w.withdrawableEpoch)

/-- A slashable validator is eligible. -/
private theorem eligible_of_slashable {E : Epoch} {w : Validator}
    (slashable : isSlashableValidator w E = true) : Eligible E w := by
  simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    at slashable
  obtain ⟨⟨unslashed, active⟩, before⟩ := slashable
  refine ⟨unslashed, active, ?_, Or.inr before⟩
  have bound := w.withdrawableEpoch.toNat_lt
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  rw [UInt64.lt_iff_toNat_lt] at before ⊢
  omega

/-- An eligible validator of a later registry was eligible before.

Its slashed flag comes from the frame and its exit epoch from the registry lifecycle. -/
theorem Lives.back (lives : Lives s t) (life : RegistryLifecycle s t)
    (slashed : SlashedPersistence s t) {E : Epoch} {i : ℕ} {w : Validator}
    (found : t.validators.data[i]? = some w) (eligible : Eligible E w) :
    ∃ old, s.validators.data[i]? = some old ∧ Eligible E old := by
  obtain ⟨unslashed, active, below, window⟩ := eligible
  cases read : s.validators.data[i]? with
  | none =>
    have pending := lives.fresh i w read found
    rw [pending] at active
    exact absurd (UInt64.lt_of_le_of_lt active below) (UInt64.lt_irrefl _)
  | some old =>
    have step := lives.later i old w read found
    obtain ⟨later, laterFound, kept⟩ := life.validators i old read
    rw [found] at laterFound
    cases laterFound
    refine ⟨old, rfl, ?_, step.activation ▸ active, below, ?_⟩
    · cases flag : old.slashed
      · rfl
      · obtain ⟨w', read', marked⟩ := slashed i old read flag
        rw [found, Option.some.injEq] at read'
        rw [read', marked] at unslashed; cases unslashed
    · by_cases far : old.exitEpoch = FAR_FUTURE_EPOCH
      · exact Or.inl far
      · right
        rcases window with exitFar | early
        · exact absurd ((kept.exitEpoch far).symm.trans exitFar) far
        · obtain ⟨-, moved⟩ := step.withdrawable far
          rcases moved with flag | same
          · rw [flag] at unslashed; cases unslashed
          · rw [← same]; exact early

end Lives

/-! ### The steps of a block, one by one -/

section Steps

variable {fork : Fork} {s t : BeaconState preset fork}

theorem ledger_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader s block = .ok t) : Ledger s t ∅ ∅ 0 0 0 := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact Ledger.of_eq rfl rfl

theorem ledger_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks s body = .ok t) : Ledger s t ∅ ∅ 0 0 0 := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact Ledger.of_eq rfl rfl

theorem ledger_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before s body = .ok t) : Ledger s t ∅ ∅ 0 0 0 := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  exact Ledger.of_eq (by rw [← rest]) (by rw [← rest])

/-- Applying the expected withdrawals keeps the registry of validators. -/
private theorem applyExpectedWithdrawals_validators {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals s capella expected = .ok t) :
    t.validators = s.validators := by
  unfold applyExpectedWithdrawals at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨applied, appliedOk, indexed, indexedOk, recorded, recordedOk, finished, sweptOk,
    last⟩ := computed
  have one : applied.validators = s.validators := by
    unfold applyWithdrawals at appliedOk
    rw [← Array.foldlM_toList] at appliedOk
    exact foldlM_ok_invariant (fun x : BeaconState preset fork => x.validators = s.validators)
      (fun _ _ _ same ok => by rw [applyWithdrawal_eq ok]; exact same) rfl appliedOk
  have two : indexed.validators = applied.validators := by
    unfold updateNextWithdrawalIndex at indexedOk
    split at indexedOk
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at indexedOk
      obtain ⟨_, _, rfl⟩ := indexedOk
      rfl
    · cases indexedOk
      rfl
  have swept : ∀ kept : BeaconState preset fork,
      (if gloas : .glamsterdam ≤ fork then
        updateNextWithdrawalBuilderIndex kept gloas expected.processedBuildersSweepCount
      else pure kept) = .ok finished → finished.validators = kept.validators := by
    intro kept ok
    split at ok
    · unfold updateNextWithdrawalBuilderIndex at ok
      dsimp only at ok
      split at ok
      · cases ok
        rfl
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
        obtain ⟨_, _, rfl⟩ := ok
        rfl
    · cases ok
      rfl
  have three := swept _ sweptOk
  have recordedSame : recorded.validators = indexed.validators := by
    rcases recordExpectedWithdrawals_ok recordedOk with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have queued : (if electra : .pectra ≤ fork then
      updatePendingPartialWithdrawals recorded electra expected.processedPartialWithdrawalsCount
    else recorded).validators = indexed.validators := by
    split <;> exact recordedSame
  have four : t.validators = finished.validators := by
    unfold updateNextWithdrawalValidatorIndex at last
    simp only [bind_ok_iff] at last
    obtain ⟨_, _, last⟩ := last
    split at last
    · cases last
    · cases last
      rfl
  rw [four, three, queued, two, one]

/-- Withdrawals keep the validators and lower balances only.

A balance that no withdrawal names stays.

From Gloas a withdrawal of a builder lowers no balance of a validator. -/
private theorem applyWithdrawals_moves : ∀ (withdrawals : List Withdrawal)
    (a b : BeaconState preset fork), withdrawals.foldlM applyWithdrawal a = .ok b →
    b.validators = a.validators ∧ ∀ v : ValidatorIndex,
      actualBalanceAt ⟨fork, b⟩ v.toNat ≤ actualBalanceAt ⟨fork, a⟩ v.toNat ∧
      ((∀ w ∈ withdrawals, w.validatorIndex ≠ v) →
        actualBalanceAt ⟨fork, b⟩ v.toNat = actualBalanceAt ⟨fork, a⟩ v.toNat)
  | [], a, b, ok => by
    cases ok
    exact ⟨rfl, fun _ => ⟨Nat.le_refl _, fun _ => rfl⟩⟩
  | w :: rest, a, b, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, step, restOk⟩ := ok
    obtain ⟨same, moves⟩ := applyWithdrawals_moves rest m b restOk
    have first : m.validators = a.validators ∧ ∀ v : ValidatorIndex,
        actualBalanceAt ⟨fork, m⟩ v.toNat ≤ actualBalanceAt ⟨fork, a⟩ v.toNat ∧
        (w.validatorIndex ≠ v →
          actualBalanceAt ⟨fork, m⟩ v.toNat = actualBalanceAt ⟨fork, a⟩ v.toNat) := by
      obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, decreased⟩⟩ := applyWithdrawal_cases step
      · exact ⟨rfl, fun _ => ⟨Nat.le_refl _, fun _ => rfl⟩⟩
      · have lowered := actualBalanceAt_decreaseBalance decreased
        obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp decreased
        refine ⟨rfl, fun v => ⟨?_, fun other => ?_⟩⟩
        · rw [lowered]
          exact Nat.sub_le _ _
        · rw [lowered]
          split_ifs with equal
          · exact absurd (UInt64.toNat_inj.mp equal) other
          · exact Nat.sub_zero _
    refine ⟨same.trans first.1, fun v => ⟨((moves v).1).trans (first.2 v).1, fun none => ?_⟩⟩
    exact ((moves v).2 fun x member => none x (List.mem_cons_of_mem w member)).trans
      ((first.2 v).2 (none w List.mem_cons_self))

/-- The expected withdrawals pay only the indices they name. -/
private theorem ledger_applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals s capella expected = .ok t) :
    Ledger s t (expected.withdrawals.toList.map (·.validatorIndex)).toFinset ∅ 0 0 0 := by
  have validators := applyExpectedWithdrawals_validators computed
  obtain ⟨applied, appliedOk, balances, -⟩ := applyExpectedWithdrawals_balances computed
  unfold applyWithdrawals at appliedOk
  rw [← Array.foldlM_toList] at appliedOk
  obtain ⟨-, moves⟩ := applyWithdrawals_moves _ _ _ appliedOk
  have point (v : ValidatorIndex) :
      actualBalanceAt ⟨fork, t⟩ v.toNat = actualBalanceAt ⟨fork, applied⟩ v.toNat := by
    simp only [actualBalanceAt, balances]
  exact {
    up := fun v => by
      simp only [point v, Pi.zero_apply, Nat.add_zero]
      exact (moves v).1
    down := fun v notPaid _ => by
      rw [point v, (moves v).2 fun w member same =>
        notPaid (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, member, same⟩))]
      simp
    converted := fun v member => absurd member (Finset.notMem_empty v)
    lowered := fun v member => absurd member (Finset.notMem_empty v)
    kept := fun v validator _ found => ⟨validator, by rw [validators]; exact found, rfl⟩
    fresh := fun v member => absurd member (Finset.notMem_empty v)
    switched := fun v member => absurd member (Finset.notMem_empty v) }

/-- The withdrawal step pays at most as many indices as a payload has withdrawals.

From Gloas a block whose parent has no payload pays none. -/
private theorem ledger_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals s capella payload = .ok t) :
    ∃ paid : Finset ValidatorIndex, Ledger s t paid ∅ 0 0 0 ∧
      paid.card ≤ preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat := by
  have counted {expected : ExpectedWithdrawals}
      (found : getExpectedWithdrawals s capella = .ok expected) :
      (expected.withdrawals.toList.map (·.validatorIndex)).toFinset.card ≤
        preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, Array.length_toList]
    exact getExpectedWithdrawals_size found
  unfold processWithdrawals at computed
  split at computed
  · split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨expected, found, applied⟩ := computed
      exact ⟨_, ledger_applyExpectedWithdrawals applied, counted found⟩
    · cases computed
      exact ⟨∅, Ledger.refl s, Nat.zero_le _⟩
  · simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at computed
    obtain ⟨expected, found, _, _, applied⟩ := computed
    exact ⟨_, ledger_applyExpectedWithdrawals applied, counted found⟩

/-- The withdrawals of a block pay at most as many indices as a payload has withdrawals.

From Gloas the bid that follows moves no balance. -/
theorem ledger_processBlockExecution {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine s body bellatrix = .ok t) :
    ∃ paid : Finset ValidatorIndex, Ledger s t paid ∅ 0 0 0 ∧
      paid.card ≤ if .shapella ≤ fork then preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat else 0 := by
  obtain ⟨run, rfl⟩ := processBlockExecution_ok computed
  by_cases capella : .shapella ≤ fork
  · obtain ⟨paid, ledger, card⟩ := ledger_processWithdrawals (run.withdrawnOk capella)
    -- The fields written after the withdrawals keep the balances and the validators.
    have written := Ledger.of_eq (s := run.withdrawn) (t := run.result) rfl rfl
    have whole := ledger.trans written
    rw [Finset.union_empty, Finset.union_empty, add_zero] at whole
    refine ⟨_, whole, ?_⟩
    simp only [capella, ↓reduceIte]
    exact card
  · -- Before Capella no withdrawals run, so the state before the writes is the state itself.
    have same := run.withdrawnBefore (Nat.lt_of_not_le capella)
    simp only [capella, ↓reduceIte, nonpos_iff_eq_zero, Finset.card_eq_zero, exists_eq_right]
    exact Ledger.of_eq (congrArg (·.balances.data) same) (congrArg (·.validators.data) same)

/-- Replace a validator by one with the same credentials.

This keeps the credentials of every validator. -/
private theorem credentials_setValidator {u w : BeaconState preset fork}
    {index : ValidatorIndex} {old new : Validator} (found : getValidator u index = .ok old)
    (set : u.setValidator index new = .ok w)
    (same : new.withdrawalCredentials = old.withdrawalCredentials) (j : ValidatorIndex)
    (before : Validator) (read : getValidator u j = .ok before) :
    ∃ later, getValidator w j = .ok later ∧
      later.withdrawalCredentials = before.withdrawalCredentials := by
  by_cases equal : j = index
  · subst equal
    have := Except.ok.inj (read.symm.trans found)
    subst this
    exact ⟨new, getValidator_setValidator_self set, same⟩
  · exact ⟨before, (getValidator_setValidator_of_ne set equal).trans read, rfl⟩

/-- Slashing a validator keeps the withdrawal credentials of every validator. -/
private theorem credentials_slashValidator {u w : BeaconState preset fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (computed : slashValidator config u index whistleblower = .ok w) (j : ValidatorIndex)
    (before : Validator) (read : u.validators.data[j.toNat]? = some before) :
    ∃ later, w.validators.data[j.toNat]? = some later ∧
      later.withdrawalCredentials = before.withdrawalCredentials := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have exitedRead : ∃ middle, getValidator run.exited j = .ok middle ∧
      middle.withdrawalCredentials = before.withdrawalCredentials := by
    obtain ⟨old, found, ⟨_, exited⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
      initiateValidatorExit_ok run.exitedOk
    · rw [exited]
      exact ⟨before, getValidator_eq_ok_iff.mpr read, rfl⟩
    · have same := getValidator_of_validators_eq (exitQueue_validators_removed queue).1
      exact credentials_setValidator ((same index).trans found) set rfl j before
        ((same j).trans (getValidator_eq_ok_iff.mpr read))
  obtain ⟨middle, middleRead, middleSame⟩ := exitedRead
  obtain ⟨later, laterRead, laterSame⟩ :=
    credentials_setValidator run.validatorOk run.markedOk rfl j middle middleRead
  have registry : w.validators = run.marked.validators := by
    rw [done, run.validators_result, increaseBalance_validators run.whistleblowerPaidOk,
      increaseBalance_validators run.raisedOk, decreaseBalance_validators run.loweredOk]
  refine ⟨later, ?_, laterSame.trans middleSame⟩
  rw [registry]
  exact getValidator_eq_ok_iff.mp laterRead

/-- A slashing with the proposer as whistleblower debits the slashed validator its penalty. -/
private theorem ledger_slashValidator {r u w : BeaconState preset fork} {index : ValidatorIndex}
    {validator : Validator}
    -- The step from `r` to `u` keeps the slot and activity, and does not shrink the registry.
    (keeps : StepKeeps r u)
    -- The state `u` keeps what the checks of a payload and a bid read of `r`.
    (inputs : PayloadInputs r u)
    -- Each validator of `r` keeps its effective balance in `u`.
    (effective : EffectiveKept r u)
    -- The validator at `index` in `u` is `validator`.
    (found : u.validators.data[index.toNat]? = some validator)
    -- Slashing it with no whistleblower takes `u` to `w`.
    (computed : slashValidator config u index none = .ok w) :
    -- The proposer that `r` reads is `proposer`.
    ∃ proposer, getBeaconProposerIndex r = .ok proposer ∧
      -- The balances move by a credit to that proposer and a penalty of the slashed validator.
      Ledger u w ∅ ∅ 0
        -- The proposer gains the whistleblower reward.
        (fun v => if v = proposer then validator.effectiveBalance.toNat /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0)
        -- The slashed validator pays its initial penalty.
        (fun v => if v = index then validator.effectiveBalance.toNat /
          (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat else 0) := by
  obtain ⟨run, final⟩ := slashValidator_ok computed
  have inside : index.toNat < u.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have sameEffective : run.validator.effectiveBalance = validator.effectiveBalance := by
    have kept := effectiveKept_exit run.exitedOk index.toNat inside
    simp only [effectiveAt, getValidator_eq_ok_iff.mp run.validatorOk, found, Option.map_some,
      Option.getD_some] at kept
    exact UInt64.toNat_inj.mp kept
  -- The proposer is read after the exit, the slashed mark, the slashings write and the debit.
  have proposerRead : getBeaconProposerIndex r = .ok run.proposer := by
    rw [← getBeaconProposerIndex_slashDebit keeps inputs effective run.exitedOk run.validatorOk
      run.markedOk run.loweredOk]
    exact run.proposerOk
  refine ⟨run.proposer, proposerRead, ?_⟩
  -- The balances move only by the debit and the two credits.
  have exitBalances : run.exited.balances = u.balances := by
    obtain ⟨_, _, ⟨_, exited⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
      initiateValidatorExit_ok run.exitedOk
    · rw [exited]
    · obtain ⟨_, exited⟩ := setValidator_ok set
      rw [exited]
      exact (exitQueue_validators_removed queue).2
  have markedBalances : run.marked.balances = u.balances := by
    obtain ⟨_, marked⟩ := setValidator_ok run.markedOk
    rw [marked]
    exact exitBalances
  have shareLe : run.reward.toNat ≤
      (run.validator.effectiveBalance /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat :=
    proposerShare_le run.rewardOk
  have leftReward : (run.validator.effectiveBalance /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT - run.reward).toNat =
        (run.validator.effectiveBalance /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat - run.reward.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr shareLe)
  have cancelled : w.balances = run.whistleblowerPaid.balances := by rw [final, run.balances_result]
  have point (v : ValidatorIndex) :
      actualBalanceAt ⟨fork, w⟩ v.toNat =
        (actualBalanceAt ⟨fork, u⟩ v.toNat - if v = index then
          validator.effectiveBalance.toNat /
            (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat else 0) +
          (if v = run.proposer then run.reward.toNat else 0) +
          (if v = run.proposer then validator.effectiveBalance.toNat /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat - run.reward.toNat
            else 0) := by
    rw [show actualBalanceAt ⟨fork, w⟩ v.toNat =
          actualBalanceAt ⟨fork, run.whistleblowerPaid⟩ v.toNat by
        simp only [actualBalanceAt, cancelled],
      actualBalanceAt_increaseBalance run.whistleblowerPaidOk,
      actualBalanceAt_increaseBalance run.raisedOk,
      actualBalanceAt_decreaseBalance run.loweredOk, leftReward]
    have start : actualBalanceAt ⟨fork, { run.marked with slashings := run.slashings }⟩ v.toNat =
        actualBalanceAt ⟨fork, u⟩ v.toNat := by
      simp only [actualBalanceAt, markedBalances]
    simp only [start, Option.getD_none, UInt64.toNat_inj, eq_comm (a := index),
      eq_comm (a := run.proposer), UInt64.toNat_div, sameEffective]
  have shareLe' : run.reward.toNat ≤ validator.effectiveBalance.toNat /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat := by
    simpa only [UInt64.toNat_div, sameEffective] using shareLe
  exact {
    up := fun v => by
      rw [point v]
      simp only [Pi.zero_apply]
      generalize validator.effectiveBalance.toNat /
        (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat = penalty at *
      generalize validator.effectiveBalance.toNat /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat = whistle at *
      split_ifs <;> omega
    down := fun v _ _ => by
      rw [point v]
      simp only [Pi.zero_apply]
      generalize validator.effectiveBalance.toNat /
        (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat = penalty at *
      generalize validator.effectiveBalance.toNat /
        (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat = whistle at *
      split_ifs <;> omega
    converted := fun v member => absurd member (Finset.notMem_empty v)
    lowered := fun v member => absurd member (Finset.notMem_empty v)
    kept := fun v before _ read => by
      obtain ⟨later, laterRead, same⟩ := credentials_slashValidator computed v before read
      exact ⟨later, laterRead, by simp only [hasCompoundingWithdrawalCredential, same]⟩
    fresh := fun v member => absurd member (Finset.notMem_empty v)
    switched := fun v member => absurd member (Finset.notMem_empty v) }

/-- A proposer slashing debits the slashed validator and credits the proposer of the slot. -/
theorem ledger_processProposerSlashing {slashing : ProposerSlashing _}
    -- The proposer slashing takes `s` to `t`.
    (computed : processProposerSlashing config checks s slashing = .ok t) :
    -- Some proposer, slashed index and validator `validator` exist.
    ∃ (proposer slashed : ValidatorIndex) (validator : Validator),
      -- The proposer of the slot is read.
      getBeaconProposerIndex s = .ok proposer ∧
      -- The slashed validator is `validator` at `s`.
      s.validators.data[slashed.toNat]? = some validator ∧ validator.slashed = false ∧
      -- It is slashed at `t`.
      (∃ later, t.validators.data[slashed.toNat]? = some later ∧ later.slashed = true) ∧
      -- The balances move by a credit to the proposer and a penalty of the slashed validator.
      Ledger s t ∅ ∅ 0
        -- The proposer gains the whistleblower reward.
        (fun v => if v = proposer then validator.effectiveBalance.toNat /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0)
        -- The slashed validator pays its initial penalty, read at its effective balance.
        (fun v => if v = slashed then validator.effectiveBalance.toNat /
          (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat else 0) ∧
      -- The slashed validator was eligible for slashing in the current epoch.
      Eligible (getCurrentEpoch s) validator := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps computed
  have slashed := slashValidator_of_processProposerSlashing computed
  have read := getValidator_eq_ok_iff.mp run.proposerOk
  have slashable := run.slashable
  obtain ⟨proposer, proposerRead, ledger⟩ := ledger_slashValidator (StepKeeps.refl s)
    (PayloadInputs.refl s) (EffectiveKept.refl s) read slashed
  refine ⟨proposer, _, run.proposer, proposerRead, read, ?_, ?_, ledger,
    eligible_of_slashable slashable⟩
  · simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true'] at slashable
    exact slashable.1.1
  · have flag := (slashValidator_slashedFlag slashed).1
    cases later : t.validators.data[slashing.signedHeader1.message.proposerIndex.toNat]? with
    | none => simp [slashedFlag, getValidator, later, Except.map] at flag
    | some entry =>
      simp only [slashedFlag, getValidator, later, Except.map, Except.ok.injEq] at flag
      exact ⟨entry, rfl, flag⟩

/-- Slashing each slashable index in turn debits the slashed and credits an earlier proposer. -/
private theorem ledger_foldSlashIfSlashable {r : BeaconState preset fork}
    (chosen : ValidatorIndex)
    -- The proposer that `r` reads, if any, is `chosen`.
    (choice : ∀ p, getBeaconProposerIndex r = .ok p → p = chosen) :
    -- The statement holds for all indices, states `u` and `w`, and flags `flag` and `flag'`.
    ∀ (indices : List ValidatorIndex) {u w : BeaconState preset fork} {flag flag' : Bool},
      -- The step from `r` to `u` keeps the slot and activity, and does not shrink the registry.
      StepKeeps r u →
      -- The state `u` keeps what the checks of a payload and a bid read of `r`.
      PayloadInputs r u →
      -- Each validator of `r` keeps its effective balance in `u`.
      EffectiveKept r u →
      -- The registries of `u` and `r` have one size.
      u.validators.data.size = r.validators.data.size →
      -- Slashing each slashable index of the list in turn takes `u` to `w`.
      indices.foldlM (slashIfSlashable config) (u, flag) = .ok (w, flag') →
      -- The validators slashed are `slashed`.
      ∃ slashed : Finset ValidatorIndex,
        -- If any is slashed, `r` reads the proposer `chosen`.
        (slashed.Nonempty → getBeaconProposerIndex r = .ok chosen) ∧
        -- Each of them is unslashed at `u` and slashed at `w`.
        (∀ v ∈ slashed, ∃ validator later, u.validators.data[v.toNat]? = some validator ∧
          validator.slashed = false ∧ w.validators.data[v.toNat]? = some later ∧
          later.slashed = true) ∧
        -- Each of them is, at `u`, eligible for slashing in the current epoch of `r`.
        (∀ v ∈ slashed, ∃ validator, u.validators.data[v.toNat]? = some validator ∧
          Eligible (getCurrentEpoch r) validator) ∧
        -- The balances move by these credits to `chosen` and these penalties of the slashed.
        Ledger u w ∅ ∅ 0
          -- The proposer `chosen` gains the whistleblower rewards of the slashed validators.
          (fun v => if v = chosen then ∑ x ∈ slashed, effectiveAt ⟨fork, r⟩ x.toNat /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0)
          -- Each slashed validator pays its initial penalty, read at its effective balance in `r`.
          (fun v => if v ∈ slashed then effectiveAt ⟨fork, r⟩ v.toNat /
            (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat else 0)
  | [], u, w, flag, flag', _, _, _, _, ok => by
    cases ok
    refine ⟨∅, fun empty => absurd empty Finset.not_nonempty_empty,
      fun v member => absurd member (Finset.notMem_empty v),
      fun v member => absurd member (Finset.notMem_empty v), ?_⟩
    exact (Ledger.refl u).mono ∅ (subset_refl _) (fun _ => Nat.zero_le _)
      (fun _ => Nat.zero_le _)
  | index :: rest, u, w, flag, flag', keeps, inputs, effective, size, ok => by
    obtain ⟨⟨middle, nextFlag⟩, first, tail⟩ := bind_ok_iff.mp ok
    obtain ⟨run, ⟨slashable, slashed, -⟩ | ⟨-, rfl, -⟩⟩ := slashIfSlashable_cases first
    · have found := run.validatorOk
      generalize run.validator = validator at found slashable
      have read := getValidator_eq_ok_iff.mp found
      obtain ⟨proposer, proposerRead, one⟩ :=
        ledger_slashValidator keeps inputs effective read slashed
      rw [choice proposer proposerRead] at one proposerRead
      obtain ⟨set, _, marks, eligibles, two⟩ := ledger_foldSlashIfSlashable chosen choice rest
        (keeps.trans (stepKeeps_slashValidator slashed))
        (inputs.trans (payloadInputs_slashValidator slashed))
        (EffectiveKept.trans effective (effectiveKept_slash slashed) keeps.1)
        ((sameSizes_slashValidator slashed).1.trans size) tail
      have flagNext := slashValidator_slashedFlag slashed
      -- Each later member is unslashed when its fold starts, while this index is slashed by now.
      have fresh : index ∉ set := by
        intro member
        obtain ⟨entry, _, entryRead, entrySlashed, _⟩ := marks index member
        have marked := flagNext.1
        simp [slashedFlag, getValidator, entryRead, Except.map, entrySlashed] at marked
      have unslashed : validator.slashed = false := by
        simp only [isSlashableValidator, Bool.and_eq_true, Bool.not_eq_true'] at slashable
        exact slashable.1.1
      have effectiveIndex : effectiveAt ⟨fork, r⟩ index.toNat =
          validator.effectiveBalance.toNat := by
        rw [← effective index.toNat (size ▸ (Array.getElem?_eq_some_iff.mp read).1)]
        simp [effectiveAt, read]
      refine ⟨insert index set, fun _ => proposerRead, ?_, ?_, ?_⟩
      · intro v member
        rcases Finset.mem_insert.mp member with rfl | inside
        · have persist := (foldlM_slashIfSlashable rest tail).2.1 v flagNext.1
          cases later : w.validators.data[v.toNat]? with
          | none => simp [slashedFlag, getValidator, later, Except.map] at persist
          | some entry =>
            simp only [slashedFlag, getValidator, later, Except.map, Except.ok.injEq] at persist
            exact ⟨validator, entry, read, unslashed, rfl, persist⟩
        · obtain ⟨entry, later, entryRead, entrySlashed, laterRead, laterSlashed⟩ :=
            marks v inside
          have apart : v ≠ index := fun equal => fresh (equal ▸ inside)
          have before := flagNext.2 v.toNat (fun equal => apart (UInt64.toNat_inj.mp equal))
          cases old : u.validators.data[v.toNat]? with
          | none => simp [slashedFlagAt, old, entryRead] at before
          | some original =>
            simp [slashedFlagAt, old, entryRead, entrySlashed] at before
            exact ⟨original, later, rfl, before, laterRead, laterSlashed⟩
      · intro v member
        rcases Finset.mem_insert.mp member with rfl | inside
        · refine ⟨validator, read, ?_⟩
          have epoch : getCurrentEpoch u = getCurrentEpoch r := by
            simp only [getCurrentEpoch, keeps.2.1]
          rw [← epoch]
          exact eligible_of_slashable slashable
        · obtain ⟨entry, entryRead, entryEligible⟩ := eligibles v inside
          exact (lives_slashValidator slashed).back (registryLifecycle_slashValidator slashed)
            (.of_frame (frame_slashValidator slashed).toFrame) entryRead entryEligible
      · have both := one.trans two
        rw [add_zero] at both
        refine both.mono ∅ (subset_refl _) (fun v => ?_) (fun v => ?_)
        · simp only [Pi.add_apply, Finset.sum_insert fresh, effectiveIndex]
          split_ifs <;> omega
        · simp only [Pi.add_apply, Finset.mem_insert]
          by_cases equal : v = index
          · subst equal
            simp [fresh, effectiveIndex]
          · simp [equal]
    · exact ledger_foldSlashIfSlashable chosen choice rest keeps inputs effective size tail

/-- An attester slashing slashes some validators, each not slashed before. -/
theorem ledger_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    -- The attester slashing takes `s` to `t`.
    (computed : processAttesterSlashing config checks s slashing = .ok t) :
    -- The validators slashed are `slashed`.
    ∃ (proposer : ValidatorIndex) (slashed : Finset ValidatorIndex),
      -- If any is slashed, the proposer of the slot is read.
      (slashed.Nonempty → getBeaconProposerIndex s = .ok proposer) ∧
      -- Each of them is unslashed at `s` and slashed at `t`.
      (∀ v ∈ slashed, ∃ validator later, s.validators.data[v.toNat]? = some validator ∧
        validator.slashed = false ∧ t.validators.data[v.toNat]? = some later ∧
        later.slashed = true) ∧
      -- Each of them was eligible for slashing in the current epoch.
      (∀ v ∈ slashed, ∃ validator, s.validators.data[v.toNat]? = some validator ∧
        Eligible (getCurrentEpoch s) validator) ∧
      -- The balances move by a credit to the proposer and the penalties of the slashed.
      Ledger s t ∅ ∅ 0
        -- The proposer gains the whistleblower rewards of the slashed validators.
        (fun v => if v = proposer then ∑ x ∈ slashed, effectiveAt ⟨fork, s⟩ x.toNat /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat else 0)
        -- Each slashed validator pays its initial penalty.
        (fun v => if v ∈ slashed then effectiveAt ⟨fork, s⟩ v.toNat /
          (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat else 0) := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  obtain ⟨chosen, choice⟩ : ∃ chosen : ValidatorIndex,
      ∀ p, getBeaconProposerIndex s = .ok p → p = chosen := by
    cases read : getBeaconProposerIndex s with
    | ok p => exact ⟨p, fun q found => (Except.ok.inj found).symm⟩
    | error _ => exact ⟨0, fun q found => by cases found⟩
  obtain ⟨slashed, nonempty, marks, eligibles, ledger⟩ :=
    ledger_foldSlashIfSlashable chosen choice _
      (StepKeeps.refl s) (PayloadInputs.refl s) (EffectiveKept.refl s) rfl folded
  exact ⟨chosen, slashed, nonempty, marks, eligibles, ledger⟩

/-- A step that keeps every validator, lowers no balance and raises each by at most its credit. -/
theorem Ledger.of_rise {other : ValidatorIndex → ℕ}
    (validators : t.validators.data = s.validators.data)
    (rise : ∀ v : ValidatorIndex, actualBalanceAt ⟨fork, s⟩ v.toNat ≤
      actualBalanceAt ⟨fork, t⟩ v.toNat ∧
      actualBalanceAt ⟨fork, t⟩ v.toNat ≤ actualBalanceAt ⟨fork, s⟩ v.toNat + other v) :
    Ledger s t ∅ ∅ 0 other 0 where
  up v := by have := (rise v).2; simp only [Pi.zero_apply]; omega
  down v _ _ := by have := (rise v).1; simp only [Pi.zero_apply]; omega
  converted v member := absurd member (Finset.notMem_empty v)
  lowered v member := absurd member (Finset.notMem_empty v)
  kept v validator _ found := ⟨validator, by rw [validators]; exact found, rfl⟩
  fresh v member := absurd member (Finset.notMem_empty v)
  switched v member := absurd member (Finset.notMem_empty v)

/-- A step that keeps the registry or appends one validator, and credits only, gives a ledger. -/
private theorem Ledger.of_append {credit : ValidatorIndex → ℕ}
    -- The step keeps the registry, or appends one validator to it.
    (validators : t.validators.data = s.validators.data ∨
      ∃ added, t.validators.data = s.validators.data.push added)
    -- Each balance rises by at most its credit.
    (balances : ∀ v : ValidatorIndex,
      actualBalanceAt ⟨fork, t⟩ v.toNat ≤ actualBalanceAt ⟨fork, s⟩ v.toNat + credit v ∧
      -- Each balance does not fall.
      actualBalanceAt ⟨fork, s⟩ v.toNat ≤ actualBalanceAt ⟨fork, t⟩ v.toNat) :
    -- The balances move by that credit only.
    Ledger s t ∅ ∅ 0 credit 0 where
  up v := by have := (balances v).1; simp only [Pi.zero_apply]; omega
  down v _ _ := by have := (balances v).2; simp only [Pi.zero_apply]; omega
  converted v member := absurd member (Finset.notMem_empty v)
  lowered v member := absurd member (Finset.notMem_empty v)
  kept v validator _ found := by
    refine ⟨validator, ?_, rfl⟩
    rcases validators with same | ⟨added, pushed⟩
    · rw [same]; exact found
    · rw [pushed, Array.getElem?_push]
      have inside := (Array.getElem?_eq_some_iff.mp found).1
      rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_lt inside))]
      exact found
  fresh v member := absurd member (Finset.notMem_empty v)
  switched v member := absurd member (Finset.notMem_empty v)

/-- A deposit credits at most one validator by an amount, and lowers no balance.

From Electra it only queues the amount, so it credits nothing.

A new validator then gets a zero balance, which reads like no balance.

Before Electra a known key has its balance raised by the amount.

A new key gets a new validator, with the amount as its balance.

The balances must match the validators, so that a new validator gets a new balance. -/
theorem ledger_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (matched : BalancesMatch s)
    (computed : processDeposit config checks before s deposit = .ok t) :
    ∃ (key : ValidatorIndex) (amount : ℕ),
      Ledger s t ∅ ∅ 0 (fun v => if v = key then amount else 0) 0 ∧
      amount ≤ deposit.data.amount.toNat ∧ (.pectra ≤ fork → amount = 0) := by
  obtain ⟨-, -, next, -, applied⟩ := processDeposit_ok computed
  generalize hs' : { s with eth1DepositIndex := fun _ => next } = s' at applied
  have balances' : s'.balances = s.balances := by rw [← hs']
  have validators' : s'.validators = s.validators := by rw [← hs']
  have matched' : BalancesMatch s' := by
    unfold BalancesMatch at matched ⊢; rw [balances', validators']; exact matched
  have actual' (i : ℕ) : actualBalanceAt ⟨fork, s'⟩ i = actualBalanceAt ⟨fork, s⟩ i := by
    simp only [actualBalanceAt, balances']
  -- A step that credits nothing credits nothing to one key.
  have nothing (ledger : Ledger s t ∅ ∅ 0 0 0) : ∃ (key : ValidatorIndex) (amount : ℕ),
      Ledger s t ∅ ∅ 0 (fun v => if v = key then amount else 0) 0 ∧
      amount ≤ deposit.data.amount.toNat ∧ (.pectra ≤ fork → amount = 0) :=
    ⟨0, 0, by convert ledger using 1; funext v; simp, Nat.zero_le _, fun _ => rfl⟩
  -- A step that keeps the registry and the balances credits nothing.
  have unchanged (same : t = s') : Ledger s t ∅ ∅ 0 0 0 := by
    subst same
    exact Ledger.of_append (.inl (by rw [validators'])) fun v => by
      have := actual' v.toNat; exact ⟨by simp; omega, by omega⟩
  rcases applyDeposit_cases applied with same | ⟨_, _, _, rfl | ⟨-, added⟩, -, queuedEq⟩ |
    ⟨early, pending⟩
  · exact nothing (unchanged same)
  · subst queuedEq
    exact nothing <| Ledger.of_append (.inl (by rw [validators'])) fun v => by
      have := actual' v.toNat
      simp only [actualBalanceAt] at this ⊢
      exact ⟨by simp; omega, by omega⟩
  · obtain ⟨validatorsPushed, balancesPushed⟩ := addValidatorToRegistry_push added matched'
    have finalBalances : t.balances.data = s'.balances.data.push 0 := by
      rw [queuedEq]; exact balancesPushed
    refine nothing <|
      Ledger.of_append (.inr ⟨_, by rw [queuedEq, ← validators']; exact validatorsPushed⟩)
        fun v => ?_
    -- An appended zero balance reads like no balance.
    have zero : actualBalanceAt ⟨fork, t⟩ v.toNat = actualBalanceAt ⟨fork, s⟩ v.toNat := by
      rw [actualBalanceAt_push finalBalances, ← actual' v.toNat]
      split
      · rename_i at_end
        simp [actualBalanceAt, at_end]
      · rfl
    exact ⟨by simp [zero], by omega⟩
  · -- Before Electra the deposit applies at once.
    have notElectra : ¬.pectra ≤ fork := Nat.not_le_of_lt early
    rcases applyPendingDeposit_cases pending with same | ⟨index, raised⟩ | ⟨-, added⟩
    · exact nothing (unchanged same)
    · -- A known key: its balance rises by the amount.
      refine ⟨index, deposit.data.amount.toNat, Ledger.of_append
        (.inl (by rw [increaseBalance_validators raised, validators'])) fun v => ?_,
        le_rfl, fun electra => absurd electra notElectra⟩
      have raise := actualBalanceAt_increaseBalance raised v.toNat
      have := actual' v.toNat
      have iff : index.toNat = v.toNat ↔ v = index :=
        ⟨fun h => (UInt64.toNat_inj.mp h).symm, fun h => h ▸ rfl⟩
      by_cases equal : v = index
      · simp only [equal, ↓reduceIte, iff.mpr equal] at raise ⊢
        constructor <;> omega
      · simp only [equal, ↓reduceIte, mt iff.mp equal] at raise ⊢
        constructor <;> omega
    · -- A new key: the amount is the balance of a new validator at the end.
      obtain ⟨validatorsPushed, balancesPushed⟩ := addValidatorToRegistry_push added matched'
      refine ⟨UInt64.ofNat s.balances.data.size, deposit.data.amount.toNat, Ledger.of_append
        (.inr ⟨_, by rw [← validators']; exact validatorsPushed⟩) fun v => ?_,
        le_rfl, fun electra => absurd electra notElectra⟩
      have pushed := actualBalanceAt_push balancesPushed v.toNat
      rw [actual', balances'] at pushed
      rw [pushed]
      split
      · rename_i atEnd
        have key : v = UInt64.ofNat s.balances.data.size := by
          rw [← atEnd]; simp
        have empty : actualBalanceAt ⟨fork, s⟩ v.toNat = 0 := by
          simp [actualBalanceAt, atEnd]
        rw [ite_eq_left key]
        dsimp only
        omega
      · exact ⟨by split <;> omega, le_rfl⟩

/-- Writing a validator that compounds exactly when the old one did moves no balance. -/
private theorem Ledger.setValidator {i : ValidatorIndex} {old new : Validator}
    (found : getValidator s i = .ok old)
    (same : hasCompoundingWithdrawalCredential new = hasCompoundingWithdrawalCredential old)
    (set : s.setValidator i new = .ok t) : Ledger s t ∅ ∅ 0 0 0 := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read := getValidator_eq_ok_iff.mp found
  refine Ledger.of_kept rfl fun v validator located => ?_
  by_cases eq : v.toNat = i.toNat
  · rw [eq, read, Option.some.injEq] at located
    subst located
    exact ⟨new, by simp [BeaconState.putValidator, eq], same⟩
  · exact ⟨validator, by simpa [BeaconState.putValidator, Ne.symm eq] using located, rfl⟩

/-- The start of an exit moves no balance, and keeps the credentials. -/
private theorem Ledger.exit {i : ValidatorIndex}
    (computed : initiateValidatorExit config s i = .ok t) : Ledger s t ∅ ∅ 0 0 0 := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact Ledger.refl _
  · have same := exitQueue_validators_removed queue
    have one : Ledger s queued ∅ ∅ 0 0 0 := Ledger.of_eq (by rw [same.2]) (by rw [same.1])
    have two := Ledger.setValidator (old := validator)
      (by rw [getValidator_of_validators_eq same.1]; exact found) (by rfl) set
    simpa only [Finset.empty_union, add_zero] using one.trans two

theorem ledger_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks s signed = .ok t) : Ledger s t ∅ ∅ 0 0 0 :=
  Ledger.exit (processVoluntaryExit_initiates computed)

/-- A fold whose every step moves no balance and keeps the credentials does the same. -/
private theorem Ledger.foldlM {α ε : Type}
    {step : BeaconState preset fork → α → Except ε (BeaconState preset fork)} {items : List α}
    (kept : ∀ u x u', step u x = .ok u' → Ledger u u' ∅ ∅ 0 0 0)
    (computed : items.foldlM step s = .ok t) : Ledger s t ∅ ∅ 0 0 0 :=
  foldlM_ok_rel (fun u v => Ledger u v ∅ ∅ 0 0 0) Ledger.refl
    (fun one two => by simpa only [Finset.empty_union, add_zero] using one.trans two) kept computed

/-- A change of BLS credentials moves no balance, and keeps whether each validator compounds. -/
theorem ledger_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks s signed = .ok t) :
    Ledger s t ∅ ∅ 0 0 0 := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  have found := run.validatorOk
  have bls := run.blsPrefix
  have set := run.nextOk
  -- Credentials of either prefix do not compound.
  refine Ledger.setValidator found ?_ set
  simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, bls,
    eth1WithdrawalCredentials_prefix, BLS_WITHDRAWAL_PREFIX, ETH1_ADDRESS_WITHDRAWAL_PREFIX,
    COMPOUNDING_WITHDRAWAL_PREFIX]

theorem ledger_processBlsToExecutionChanges {body : BeaconBlockBody preset fork}
    (computed : processBlsToExecutionChanges config checks s body = .ok t) :
    Ledger s t ∅ ∅ 0 0 0 :=
  processBlsToExecutionChanges_step_of (fun u v => Ledger u v ∅ ∅ 0 0 0) Ledger.refl
    (fun one two => by simpa only [Finset.empty_union, add_zero] using one.trans two)
    ledger_processBlsToExecutionChange computed

/-- Queueing the excess caps one balance at the activation balance, and keeps the registry. -/
private theorem queueExcessActiveBalance_capped {electra : .pectra ≤ fork} {i : ValidatorIndex}
    (computed : queueExcessActiveBalance s electra i = .ok t) :
    t.validators.data = s.validators.data ∧ ∀ j, actualBalanceAt ⟨fork, t⟩ j =
      if j = i.toNat then min (actualBalanceAt ⟨fork, s⟩ j) preset.MIN_ACTIVATION_BALANCE.toNat
      else actualBalanceAt ⟨fork, s⟩ j := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps computed
  have read := getBalance_eq_ok_iff.mp run.balanceOk
  refine ⟨by rw [run.result_writes], fun j => ?_⟩
  -- The balance at the index becomes `min b MIN_ACTIVATION_BALANCE`, and every other stays.
  by_cases eq : j = i.toNat
  · subst eq
    simp only [actualBalanceAt, run.getElem?_balances_result, read, ↓reduceIte, Option.map_some,
      Option.getD_some, UInt64.min_def]
    -- Both minimums take the same side, since `toNat` keeps the order.
    split
    · rename_i le
      have := UInt64.le_iff_toNat_le.mp le
      omega
    · rename_i notLe
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp notLe)
      omega
  · simp [actualBalanceAt, run.getElem?_balances_result, eq]

/-- A switch to compounding converts one validator that did not compound before. -/
private theorem Ledger.switch {electra : .pectra ≤ fork} {i : ValidatorIndex}
    {validator : Validator}
    (found : s.validators.data[i.toNat]? = some validator)
    (fresh : hasCompoundingWithdrawalCredential validator = false)
    (computed : switchToCompoundingValidator s electra i = .ok t) : Ledger s t ∅ {i} 0 0 0 := by
  obtain ⟨run, after⟩ := switchToCompoundingValidator_steps computed
  have read := run.validatorOk
  rw [getValidator_eq_ok_iff, found, Option.some.injEq] at read
  obtain ⟨inside, switched⟩ := setValidator_ok run.switchedOk
  rw [← read] at switched
  -- The queueing starts from the state with the new credentials, and gives the state after.
  have queued := run.queuedOk
  rw [switched, show run.queued = t from after.symm] at queued
  obtain ⟨same, capped⟩ := queueExcessActiveBalance_capped queued
  have balances : ∀ j, actualBalanceAt ⟨fork, t⟩ j = if j = i.toNat then
      min (actualBalanceAt ⟨fork, s⟩ j) preset.MIN_ACTIVATION_BALANCE.toNat
      else actualBalanceAt ⟨fork, s⟩ j := capped
  have apart {v : ValidatorIndex} (notConv : v ∉ ({i} : Finset ValidatorIndex)) :
      v.toNat ≠ i.toNat := fun eq =>
    notConv (Finset.mem_singleton.mpr (UInt64.toNat_inj.mp eq))
  constructor
  · intro v
    rw [balances]
    split <;> simp
  · intro v _ notConv
    simp [balances, apart notConv]
  · intro v member
    rw [Finset.mem_singleton.mp member, balances]
    simp
  · intro v member _
    rw [Finset.mem_singleton.mp member, balances]
    simp
  · intro v validator' notConv located
    exact ⟨validator', by
      simpa [same, BeaconState.putValidator, Ne.symm (apart notConv)] using located, rfl⟩
  · intro v member validator' located
    rw [Finset.mem_singleton.mp member, found, Option.some.injEq] at located
    exact located ▸ fresh
  · intro v member
    rw [Finset.mem_singleton.mp member, same]
    simp [BeaconState.putValidator, hasCompoundingWithdrawalCredential,
      isCompoundingWithdrawalCredential]

/-- Queueing a consolidation moves no balance, and keeps the credentials. -/
private theorem Ledger.consolidate {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (found : s.validators.data[sourceIndex.toNat]? = some source)
    (computed : queueConsolidation config s electra sourceIndex source targetIndex = .ok t) :
    Ledger s t ∅ ∅ 0 0 0 := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  have two := Ledger.setValidator (old := source) (by rw [getValidator_eq_ok_iff]; exact found)
    (by rfl) run.writtenOk
  have one := (Ledger.of_eq (s := s) (by rfl) (by rfl)).trans two
  simpa only [Finset.empty_union, add_zero] using one.trans
    (Ledger.of_eq (t := run.result) rfl rfl)

/-- A consolidation request converts at most one validator, and moves no other balance. -/
theorem ledger_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config s electra request = .ok t) :
    ∃ conv : Finset ValidatorIndex, Ledger s t ∅ conv 0 0 0 ∧ conv.card ≤ 1 := by
  -- A validator valid for a switch has the execution address prefix, so it does not compound.
  have fresh : ∀ validator, isValidSwitchToCompoundingRequest s request validator = true →
      hasCompoundingWithdrawalCredential validator = false := by
    intro validator valid
    simp only [isValidSwitchToCompoundingRequest, hasEth1WithdrawalCredential, Bool.and_eq_true,
      beq_iff_eq] at valid
    simp [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, valid.1.1.2,
      ETH1_ADDRESS_WITHDRAWAL_PREFIX, COMPOUNDING_WITHDRAWAL_PREFIX]
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, switch, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact ⟨∅, Ledger.refl _, by simp⟩
  · exact ⟨_, Ledger.switch switch.found (fresh _ switch.valid) switched,
      (Finset.card_singleton _).le⟩
  · exact ⟨∅, Ledger.consolidate accepted.sourceAt queued, by simp⟩

/-- The deposit requests and then the withdrawal requests of a payload move no balance.

They keep the credentials. -/
theorem ledger_depositWithdrawalRequests {electra : .pectra ≤ fork}
    {deposits : List DepositRequest} {withdrawals : List WithdrawalRequest}
    {deposited withdrawn : BeaconState preset fork}
    (depositsOk : deposits.foldlM (processDepositRequest · electra ·) s = .ok deposited)
    (withdrawalsOk :
      withdrawals.foldlM (processWithdrawalRequest config · electra ·) deposited = .ok withdrawn) :
    Ledger s withdrawn ∅ ∅ 0 0 0 := by
  have one : Ledger s deposited ∅ ∅ 0 0 0 := Ledger.foldlM (fun _ _ _ ok =>
    Ledger.of_eq (by rw [balances_processDepositRequest ok])
      (by rw [validators_processDepositRequest ok])) depositsOk
  have two : Ledger deposited withdrawn ∅ ∅ 0 0 0 := by
    refine Ledger.foldlM (fun _ _ _ ok => ?_) withdrawalsOk
    rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, requested⟩
    · exact Ledger.refl _
    · exact Ledger.exit exited
    -- A partial withdrawal keeps the registry and the balances.
    · have kept := requestPartialWithdrawal_kept requested
      exact Ledger.of_eq (congrArg (·.data) kept.2.1) (congrArg (·.data) kept.1)
  simpa only [Finset.empty_union, add_zero] using one.trans two

/-- Deposit, withdrawal and consolidation requests, run in turn, move no balance but conversions. -/
private theorem ledger_requests
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork} {deposits : List DepositRequest}
    {withdrawals : List WithdrawalRequest} {consolidations : List ConsolidationRequest}
    {deposited withdrawn : BeaconState preset fork}
    -- The deposit requests take `s` to `deposited`.
    (depositsOk : deposits.foldlM (processDepositRequest · electra ·) s = .ok deposited)
    -- The withdrawal requests take `deposited` to `withdrawn`.
    (withdrawalsOk :
      withdrawals.foldlM (processWithdrawalRequest config · electra ·) deposited = .ok withdrawn)
    -- The consolidation requests take `withdrawn` to `t`.
    (consolidationsOk : consolidations.foldlM (processConsolidationRequest config · electra ·)
      withdrawn = .ok t) :
    -- The balances move only by the conversion of the validators `conv`.
    ∃ conv : Finset ValidatorIndex, Ledger s t ∅ conv 0 0 0 ∧
      -- Each consolidation request converts at most one validator.
      conv.card ≤ consolidations.length := by
  have first := ledger_depositWithdrawalRequests depositsOk withdrawalsOk
  -- Each consolidation request converts at most one validator.
  have three : ∀ (requests : List ConsolidationRequest) (u : BeaconState preset fork),
      requests.foldlM (processConsolidationRequest config · electra ·) u = .ok t →
      ∃ conv : Finset ValidatorIndex, Ledger u t ∅ conv 0 0 0 ∧ conv.card ≤ requests.length := by
    intro requests
    induction requests with
    | nil =>
      intro u ok
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
      exact ⟨∅, ok ▸ Ledger.refl u, by simp⟩
    | cons request rest ih =>
      intro u ok
      rw [List.foldlM_cons, bind_ok_iff] at ok
      obtain ⟨middle, first, others⟩ := ok
      obtain ⟨conv, ledger, card⟩ := ledger_processConsolidationRequest first
      obtain ⟨conv', ledger', card'⟩ := ih middle others
      refine ⟨conv ∪ conv', ?_, ?_⟩
      · simpa only [Finset.empty_union, add_zero] using ledger.trans ledger'
      have := Finset.card_union_le conv conv'
      simp only [List.length_cons]
      omega
  obtain ⟨conv, ledger, card⟩ := three _ _ consolidationsOk
  exact ⟨conv, by simpa only [Finset.empty_union, add_zero] using first.trans ledger, card⟩

/-- The requests of the execution layer convert at most one validator per consolidation request.

So they convert no more validators than a payload can carry consolidation requests.

They move no other balance. -/
theorem ledger_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config s body electra = .ok t) :
    ∃ conv : Finset ValidatorIndex, Ledger s t ∅ conv 0 0 0 ∧
      conv.card ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨deposited, deposits, withdrawn, withdrawals, consolidations⟩ := computed
  obtain ⟨conv, ledger, card⟩ := ledger_requests deposits withdrawals consolidations
  have bound := (body.executionRequests electra).consolidations.size_le electra.2
  refine ⟨conv, ledger, ?_⟩
  simp only [Array.length_toList] at card
  omega

/-- From Gloas, the payload of the parent changes no balance outside a set of converted validators.

The set has no more members than a payload can carry consolidation requests.

No balance rises.

A converted balance falls to no less than the smaller of its old balance and the activation balance.
-/
theorem ledger_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks s gloas body = .ok t) :
    ∃ conv : Finset ValidatorIndex, Ledger s t ∅ conv 0 0 0 ∧
      conv.card ≤ preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat := by
  have bound := (body.parentExecutionRequests gloas).consolidations.size_le_limit
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, _, _, _, _, exited, validatorRegistrations, builderRegistrations, _, _, settledOk,
      depositsOk, withdrawalsOk, consolidationsOk, buildersOk, exitsOk, -, requestedOk, -, rfl⟩
  · exact ⟨∅, Ledger.refl _, Nat.zero_le _⟩
  -- Settling the payment and the requests of builders keeps the balances and the validators.
  have settledEq := settleParentPayment_eq settledOk
  have settle := Ledger.of_eq (s := s) (t := settled) (by rw [settledEq]) (by rw [settledEq])
  -- From PQ the voluntary exits of validators follow the PQ registrations.
  have registered := Ledger.of_eq (s := exited) (t := { exited with
      validatorPqRegistrations := validatorRegistrations
      builderPqRegistrations := builderRegistrations }) rfl rfl
  have voluntary := processParentVoluntaryExits_rel
    (fun a b : BeaconState preset fork => Ledger a b ∅ ∅ 0 0 0) Ledger.refl
    (fun one two => by simpa only [Finset.empty_union, add_zero] using one.trans two)
    (fun ok => by
      rcases voluntaryExitRequest_cases ok with rfl | ⟨_, _, _, exited⟩
      · exact Ledger.refl _
      · exact Ledger.exit exited) requestedOk
  have builders := Ledger.foldlM (fun _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    exact Ledger.of_eq rfl rfl) buildersOk
  have exits := Ledger.foldlM (fun _ _ _ ok => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    exact Ledger.of_eq rfl rfl) exitsOk
  obtain ⟨conv, requests, card⟩ := ledger_requests depositsOk withdrawalsOk consolidationsOk
  refine ⟨conv, ?_, ?_⟩
  · exact ((((settle.zero_left requests).zero_right builders).zero_right exits).zero_right
      registered).zero_right voluntary |>.zero_right (Ledger.of_eq rfl rfl)
  · simp only [Array.length_toList] at card
    omega

/-- The sync aggregate step keeps the registry and the current sync committee. -/
theorem processSyncAggregate_kept {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks s altair aggregate = .ok t) :
    t.validators = s.validators ∧ t.currentSyncCommittee = s.currentSyncCommittee := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok computed
  have folded := run.nextOk
  rw [← Array.foldlM_toList] at folded
  refine foldlM_ok_invariant (fun x : BeaconState preset fork =>
    x.validators = s.validators ∧ x.currentSyncCommittee = s.currentSyncCommittee)
    (fun _ member _ held ok => ?_) ⟨rfl, rfl⟩ folded
  cases signed : member.2
  · obtain ⟨_, set⟩ := decreaseBalance_ok ((applySyncReward_ok_iff_of_unsigned signed).mp ok)
    obtain ⟨_, rfl⟩ := setBalance_ok set
    exact held
  · obtain ⟨step, rfl⟩ := applySyncReward_ok_of_signed signed ok
    -- Each of the two raises writes only the balances.
    rw [SignedSyncRewardRun.result, increaseBalance_frame step.paidOk,
      increaseBalance_frame step.raisedOk]
    exact held

/-- Each member index found for a list of keys stands for one of those keys.

Its validator holds that key. -/
private theorem countP_validatorIndexOfPubkey_le (v : ValidatorIndex) :
    ∀ {keys : List Cryptography.Bls.BLSPubkey} {members : List ValidatorIndex},
      keys.mapM (validatorIndexOfPubkey s) = .ok members →
      members.countP (fun m => m.toNat = v.toNat) ≤
        (keys.filter fun key => (s.validators.data[v.toNat]?).any (·.pubkey == key)).length
  | [], members, ok => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp
  | key :: keys, members, ok => by
    obtain ⟨m, rest, head, tail, rfl⟩ := mapM_cons_ok.mp ok
    have ih := countP_validatorIndexOfPubkey_le v tail
    by_cases same : m.toNat = v.toNat
    · have holds : (s.validators.data[v.toNat]?).any (·.pubkey == key) = true := by
        unfold validatorIndexOfPubkey at head
        split at head
        · rename_i position found
          simp only [liftAccessor_ok, liftArith, mapError_ok_iff] at head
          have position_eq := (Base.Uint64.ofNatChecked_ok_iff.mp head).2
          obtain ⟨inside, matching, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
          rw [← same, position_eq, Array.getElem?_eq_getElem inside]
          simpa using matching
        · cases head
      simp only [List.countP_cons, same, decide_true, ↓reduceIte, List.filter_cons, holds,
        List.length_cons]
      omega
    · simp only [List.countP_cons, same, decide_false, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero, List.filter_cons]
      split <;> (try simp only [List.length_cons]) <;> omega

/-- In the fold of the sync rewards, a balance moves by at most the reward for each seat. -/
private theorem foldl_syncReward_bounds (r p : ℕ) (chosen : ValidatorIndex) (j : ℕ) :
    -- The members, each with its bit, and a starting balance `b` at position `j`.
    ∀ (members : List (ValidatorIndex × Bool)) (b : ℕ),
      -- The balance after the fold is bounded above.
      members.foldl (fun balance member =>
          if member.2 then balance + (if member.1.toNat = j then r else 0) +
            (if chosen.toNat = j then p else 0)
          else if member.1.toNat = j then balance - r else balance) b ≤
        -- The bound adds `r` for each seat of the validator at `j`.
        b + r * members.countP (fun m => m.1.toNat = j) +
          -- If that validator is the proposer, it also adds `p` for each signed seat.
          (if chosen.toNat = j then p * members.countP (·.2) else 0) ∧
      -- The balance after the fold, plus `r` for each seat of the validator, is at least `b`.
      b ≤ members.foldl (fun balance member =>
          if member.2 then balance + (if member.1.toNat = j then r else 0) +
            (if chosen.toNat = j then p else 0)
          else if member.1.toNat = j then balance - r else balance) b +
        r * members.countP (fun m => m.1.toNat = j)
  | [], b => by simp
  | ⟨index, signed⟩ :: members, b => by
    obtain ⟨up, down⟩ := foldl_syncReward_bounds r p chosen j members
      (if signed then b + (if index.toNat = j then r else 0) +
        (if chosen.toNat = j then p else 0)
      else if index.toNat = j then b - r else b)
    simp only [List.foldl_cons, List.countP_cons]
    cases signed <;> by_cases h1 : index.toNat = j <;> by_cases h2 : chosen.toNat = j <;>
      simp only [h1, h2, Bool.false_eq_true, decide_true, decide_false, ↓reduceIte,
        Nat.mul_add, Nat.mul_one, Nat.add_zero] at up down ⊢ <;>
      omega

/-- The sync aggregate pays each member for each seat it signed, and charges it for the others. -/
theorem ledger_processSyncAggregate
    -- The fork is Altair or later.
    {altair : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    -- The sync aggregate takes `s` to `t`.
    (computed : processSyncAggregate config checks s altair aggregate = .ok t) :
    -- Some proposer, participant reward, proposer share and participant amounts exist.
    ∃ (proposer : ValidatorIndex) (reward : Gwei) (share : ℕ) (sync : ValidatorIndex → ℕ),
      -- The participant reward of a seat is `reward`.
      syncParticipantReward s = .ok reward ∧
      -- If the proposer share `share` is positive, the proposer of the slot is read.
      (0 < share → getBeaconProposerIndex s = .ok proposer) ∧
      -- The share is at most the proposer reward of a signed seat, for each seat of the committee.
      share ≤ preset.SYNC_COMMITTEE_SIZE.toNat *
        (reward.toNat * PROPOSER_WEIGHT.toNat /
          (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat)) ∧
      -- The participant amount of each validator is at most `reward` for each of its seats.
      (∀ v, sync v ≤ syncSeats t altair v.toNat * reward.toNat) ∧
      -- Each balance moves by its participant amount, and the proposer also gains the share.
      Ledger s t ∅ ∅ sync (fun v => if v = proposer then share else 0) 0 := by
  obtain ⟨reward, proposerReward, members, chosen, rewardOk, proposerValue, membersOk, signed,
    balances⟩ := processSyncAggregate_balance computed
  have kept := processSyncAggregate_kept computed
  have sizes := (sameSizes_processSyncAggregate computed).2
  obtain ⟨pairs, pairsDef⟩ :
      ∃ pairs, pairs = (members.zip aggregate.syncCommitteeBits.bits.toArray).toList := ⟨_, rfl⟩
  rw [← pairsDef] at signed balances
  have membersSize := (array_mapM_ok membersOk).1
  rw [Vector.size_toArray] at membersSize
  have pairsLength : pairs.length ≤ preset.SYNC_COMMITTEE_SIZE.toNat := by
    rw [pairsDef, Array.length_toList, Array.size_zip]
    exact (Nat.min_le_left _ _).trans membersSize.le
  refine ⟨chosen, reward, proposerReward.toNat * pairs.countP (·.2),
    fun v => reward.toNat * pairs.countP (fun m => m.1.toNat = v.toNat), rewardOk, ?_, ?_, ?_, ?_⟩
  · intro positive
    apply signed
    have count : 0 < pairs.countP (·.2) :=
      Nat.pos_of_ne_zero fun zero => by simp [zero] at positive
    obtain ⟨member, member_in, holds⟩ := List.countP_pos_iff.mp count
    exact ⟨member, member_in, by simpa using holds⟩
  · rw [← proposerValue, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ((List.countP_le_length).trans pairsLength)
  · intro v
    dsimp only
    rw [Nat.mul_comm (syncSeats t altair v.toNat)]
    apply Nat.mul_le_mul_left
    rw [Array.mapM_eq_mapM_toList] at membersOk
    cases listed : (s.currentSyncCommittee altair).value.pubkeys.toArray.toList.mapM
        (validatorIndexOfPubkey s) with
    | error => rw [listed] at membersOk; cases membersOk
    | ok list =>
      rw [listed] at membersOk
      have same : list.toArray = members := Except.ok.inj membersOk
      subst same
      -- The first entries of the pairs are a prefix of the members.
      have zipped : ((list.zip aggregate.syncCommitteeBits.bits.toArray.toList).countP
          fun m => decide (m.1.toNat = v.toNat)) ≤
          list.countP fun m => decide (m.toNat = v.toNat) := by
        have firsts :=
          (map_fst_zip_prefix list aggregate.syncCommitteeBits.bits.toArray.toList).sublist
        simpa [List.countP_map, Function.comp_def] using firsts.countP_le
          (p := fun m : ValidatorIndex => decide (m.toNat = v.toNat))
      have seats := countP_validatorIndexOfPubkey_le v listed
      rw [pairsDef, Array.toList_zip]
      simp only [syncSeats, kept.1, kept.2]
      exact zipped.trans seats
  · have bounds := fun v : ValidatorIndex =>
      foldl_syncReward_bounds reward.toNat proposerReward.toNat chosen v.toNat pairs
    have equal : ∀ v : ValidatorIndex, chosen.toNat = v.toNat ↔ v = chosen :=
      fun v => ⟨fun h => (UInt64.toNat_inj.mp h).symm, fun h => h ▸ rfl⟩
    have moved : ∀ v : ValidatorIndex,
        actualBalanceAt ⟨fork, t⟩ v.toNat ≤ actualBalanceAt ⟨fork, s⟩ v.toNat +
          reward.toNat * pairs.countP (fun m => m.1.toNat = v.toNat) +
          (if v = chosen then proposerReward.toNat * pairs.countP (·.2) else 0) ∧
        actualBalanceAt ⟨fork, s⟩ v.toNat ≤ actualBalanceAt ⟨fork, t⟩ v.toNat +
          reward.toNat * pairs.countP (fun m => m.1.toNat = v.toNat) := by
      intro v
      cases found : s.balances.data[v.toNat]? with
      | none =>
        have missing : t.balances.data[v.toNat]? = none := by
          rw [Array.getElem?_eq_none_iff] at found ⊢
          omega
        simp [actualBalanceAt, found, missing]
      | some balance =>
        obtain ⟨final, finalFound, finalValue⟩ := balances v.toNat balance found
        obtain ⟨up, down⟩ := bounds v balance.toNat
        rw [← finalValue] at up down
        simp only [actualBalanceAt, found, finalFound, Option.map_some, Option.getD_some]
        by_cases isChosen : v = chosen
        · subst isChosen
          simp only [↓reduceIte] at up ⊢
          exact ⟨up, down⟩
        · simp only [isChosen, ↓reduceIte, Nat.add_zero] at up ⊢
          simp only [mt (equal v).mp isChosen, ↓reduceIte, Nat.add_zero] at up
          exact ⟨up, down⟩
    exact {
      up := fun v => (moved v).1
      down := fun v _ _ => by have := (moved v).2; simp only [Pi.zero_apply]; omega
      converted := fun v member => absurd member (Finset.notMem_empty v)
      lowered := fun v member => absurd member (Finset.notMem_empty v)
      kept := fun v validator _ found => ⟨validator, by rw [kept.1]; exact found, rfl⟩
      fresh := fun v member => absurd member (Finset.notMem_empty v)
      switched := fun v member => absurd member (Finset.notMem_empty v) }

end Steps

/-! ## The index of the next deposit -/

section Index

variable {fork : Fork} {s t : BeaconState preset fork}

/-- The index of the next deposit of the deposit contract.

It is meaningful only before Heze: from Heze the state holds no such index, and it reads as zero.
-/
def depositIndexAt (s : BeaconState preset fork) : ℕ :=
  if before : fork < .hegota then (s.eth1DepositIndex before).toNat else 0

/-- A step that keeps the index of the next deposit. -/
def IndexKept (s t : BeaconState preset fork) : Prop :=
  t.eth1DepositIndex = s.eth1DepositIndex

theorem IndexKept.refl (s : BeaconState preset fork) : IndexKept s s := rfl

theorem IndexKept.trans {u : BeaconState preset fork} (one : IndexKept s u)
    (two : IndexKept u t) : IndexKept s t :=
  Eq.trans two one

/-- A step that keeps the index reads the same index of the next deposit. -/
theorem IndexKept.depositIndexAt (kept : IndexKept s t) :
    BlockLedger.depositIndexAt t = BlockLedger.depositIndexAt s := by
  unfold BlockLedger.depositIndexAt IndexKept at *
  rw [kept]

private theorem indexKept_setBalance {index : ValidatorIndex} {balance : Gwei}
    (set : s.setBalance index balance = .ok t) : IndexKept s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

private theorem indexKept_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance s index delta = .ok t) : IndexKept s t := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  exact indexKept_setBalance set

private theorem indexKept_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance s index delta = .ok t) : IndexKept s t := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  exact indexKept_setBalance set

private theorem indexKept_setValidatorAt {position : Nat} {validator : Validator}
    (set : s.setValidatorAt position validator = .ok t) : IndexKept s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  rfl

private theorem indexKept_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : s.setValidator index validator = .ok t) : IndexKept s t :=
  indexKept_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

private theorem indexKept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config s index = .ok t) : IndexKept s t := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact IndexKept.refl _
  refine IndexKept.trans ?_ (indexKept_setValidator set)
  unfold exitEpochAndUpdateChurnAtFork at queue
  split at queue
  · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
    rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
    obtain ⟨_, _, rfl, _⟩ := queue
    rfl

private theorem indexKept_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry s pubkey withdrawalCredentials amount extras = .ok t) :
    IndexKept s t :=
  (addValidatorToRegistry_eth1 computed).1

/-- Every step of an epoch that the frame laws name keeps the index of the next deposit. -/
theorem indexKeptLaws : EpochFrameLaws (@IndexKept preset fork) where
  refl := IndexKept.refl
  trans one two := one.trans two
  setValidatorAt set _ _ _ _ _ := indexKept_setValidatorAt set
  increaseBalance := indexKept_increaseBalance
  decreaseBalance := indexKept_decreaseBalance
  initiateValidatorExit := indexKept_initiateValidatorExit
  addValidatorToRegistry added _ := indexKept_addValidatorToRegistry added
  eth1DataVotes _ _ := rfl
  inactivityScores _ _ := rfl
  slashings _ _ := rfl
  randaoMixes _ _ := rfl
  historicalRoots _ _ := rfl
  historicalSummaries _ _ := rfl
  participationRecords _ := rfl
  pendingDeposits _ _ _ := rfl
  pendingConsolidations _ _ := rfl
  syncCommittees _ _ _ := rfl
  proposerLookahead _ _ := rfl
  ptcWindow _ _ := rfl
  aggregationWindow _ _ := rfl

private theorem indexKept_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config s slashedIndex whistleblowerIndex = .ok t) :
    IndexKept s t := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have cancelled : IndexKept run.whistleblowerPaid t := by
    rw [done, run.result_writes]
    rfl
  refine (indexKept_initiateValidatorExit run.exitedOk).trans <|
    ((indexKept_setValidator run.markedOk).trans ?_).trans <|
    (indexKept_decreaseBalance run.loweredOk).trans <|
    (indexKept_increaseBalance run.raisedOk).trans <|
    (indexKept_increaseBalance run.whistleblowerPaidOk).trans cancelled
  rfl

theorem indexKept_processProposerSlashing {slashing : ProposerSlashing _}
    (computed : processProposerSlashing config checks s slashing = .ok t) : IndexKept s t :=
  indexKept_slashValidator (slashValidator_of_processProposerSlashing computed)

theorem indexKept_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks s slashing = .ok t) : IndexKept s t := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  refine foldlM_ok_invariant (fun step => IndexKept s step.1)
    (fun step _ next before ok => ?_) (show IndexKept s (s, false).1 from IndexKept.refl s) folded
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact before.trans (run.result_of slashedAny (IndexKept.refl _) fun _ _ slashed =>
    indexKept_slashValidator slashed)

theorem indexKept_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks s parentSlot attestation = .ok t) :
    IndexKept s t := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    have last : IndexKept run.raised run.result := by
      rw [run.result_writes]
      rfl
    have flags : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        IndexKept s (setEpochParticipation s current participation) := by
      intro current participation
      rw [setEpochParticipation_eq]
      rfl
    exact (flags _ _).trans ((indexKept_increaseBalance run.raisedOk).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    rfl

theorem indexKept_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader s block = .ok t) : IndexKept s t := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  rfl

theorem indexKept_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks s body = .ok t) : IndexKept s t := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  rfl

theorem indexKept_processEth1Data {before : fork < .hegota} {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before s body = .ok t) : IndexKept s t := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  rw [← rest]
  rfl

theorem indexKept_processBlockExecution {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine s body bellatrix = .ok t) :
    IndexKept s t := by
  refine processBlockExecution_of_writes IndexKept (IndexKept.refl _)
    (fun one two => one.trans two) (fun withdrawn => ?_) (fun _ _ => rfl) computed
  refine processWithdrawals_of IndexKept (IndexKept.refl _) (fun _ applied => ?_) withdrawn
  apply applyExpectedWithdrawals_of_setters IndexKept IndexKept.refl
    (fun one two => one.trans two) ?_ (computed := applied)
  all_goals first
    | exact fun _ _ => rfl
    | intro _ _ _ ok
      obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases ok
      · rfl
      · exact indexKept_decreaseBalance lowered

end Index

section StartIndex

variable {fork : Fork} {state after : BeaconState preset fork}

/-- A step that keeps the index of the first deposit request. -/
def StartKept (state after : BeaconState preset fork) : Prop :=
  after.depositRequestsStartIndex = state.depositRequestsStartIndex

theorem StartKept.refl (state : BeaconState preset fork) : StartKept state state := rfl

theorem StartKept.trans {first second third : BeaconState preset fork}
    (one : StartKept first second) (two : StartKept second third) : StartKept first third :=
  Eq.trans two one

private theorem startKept_setBalance {index : ValidatorIndex} {balance : Gwei}
    (set : state.setBalance index balance = .ok after) : StartKept state after := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

private theorem startKept_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : StartKept state after := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  exact startKept_setBalance set

private theorem startKept_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : StartKept state after := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  exact startKept_setBalance set

private theorem startKept_setValidatorAt {position : Nat} {validator : Validator}
    (set : state.setValidatorAt position validator = .ok after) : StartKept state after := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  rfl

private theorem startKept_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) : StartKept state after :=
  startKept_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

private theorem startKept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : StartKept state after := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact .refl _
  · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    obtain ⟨_, rfl⟩ := setValidator_ok set
    rfl

theorem startKept_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    StartKept state after := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  rfl

/-- Every step of an epoch that the frame laws name keeps the start of the deposit requests. -/
theorem startKeptLaws : EpochFrameLaws (@StartKept preset fork) where
  refl := .refl
  trans := .trans
  setValidatorAt set _ _ _ _ _ := startKept_setValidatorAt set
  increaseBalance := startKept_increaseBalance
  decreaseBalance := startKept_decreaseBalance
  initiateValidatorExit := startKept_initiateValidatorExit
  addValidatorToRegistry added _ := startKept_addValidatorToRegistry added
  eth1DataVotes _ _ := rfl
  inactivityScores _ _ := rfl
  slashings _ _ := rfl
  randaoMixes _ _ := rfl
  historicalRoots _ _ := rfl
  historicalSummaries _ _ := rfl
  participationRecords _ := rfl
  pendingDeposits _ _ _ := rfl
  pendingConsolidations _ _ := rfl
  syncCommittees _ _ _ := rfl
  proposerLookahead _ _ := rfl
  ptcWindow _ _ := rfl
  aggregationWindow _ _ := rfl

theorem startKept_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    StartKept state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  have marked : StartKept run.marked { run.marked with slashings := run.slashings } := rfl
  rw [run.result_writes]
  exact (startKept_initiateValidatorExit run.exitedOk).trans <|
    (startKept_setValidator run.markedOk).trans <| marked.trans <|
    (startKept_decreaseBalance run.loweredOk).trans <|
    (startKept_increaseBalance run.raisedOk).trans <|
    (startKept_increaseBalance run.whistleblowerPaidOk).trans rfl

theorem startKept_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    StartKept state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    have last : StartKept run.raised run.result := by
      rw [run.result_writes]
      rfl
    refine StartKept.trans ?_ ((startKept_increaseBalance run.raisedOk).trans last)
    rw [setEpochParticipation_eq]
    rfl
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    rw [← rest]
    rfl

theorem startKept_processBlockExecution {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    StartKept state after := by
  refine processBlockExecution_of_writes StartKept (.refl _) .trans (fun withdrawn => ?_)
    (fun _ _ => rfl) computed
  refine processWithdrawals_of StartKept (.refl _) (fun _ applied => ?_) withdrawn
  refine applyExpectedWithdrawals_of_setters StartKept .refl .trans (fun ok => ?_)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) applied
  rw [applyWithdrawal_eq ok]
  rfl

end StartIndex

end BlockLedger

end EthLib.Consensus
