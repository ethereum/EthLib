module

public import EthLib.Consensus.Proofs.AggregationCommittee
import Batteries.Data.UInt
public import EthLib.Consensus.Proofs.Transition.Upgrade
public import EthLib.Consensus.Transition.UpgradePq

/-!
# Proofs: the upgrade to PQ

The upgrade to PQ keeps the size of the registry, the balances, the slot and the checkpoints.

It rewrites the key field of each validator, which then holds the request form of its leanXMSS key.

A validator without a PQ registration exits by the fork epoch.

It is an upgrade frame, so the fork boundary runs it like every other upgrade.

The window of aggregation committees reads the committees computed on the new state.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {config : Config}

/-- The validator at a position after the upgrade to PQ, from the validator there before.

A registered validator takes its keys and keeps its epochs.

Another one takes its legacy keys and exits at the current epoch, unless sooner.

It becomes withdrawable after the delay for unregistered validators, unless sooner or slashed. -/
def PqMigrated (config : Config) (pre : BeaconState preset .hegota) (index : ValidatorIndex)
    (validator migrated : Validator) : Prop :=
  match (validatorPqData pre)[index]? with
  | some pqData =>
    migrated = { validator with
      pubkey := requestPubkey ⟨pqKey pqData⟩
      xmssPubkey := ⟨pqKey pqData⟩
      vrfRoot := pqVrfRoot pqData }
  | none =>
    -- The sum of the current epoch and the delay fits 64 bits unless the validator is slashed.
    (¬ validator.slashed → (getCurrentEpoch pre).toNat +
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) ∧
      migrated = { validator with
        pubkey := requestPubkey (computeLegacyXmssPubkey validator.pubkey.bytes)
        xmssPubkey := computeLegacyXmssPubkey validator.pubkey.bytes
        vrfRoot := computeLegacyVrfRoot validator.pubkey.bytes
        exitEpoch := min validator.exitEpoch (getCurrentEpoch pre)
        withdrawableEpoch := if validator.slashed then validator.withdrawableEpoch
          else min validator.withdrawableEpoch
            (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) }

/-- A fold of insertions misses a key exactly when the start misses it and no step inserts it. -/
private theorem foldl_insert_getElem?_eq_none (registrations : List ValidatorPQRegistration)
    (map : Std.TreeMap ValidatorIndex (Vector UInt8 80)) (index : ValidatorIndex) :
    (registrations.foldl (fun map r => map.insert r.validatorIndex r.pqData) map)[index]? = none ↔
      map[index]? = none ∧ ∀ registration ∈ registrations, registration.validatorIndex ≠ index := by
  induction registrations generalizing map with
  | nil => simp
  | cons registration rest ih =>
    rw [List.foldl_cons, ih, Std.TreeMap.getElem?_insert]
    by_cases same : registration.validatorIndex = index
    · simp [same]
    · simp [same]

/-- An index has no PQ data exactly when no registration names it. -/
theorem validatorPqData_getElem?_eq_none {pre : BeaconState preset .hegota}
    {index : ValidatorIndex} :
    (validatorPqData pre)[index]? = none ↔
      ∀ registration ∈ getValidatorPqRegistrations pre, registration.validatorIndex ≠ index := by
  unfold validatorPqData
  rw [← Array.foldl_toList, foldl_insert_getElem?_eq_none]
  simp

/-- The validators after the upgrade to PQ, position by position.

The registry before it has at most 2^64 entries, since each position becomes an index. -/
theorem computeValidators_ok {pre : BeaconState preset .hegota} {validators : Array Validator}
    (computed : computeValidators config pre = .ok validators) :
    ∃ same : validators.size = pre.validators.data.size,
      pre.validators.data.size ≤ 2 ^ 64 ∧
      ∀ (position : Nat) (inside : position < pre.validators.data.size),
        PqMigrated config pre position.toUInt64 pre.validators.data[position]
          validators[position] := by
  unfold computeValidators at computed
  obtain ⟨same, images⟩ := mapIdxM_ok_getElem computed
  -- The map converts each position to a 64-bit index.
  have converted : ∀ (position : Nat) (inside : position < pre.validators.data.size),
      position < 2 ^ 64 := by
    intro position inside
    obtain ⟨index, indexOk, -⟩ := bind_ok_iff.mp (images position inside)
    exact (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (mapError_ok_iff.mp indexOk))).1
  refine ⟨same, ?_, fun position inside => ?_⟩
  · -- The position just past the largest index does not convert.
    by_contra large
    exact absurd (converted (2 ^ 64) (by omega)) (Nat.lt_irrefl _)
  · obtain ⟨index, indexOk, mapped⟩ := bind_ok_iff.mp (images position inside)
    have value := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (mapError_ok_iff.mp indexOk))).2
    have named : index = position.toUInt64 := by
      subst value
      simp
    subst named
    clear computed images
    unfold PqMigrated
    cases found : (validatorPqData pre)[position.toUInt64]? with
    | some pqData =>
      -- A registered validator takes its keys.
      rw [found] at mapped
      exact (Except.ok.inj mapped).symm
    | none =>
      -- Another one exits, and becomes withdrawable after the delay unless slashed.
      rw [found] at mapped
      cases slashed : pre.validators.data[position].slashed
      · simp only [slashed, Bool.false_eq_true, ↓reduceIte] at mapped ⊢
        obtain ⟨late, lateOk, rest⟩ := bind_ok_iff.mp mapped
        obtain ⟨fits, value⟩ :=
          addChecked_ok_iff.mp (mapError_ok_iff.mp (mapError_ok_iff.mp lateOk))
        have sum :
            late = getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY :=
          UInt64.toNat_inj.mp (by rw [value, toNat_add_of_lt fits])
        subst sum
        exact ⟨fun _ => fits, (Except.ok.inj rest).symm⟩
      · simp only [slashed, ↓reduceIte] at mapped ⊢
        exact ⟨fun notSlashed => absurd trivial notSlashed, (Except.ok.inj mapped).symm⟩

/-- The upgrade to PQ, from its five computed parts. -/
theorem upgradeToPq_ok_iff {pre : BeaconState preset .hegota} {after : BeaconState preset .pq} :
    upgradeToPq config pre = .ok after ↔
      ∃ validators payments withdrawals ptcWindow window,
        computeValidators config pre = .ok validators ∧
        computeBuilderPendingPayments pre = .ok payments ∧
        computeBuilderPendingWithdrawals pre = .ok withdrawals ∧
        cutPtcWindow .pq (pre.ptcWindow (by decide)) = .ok ptcWindow ∧
        initializeAggregationCommitteeWindow config
            (upgradePqFields config pre validators payments withdrawals ptcWindow) = .ok window ∧
        after = { upgradePqFields config pre validators payments withdrawals ptcWindow with
          aggregationCommitteeWindow := fun _ => window } := by
  unfold upgradeToPq liftAccessor liftSsz
  simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq]
  constructor
  · rintro ⟨validators, computed, payments, paid, withdrawals, withdrawn, ptcWindow, cut, window,
      initialized, rfl⟩
    exact ⟨validators, payments, withdrawals, ptcWindow, window, computed, paid, withdrawn, cut,
      initialized, rfl⟩
  · rintro ⟨validators, payments, withdrawals, ptcWindow, window, computed, paid, withdrawn, cut,
      initialized, rfl⟩
    exact ⟨validators, computed, payments, paid, withdrawals, withdrawn, ptcWindow, cut, window,
      initialized, rfl⟩

/-- The upgrade to PQ cuts each payload committee of the window to its first members. -/
theorem upgradeToPq_ptcWindow {pre : BeaconState preset .hegota} {after : BeaconState preset .pq}
    (upgraded : upgradeToPq config pre = .ok after) :
    cutPtcWindow .pq (pre.ptcWindow (by decide)) = .ok (after.ptcWindow (by decide)) := by
  obtain ⟨_, _, _, _, _, -, -, -, cut, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
  exact cut

/-- A payload committee of PQ is no larger than one of Hegotá, when the upgrade to PQ succeeds. -/
theorem upgradeToPq_ptcFits {pre : BeaconState preset .hegota} {after : BeaconState preset .pq}
    (upgraded : upgradeToPq config pre = .ok after) :
    (ptcSize preset .pq).toNat ≤ (ptcSize preset .hegota).toNat :=
  (cutPtcWindow_ok_iff.mp (upgradeToPq_ptcWindow upgraded)).1

/-- After the upgrade to PQ, the payload committee of a slot is the one before, cut.

It keeps the first members, as many as a committee of PQ has.

A lookup that fails before the upgrade fails after it, with the same error. -/
theorem upgradeToPq_getPtc {pre : BeaconState preset .hegota} {after : BeaconState preset .pq}
    (upgraded : upgradeToPq config pre = .ok after) (slot : Slot) :
    getPtc config after (by decide) slot =
      (getPtc config pre (by decide) slot).map (cutPtc .pq (upgradeToPq_ptcFits upgraded)) := by
  have sameSlot : after.slot = pre.slot := by
    obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    rfl
  exact getPtc_of_cutPtcWindow sameSlot (upgradeToPq_ptcWindow upgraded) _ slot

/-- A migrated validator holds the request form of its leanXMSS key. -/
private theorem PqMigrated.keysAt {pre : BeaconState preset .hegota} {index : ValidatorIndex}
    {validator migrated : Validator} (holds : PqMigrated config pre index validator migrated) :
    migrated.KeysAt .pq := by
  unfold PqMigrated at holds
  split at holds
  · subst holds
    simp [Validator.KeysAt]
  · obtain ⟨-, rfl⟩ := holds
    simp [Validator.KeysAt]

/-- A migrated validator keeps its slashed flag, its effective balance and its credentials. -/
theorem PqMigrated.kept {pre : BeaconState preset .hegota} {index : ValidatorIndex}
    {validator migrated : Validator} (holds : PqMigrated config pre index validator migrated) :
    migrated.slashed = validator.slashed ∧
      migrated.effectiveBalance = validator.effectiveBalance ∧
      migrated.withdrawalCredentials = validator.withdrawalCredentials := by
  unfold PqMigrated at holds
  split at holds
  · subst holds
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨-, rfl⟩ := holds
    exact ⟨rfl, rfl, rfl⟩

/-- A migrated validator keeps its activation epoch. -/
theorem PqMigrated.activationEpoch {pre : BeaconState preset .hegota} {index : ValidatorIndex}
    {validator migrated : Validator} (holds : PqMigrated config pre index validator migrated) :
    migrated.activationEpoch = validator.activationEpoch := by
  unfold PqMigrated at holds
  split at holds
  · subst holds
    rfl
  · obtain ⟨-, rfl⟩ := holds
    rfl

/-- A migrated validator keeps a delay between its exit and its withdrawal.

The delay must be at most the delay for unregistered validators. -/
theorem PqMigrated.withdrawalDelay {pre : BeaconState preset .hegota}
    {index : ValidatorIndex} {validator migrated : Validator}
    (holds : PqMigrated config pre index validator migrated) {delay : Nat}
    (short : delay ≤ config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (ordered : validator.exitEpoch.toNat + delay ≤ validator.withdrawableEpoch.toNat) :
    migrated.exitEpoch.toNat + delay ≤ migrated.withdrawableEpoch.toNat := by
  unfold PqMigrated at holds
  split at holds
  · subst holds
    exact ordered
  · obtain ⟨fits, rfl⟩ := holds
    cases slashed : validator.slashed
    · have sum := toNat_add_of_lt (fits (by simp [slashed]))
      simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_min, sum]
      omega
    · simp only [↓reduceIte, UInt64.toNat_min]
      omega

/-- A migrated validator withdraws no later than before.

It keeps its withdrawable epoch, or withdraws at the current epoch plus the unregistered delay. -/
theorem PqMigrated.withdrawableEpoch_le {pre : BeaconState preset .hegota}
    {index : ValidatorIndex} {validator migrated : Validator}
    (holds : PqMigrated config pre index validator migrated) :
    migrated.withdrawableEpoch.toNat ≤ validator.withdrawableEpoch.toNat ∧
      (migrated.withdrawableEpoch.toNat = validator.withdrawableEpoch.toNat ∨
        migrated.withdrawableEpoch.toNat = (getCurrentEpoch pre).toNat +
          config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) := by
  unfold PqMigrated at holds
  split at holds
  · subst holds
    exact ⟨Nat.le_refl _, Or.inl rfl⟩
  · obtain ⟨fits, rfl⟩ := holds
    cases slashed : validator.slashed
    · have sum := toNat_add_of_lt (fits (by simp [slashed]))
      simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_min, sum]
      omega
    · simp

/-- The delay for unregistered validators is at least the least withdrawal delay.

The upgrade to PQ then keeps each assigned exit at least the least delay before its withdrawal. -/
def Config.WithdrawalDelaysOrdered (config : Config) : Prop :=
  config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
    config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

/-- The mainnet configuration orders the two withdrawal delays: 256 epochs, then 16384. -/
theorem Config.withdrawalDelaysOrdered_mainnet : Config.mainnet.WithdrawalDelaysOrdered := by
  unfold Config.WithdrawalDelaysOrdered
  decide

/-- The minimal configuration orders the two withdrawal delays: 256 epochs, then 16384. -/
theorem Config.withdrawalDelaysOrdered_minimal : Config.minimal.WithdrawalDelaysOrdered := by
  unfold Config.WithdrawalDelaysOrdered
  decide

/-- The least withdrawal delay is at least one epoch.

From PQ a legacy deposit then makes a validator that is not yet withdrawn at the next epoch.

The replay of a block also assumes it. -/
def Config.WithdrawalDelayPositive (config : Config) : Prop :=
  0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

/-- The least withdrawal delay of the mainnet configuration is 256 epochs, so at least one. -/
theorem Config.withdrawalDelayPositive_mainnet : Config.mainnet.WithdrawalDelayPositive := by
  unfold Config.WithdrawalDelayPositive
  decide

/-- The least withdrawal delay of the minimal configuration is 256 epochs, so at least one. -/
theorem Config.withdrawalDelayPositive_minimal : Config.minimal.WithdrawalDelayPositive := by
  unfold Config.WithdrawalDelayPositive
  decide

/-- A migrated validator withdraws no earlier than it exits, when it did so before. -/
private theorem PqMigrated.exitsOrdered {pre : BeaconState preset .hegota}
    {index : ValidatorIndex} {validator migrated : Validator}
    (holds : PqMigrated config pre index validator migrated)
    (ordered : validator.exitEpoch ≤ validator.withdrawableEpoch) :
    migrated.exitEpoch ≤ migrated.withdrawableEpoch := by
  rw [UInt64.le_iff_toNat_le] at ordered ⊢
  simpa using holds.withdrawalDelay (Nat.zero_le _) (by simpa using ordered)

/-- A migrated validator keeps an exit epoch that was set. -/
theorem PqMigrated.exitEpoch_ne {pre : BeaconState preset .hegota}
    {index : ValidatorIndex} {validator migrated : Validator}
    (holds : PqMigrated config pre index validator migrated)
    (assigned : validator.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    migrated.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  unfold PqMigrated at holds
  split at holds
  · subst holds
    exact assigned
  · obtain ⟨-, rfl⟩ := holds
    intro far
    change min validator.exitEpoch (getCurrentEpoch pre) = FAR_FUTURE_EPOCH at far
    -- The lowered exit is at most the old one, so the old one is the largest epoch too.
    have lower : min validator.exitEpoch (getCurrentEpoch pre) ≤ validator.exitEpoch := by
      simp only [UInt64.le_iff_toNat_le, UInt64.toNat_min]
      omega
    rw [far] at lower
    exact assigned (UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr (by
      have := validator.exitEpoch.toNat_lt
      change validator.exitEpoch.toNat ≤ 2 ^ 64 - 1
      omega)) lower)

/-- The upgrade to PQ registers the computed validators. -/
private theorem upgradeToPq_validators {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after) :
    ∃ validators, computeValidators config pre = .ok validators ∧
      after.validators.data = validators := by
  obtain ⟨validators, -, -, -, -, computedValidators, -, -, -, -, rfl⟩ :=
    upgradeToPq_ok_iff.mp computed
  exact ⟨validators, computedValidators, rfl⟩

/-- The upgrade to PQ keeps the size of the registry. -/
theorem upgradeToPq_validators_size {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after) :
    after.validators.data.size = pre.validators.data.size := by
  obtain ⟨validators, computedValidators, same⟩ := upgradeToPq_validators computed
  rw [same]
  exact (computeValidators_ok computedValidators).1

/-- After the upgrade to PQ, each validator holds the request form of its leanXMSS key. -/
theorem upgradeToPq_keysOfFork {pre : BeaconState preset .hegota} {after : BeaconState preset .pq}
    (computed : upgradeToPq config pre = .ok after) : KeysOfFork after := by
  obtain ⟨validators, computedValidators, same⟩ := upgradeToPq_validators computed
  obtain ⟨size, -, migrated⟩ := computeValidators_ok computedValidators
  intro validator member
  rw [same] at member
  obtain ⟨position, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  exact (migrated position (size ▸ inside)).keysAt

/-- Each builder of PQ that the upgrade computes holds the request form of its leanXMSS key. -/
theorem computeBuilders_keysAt {pre : BeaconState preset .hegota} {builder : Builder}
    (member : builder ∈ (computeBuilders pre).data) : builder.KeysAt .pq := by
  simp only [computeBuilders, Array.mem_map] at member
  obtain ⟨old, -, rfl⟩ := member
  rw [Builder.KeysAt, ite_eq_left (show Fork.pq ≤ Fork.pq by decide)]
  split <;> rfl

/-- After the upgrade to PQ, each builder holds the request form of its leanXMSS key. -/
theorem upgradeToPq_builderKeysOfFork {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after) :
    BuilderKeysOfFork after := by
  obtain ⟨validators, payments, withdrawals, ptcWindow, window, -, -, -, -, -, rfl⟩ :=
    upgradeToPq_ok_iff.mp computed
  exact fun _ _ member => computeBuilders_keysAt member

/-- The upgrade to PQ migrates the validator at each position: new keys, or legacy keys and an exit.
-/
theorem upgradeToPq_validator {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after)
    {position : Nat} {validator : Validator}
    (found : pre.validators.data[position]? = some validator) :
    ∃ migrated, after.validators.data[position]? = some migrated ∧
      PqMigrated config pre position.toUInt64 validator migrated := by
  obtain ⟨validators, computedValidators, same⟩ := upgradeToPq_validators computed
  obtain ⟨size, -, migrated⟩ := computeValidators_ok computedValidators
  obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  refine ⟨validators[position], ?_, migrated position inside⟩
  rw [same]
  exact Array.getElem?_eq_getElem (size ▸ inside)

/-- A validator without a PQ registration has exited by the fork epoch, after the upgrade to PQ.

Unless slashed, it becomes withdrawable at most the unregistered delay after the fork epoch.

A slashed one keeps its withdrawable epoch. -/
theorem upgradeToPq_exit_of_unregistered {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after)
    {position : Nat} {validator : Validator}
    (found : pre.validators.data[position]? = some validator)
    (unregistered : ∀ registration ∈ getValidatorPqRegistrations pre,
      registration.validatorIndex ≠ position.toUInt64) :
    ∃ migrated, after.validators.data[position]? = some migrated ∧
      migrated.exitEpoch = min validator.exitEpoch (getCurrentEpoch pre) ∧
      (validator.slashed → migrated.withdrawableEpoch = validator.withdrawableEpoch) ∧
      (¬ validator.slashed → migrated.withdrawableEpoch.toNat =
        min validator.withdrawableEpoch.toNat ((getCurrentEpoch pre).toNat +
          config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)) := by
  obtain ⟨migrated, found', holds⟩ := upgradeToPq_validator computed found
  refine ⟨migrated, found', ?_⟩
  unfold PqMigrated at holds
  rw [validatorPqData_getElem?_eq_none.mpr unregistered] at holds
  obtain ⟨fits, rfl⟩ := holds
  refine ⟨rfl, fun slashed => by simp [slashed], fun slashed => ?_⟩
  simp only [slashed, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_min,
    toNat_add_of_lt (fits slashed)]

/-- The upgrade to PQ sets a later exit of a validator without a PQ registration to the fork epoch.

That includes a validator not yet exiting, and its activation epoch does not change.

So it keeps the seed lookahead and one epoch before its exit only if it activated that early. -/
theorem upgradeToPq_exitEpoch_eq_of_unregistered {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after)
    {position : Nat} {validator : Validator}
    (found : pre.validators.data[position]? = some validator)
    (unregistered : ∀ registration ∈ getValidatorPqRegistrations pre,
      registration.validatorIndex ≠ position.toUInt64)
    (later : getCurrentEpoch pre < validator.exitEpoch) :
    ∃ migrated, after.validators.data[position]? = some migrated ∧
      migrated.exitEpoch = getCurrentEpoch pre ∧
      migrated.activationEpoch = validator.activationEpoch := by
  obtain ⟨migrated, read, exit, -⟩ := upgradeToPq_exit_of_unregistered computed found unregistered
  obtain ⟨moved, movedRead, holds⟩ := upgradeToPq_validator computed found
  obtain rfl := Option.some.inj (movedRead.symm.trans read)
  refine ⟨moved, read, ?_, holds.activationEpoch⟩
  apply UInt64.toNat_inj.mp
  rw [exit, UInt64.toNat_min, Nat.min_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp later))]

/-- After the upgrade to PQ, a position is active in an epoch exactly as the rule below says.

It is active when it was active before.

Either the epoch is before the fork epoch or a PQ registration names the position.

A registration of a legacy key does not count. -/
theorem upgradeToPq_isActiveAt {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after)
    (epoch : Epoch) (position : Nat) :
    isActiveAt after epoch position = (isActiveAt pre epoch position &&
      (decide (epoch < getCurrentEpoch pre) ||
        (getValidatorPqRegistrations pre).any (·.validatorIndex == position.toUInt64))) := by
  unfold isActiveAt
  cases found : pre.validators.data[position]? with
  | none =>
    -- Past the end of the registry, the position is inactive before and after.
    have size := upgradeToPq_validators_size computed
    have outside := Array.getElem?_eq_none_iff.mp found
    rw [Array.getElem?_eq_none (by omega)]
    rfl
  | some validator =>
    obtain ⟨migrated, found', holds⟩ := upgradeToPq_validator computed found
    rw [found']
    unfold PqMigrated at holds
    split at holds
    · -- A registered validator keeps its epochs, and some registration names it.
      rename_i pqData present
      subst holds
      have named : (getValidatorPqRegistrations pre).any
          (·.validatorIndex == position.toUInt64) = true := by
        by_contra none
        rw [Bool.not_eq_true, Array.any_eq_false'] at none
        have missing := (validatorPqData_getElem?_eq_none (index := position.toUInt64)).mpr
          fun registration member same =>
            none registration member (by simp [same])
        rw [present] at missing
        cases missing
      simp only [Option.map_some, Option.getD_some, isActiveValidator, named, Bool.or_true,
        Bool.and_true]
    · -- An unregistered validator exits by the fork epoch, and no registration names it.
      rename_i missing
      obtain ⟨-, rfl⟩ := holds
      have unnamed : (getValidatorPqRegistrations pre).any
          (·.validatorIndex == position.toUInt64) = false := by
        rw [Array.any_eq_false']
        exact fun registration member same =>
          validatorPqData_getElem?_eq_none.mp missing registration member (by simpa using same)
      simp only [Option.map_some, Option.getD_some, isActiveValidator, unnamed, Bool.or_false]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
        UInt64.lt_iff_toNat_lt, UInt64.toNat_min]
      omega

/-- A validator that no PQ registration names is inactive from the upgrade epoch on. -/
theorem upgradeToPq_isActiveAt_eq_false_of_unregistered {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq}
    -- The state upgrades from Heze to PQ.
    (computed : upgradeToPq config pre = .ok after)
    -- No PQ registration names the position.
    {position : Nat} (unregistered : ∀ registration ∈ getValidatorPqRegistrations pre,
      registration.validatorIndex ≠ position.toUInt64)
    -- The epoch is the upgrade epoch or later.
    {epoch : Epoch} (late : getCurrentEpoch pre ≤ epoch) :
    -- The position is inactive in that epoch.
    isActiveAt after epoch position = false := by
  have none : (getValidatorPqRegistrations pre).any (·.validatorIndex == position.toUInt64) =
      false := by
    rw [Array.any_eq_false']
    intro registration member same
    exact unregistered registration member (by simpa using same)
  rw [upgradeToPq_isActiveAt computed, decide_eq_false (UInt64.not_lt.mpr late), none]
  simp

/-- The upgrade to PQ is an upgrade frame. -/
theorem upgradeFrame_upgradeToPq {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after) :
    UpgradeFrame config pre after := by
  have size := upgradeToPq_validators_size computed
  have keys := upgradeToPq_keysOfFork computed
  have builderKeys := upgradeToPq_builderKeysOfFork computed
  -- Each validator after it is the migrated validator at its position before it.
  have migrated : ∀ (position : Nat) (inside : position < after.validators.data.size),
      PqMigrated config pre position.toUInt64 pre.validators.data[position]
        after.validators.data[position] := by
    intro position inside
    obtain ⟨migrated, found, holds⟩ :=
      upgradeToPq_validator computed (Array.getElem?_eq_getElem (size ▸ inside))
    rw [Array.getElem?_eq_getElem inside] at found
    cases found
    exact holds
  obtain ⟨validators, payments, withdrawals, ptcWindow, window, -, -, -, -, -, rfl⟩ :=
    upgradeToPq_ok_iff.mp computed
  exact {
    forward := by decide
    slot := rfl
    finalized := rfl
    previousJustified := rfl
    currentJustified := rfl
    justificationBits := rfl
    blockRoots := rfl
    genesisValidatorsRoot := rfl
    previousVersion := rfl
    currentVersion := rfl
    registryGrows := Nat.le_of_eq size.symm
    pubkeysPrefix := fun early => absurd early (by decide)
    pubkeysDistinct := fun early => absurd early (by decide)
    balancesMatch := fun holds => by
      unfold BalancesMatch at holds ⊢
      rw [size]
      exact holds
    exitsOrdered := fun holds validator member => by
      obtain ⟨position, inside, rfl⟩ := Array.mem_iff_getElem.mp member
      exact (migrated position inside).exitsOrdered (holds _ (Array.getElem_mem _))
    aligned := fun _ holds validator member => by
      obtain ⟨position, inside, rfl⟩ := Array.mem_iff_getElem.mp member
      rw [(migrated position inside).kept.2.1]
      exact holds _ (Array.getElem_mem _)
    -- Both lists of flags carry over as the same sequences.
    flags := fun _ current position flagged => by
      obtain ⟨flags, found, set⟩ := flagged
      exact ⟨flags, by cases current <;> exact found, set⟩
    slashed := fun position => by
      unfold slashedFlagAt
      by_cases inside : position < pre.validators.data.size
      · rw [Array.getElem?_eq_getElem (size.symm ▸ inside), Array.getElem?_eq_getElem inside]
        simp [(migrated position (size.symm ▸ inside)).kept.1]
      · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    sweepStartInside := fun holds _ => by
      rw [size]
      exact holds (by decide)
    -- The builders map one to one.
    builderSweepStartInside := fun holds _ => by
      have grows : (computeBuilders pre).data.size = (pre.builders (by decide)).data.size := by
        simp [computeBuilders]
      rcases holds (by decide) with inside | zero
      · exact .inl (Nat.lt_of_lt_of_eq inside grows.symm)
      · exact .inr zero
    partialWithdrawalsInside := fun holds _ entry member => by
      rw [size]
      exact holds (by decide) entry member
    registryIndexable := fun holds => by
      unfold BeaconState.RegistryIndexable at holds ⊢
      rw [size]
      exact holds
    keysOfFork := fun _ => keys
    builderKeysOfFork := fun _ => builderKeys }

/-- After the upgrade to PQ, the state reads the aggregation committees computed on the new state.

The slot must be in the current epoch or the lookahead; the lookahead and the window fit 64 bits.
-/
theorem upgradeToPq_getAggregationCommittee {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after)
    {slot : Slot} (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (current : getCurrentEpoch after ≤ computeEpochAtSlot preset slot)
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fits : (getCurrentEpoch after).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (index : CommitteeIndex) :
    getAggregationCommittee after (Nat.le_refl _) slot index =
      (computeAggregationCommittees config after slot >>= (aggregationCommitteeAt · index)) := by
  obtain ⟨validators, payments, withdrawals, ptcWindow, window, -, -, -, -, initialized, rfl⟩ :=
    upgradeToPq_ok_iff.mp computed
  -- The committees read no window, so the state before the window gives the same ones.
  exact windowAggregationCommittee_initialize initialized positive current lookahead fits
    windowFits index

end EthLib.Consensus
