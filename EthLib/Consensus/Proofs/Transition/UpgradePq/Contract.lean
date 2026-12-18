module

public import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.PayloadTimeliness
import EthLib.Consensus.Proofs.Transition.UpgradePq.BuilderKeys
import EthLib.Consensus.Proofs.Transition.UpgradePq.DepositKeys
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the contract of the upgrade to PQ

The upgrade of a Heze state to PQ, field by field, as [EIP-8530] specifies it.

It succeeds exactly when five conditions hold:

- the registry fits 64-bit indices;
- for each unregistered validator not slashed, the current epoch plus the delay fits 64 bits;
- each payment slot with a bid names a builder;
- the quorum and the window of aggregation committees compute;
- and a PQ payload committee is no larger.

Each field of the result is then stated in terms of the Heze state.

Two fields also read the result.

The pending deposits read its validators.

The window of aggregation committees is computed on it with that window empty.

[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#key-migration
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {config : Config}

/-- Two arrays that hold, at each position of a third one, one image of its entry are equal. -/
private theorem eq_of_getElem?_some {α β : Type} {xs : Array α} {ys zs : Array β}
    {f : Nat → α → β} (ySize : ys.size = xs.size) (zSize : zs.size = xs.size)
    (yImages : ∀ (i : Nat) (x : α), xs[i]? = some x → ys[i]? = some (f i x))
    (zImages : ∀ (i : Nat) (x : α), xs[i]? = some x → zs[i]? = some (f i x)) : ys = zs := by
  apply Array.ext_getElem?
  intro i
  cases found : xs[i]? with
  | none =>
    have outside := Array.getElem?_eq_none_iff.mp found
    rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
  | some x => rw [yImages i x found, zImages i x found]

/-- Two lists of a state with the same elements are equal. -/
private theorem forkList_ext {switch fork : Fork} {α : Type} {limit : Nat}
    {progressive : Option Nat} {l m : ForkList switch fork α limit progressive}
    (same : l.data = m.data) : l = m := by
  cases l
  cases m
  cases same
  rfl

/-- Two progressive lists with the same elements are equal. -/
private theorem progressiveList_ext {α : Type} {l m : ProgressiveList α} (same : l.data = m.data) :
    l = m := by
  cases l
  cases m
  cases same
  rfl

/-- The PQ data of an index is that of the last registration that names it. -/
private theorem validatorPqData_getElem?_eq (pre : BeaconState preset .hegota)
    (k : ValidatorIndex) :
    (validatorPqData pre)[k]? =
      ((getValidatorPqRegistrations pre).findRev? (·.validatorIndex == k)).map (·.pqData) := by
  unfold validatorPqData
  generalize getValidatorPqRegistrations pre = rs
  obtain ⟨rs⟩ := rs
  rw [← List.reverse_reverse rs]
  generalize rs.reverse = s
  induction s with
  | nil => simp
  | cons r s ih =>
    simp at ih
    by_cases key : r.validatorIndex = k <;> simp [Std.TreeMap.getElem?_insert, key, ih]

/-- The validators of PQ that the upgrade computes, position by position, and when it succeeds. -/
private theorem computeValidators_eq_ok_iff {pre : BeaconState preset .hegota}
    {validators : Array Validator} :
    computeValidators config pre = .ok validators ↔
      validators.size = pre.validators.data.size ∧ pre.validators.data.size ≤ 2 ^ 64 ∧
      (∀ (position : Nat) (validator : Validator),
        pre.validators.data[position]? = some validator →
          validators[position]? = some
            (match (getValidatorPqRegistrations pre).findRev?
                (·.validatorIndex == position.toUInt64) with
            | some registration =>
              { validator with
                pubkey := requestPubkey ⟨pqKey registration.pqData⟩
                xmssPubkey := ⟨pqKey registration.pqData⟩
                vrfRoot := pqVrfRoot registration.pqData }
            | none =>
              { validator with
                pubkey := requestPubkey (computeLegacyXmssPubkey validator.pubkey.bytes)
                xmssPubkey := computeLegacyXmssPubkey validator.pubkey.bytes
                vrfRoot := computeLegacyVrfRoot validator.pubkey.bytes
                exitEpoch := min validator.exitEpoch (getCurrentEpoch pre)
                withdrawableEpoch := if validator.slashed then validator.withdrawableEpoch
                  else min validator.withdrawableEpoch
                    (getCurrentEpoch pre +
                      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) })) ∧
      ∀ (position : Nat) (validator : Validator),
        pre.validators.data[position]? = some validator →
          (getValidatorPqRegistrations pre).findRev? (·.validatorIndex == position.toUInt64) =
              none →
            validator.slashed = false →
              (getCurrentEpoch pre).toNat +
                  config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 := by
  -- The forward direction reads each migrated validator.
  have forward : ∀ {validators : Array Validator},
      computeValidators config pre = .ok validators →
      validators.size = pre.validators.data.size ∧ pre.validators.data.size ≤ 2 ^ 64 ∧
      (∀ (position : Nat) (validator : Validator),
        pre.validators.data[position]? = some validator →
          validators[position]? = some
            (match (getValidatorPqRegistrations pre).findRev?
                (·.validatorIndex == position.toUInt64) with
            | some registration =>
              { validator with
                pubkey := requestPubkey ⟨pqKey registration.pqData⟩
                xmssPubkey := ⟨pqKey registration.pqData⟩
                vrfRoot := pqVrfRoot registration.pqData }
            | none =>
              { validator with
                pubkey := requestPubkey (computeLegacyXmssPubkey validator.pubkey.bytes)
                xmssPubkey := computeLegacyXmssPubkey validator.pubkey.bytes
                vrfRoot := computeLegacyVrfRoot validator.pubkey.bytes
                exitEpoch := min validator.exitEpoch (getCurrentEpoch pre)
                withdrawableEpoch := if validator.slashed then validator.withdrawableEpoch
                  else min validator.withdrawableEpoch
                    (getCurrentEpoch pre +
                      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) })) ∧
      ∀ (position : Nat) (validator : Validator),
        pre.validators.data[position]? = some validator →
          (getValidatorPqRegistrations pre).findRev? (·.validatorIndex == position.toUInt64) =
              none →
            validator.slashed = false →
              (getCurrentEpoch pre).toNat +
                  config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 := by
    intro validators computed
    obtain ⟨same, fits, migrated⟩ := computeValidators_ok computed
    refine ⟨same, fits, fun position validator found => ?_,
      fun position validator found missing notSlashed => ?_⟩
    · obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
      have holds := migrated position inside
      unfold PqMigrated at holds
      rw [Array.getElem?_eq_getElem (same ▸ inside)]
      cases last : (getValidatorPqRegistrations pre).findRev?
          (·.validatorIndex == position.toUInt64) with
      | some registration =>
        rw [validatorPqData_getElem?_eq, last] at holds
        exact congrArg some holds
      | none =>
        rw [validatorPqData_getElem?_eq, last] at holds
        exact congrArg some holds.2
    · obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
      have holds := migrated position inside
      unfold PqMigrated at holds
      rw [validatorPqData_getElem?_eq, missing] at holds
      exact holds.1 (by simp [notSlashed])
  refine ⟨forward, fun ⟨same, fits, images, delays⟩ => ?_⟩
  -- Each step succeeds, so the map returns validators with the same images.
  obtain ⟨outputs, computed⟩ : ∃ outputs, computeValidators config pre = .ok outputs := by
    unfold computeValidators
    refine mapIdxM_exists_ok fun position inside => ?_
    have converted : ofNatChecked position = .ok position.toUInt64 :=
      ofNatChecked_ok_iff.mpr ⟨by omega, by simp; omega⟩
    simp only [liftAccessor, liftArith, converted, Except.mapError, bind, Except.bind]
    cases data : (validatorPqData pre)[position.toUInt64]? with
    | some pqData => exact ⟨_, rfl⟩
    | none =>
      cases slashed : pre.validators.data[position].slashed
      · have missing : (getValidatorPqRegistrations pre).findRev?
            (·.validatorIndex == position.toUInt64) = none := by
          rw [validatorPqData_getElem?_eq] at data
          simpa using data
        have sum := delays position _ (Array.getElem?_eq_getElem inside) missing slashed
        simp [addChecked_of_lt sum, pure, Except.pure]
      · simp [pure, Except.pure]
  obtain ⟨same', -, images', -⟩ := forward computed
  rw [computed, eq_of_getElem?_some same' same images' images]

/-- The keys of a list of registrations hold a key exactly when one registration has it. -/
private theorem contains_map_builderPubkey (registrations : Array BuilderPQRegistration)
    (key : BLSPubkey) :
    (registrations.map (·.builderPubkey)).contains key =
      registrations.any (·.builderPubkey == key) := by
  rw [Bool.eq_iff_iff]
  simp only [Array.contains_iff_mem, Array.mem_map, Array.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨registration, member, same⟩ =>
      let ⟨i, inside, at_⟩ := Array.mem_iff_getElem.mp member
      ⟨i, inside, at_ ▸ same⟩,
    fun ⟨i, inside, same⟩ => ⟨_, Array.getElem_mem inside, same⟩⟩

/-- One payment slot at the upgrade: a slot with a bid needs its builder, and stays or empties. -/
private theorem paymentStep_ok_iff {pre : BeaconState preset .hegota}
    {registered : Array BLSPubkey} {payment result : BuilderPendingPayment} :
    (do
      if payment.withdrawal.amount == 0 then return payment
      let builder ← liftAccessor (getBuilder pre (by decide) payment.withdrawal.builderIndex)
      return if registered.contains builder.pubkey then payment else .empty :
        Except TransitionError BuilderPendingPayment) = .ok result ↔
      (payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size) ∧
      result = if payment.withdrawal.amount = 0 ∨
          ((pre.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]?).any
            fun builder => registered.contains builder.pubkey
        then payment else .empty := by
  by_cases empty : payment.withdrawal.amount = 0
  · simp only [empty, beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      true_or, ne_eq, not_true_eq_false, false_implies, true_and]
    exact eq_comm
  · have nonzero : (payment.withdrawal.amount == 0) = false := by simpa using empty
    cases data : (pre.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]? with
    | none =>
      have outside := Array.getElem?_eq_none_iff.mp data
      simp only [nonzero, Bool.false_eq_true, ↓reduceIte, getBuilder, data, liftAccessor,
        Except.mapError, bind, Except.bind, reduceCtorEq, false_iff, not_and]
      intro fits
      exact absurd (fits empty) (by omega)
    | some builder =>
      have inside := (Array.getElem?_eq_some_iff.mp data).1
      simp only [nonzero, Bool.false_eq_true, ↓reduceIte, getBuilder, data, liftAccessor,
        Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq, empty,
        false_or, Option.any_some]
      exact ⟨fun same => ⟨fun _ => inside, same.symm⟩, fun ⟨_, same⟩ => same.symm⟩

/-- The payment slots of PQ that the upgrade computes, slot by slot, and when it succeeds. -/
private theorem computeBuilderPendingPayments_eq_ok_iff {pre : BeaconState preset .hegota}
    {out : BuilderPendingPayments preset} :
    computeBuilderPendingPayments pre = .ok out ↔
      (∀ payment ∈ (pre.builderPendingPayments (by decide)).elements,
        payment.withdrawal.amount ≠ 0 →
          payment.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size) ∧
      ∀ (slot : Nat) (inside : slot < 2 * preset.SLOTS_PER_EPOCH.toNat),
        out.elements[slot] =
          let payment := (pre.builderPendingPayments (by decide)).elements[slot]
          if payment.withdrawal.amount = 0 ∨
              ((pre.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]?).any
                fun builder =>
                  (getBuilderPqRegistrations pre).any (·.builderPubkey == builder.pubkey)
          then payment else .empty := by
  unfold computeBuilderPendingPayments
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, ← contains_map_builderPubkey]
  constructor
  · rintro ⟨payments, mapped, rfl⟩
    have each := fun slot inside =>
      paymentStep_ok_iff.mp (vector_mapM_ok_getElem mapped slot inside)
    refine ⟨fun payment member => ?_, fun slot inside => (each slot inside).2⟩
    obtain ⟨slot, inside, rfl⟩ := Vector.mem_iff_getElem.mp member
    exact (each slot inside).1
  · rintro ⟨found, images⟩
    exact ⟨out.elements, vector_mapM_eq_ok_iff.mpr fun slot inside =>
      paymentStep_ok_iff.mpr ⟨found _ (Vector.getElem_mem inside), images slot inside⟩,
      RootedVector.ext rfl⟩

/-- The fold over the payment slots appends, in order, the withdrawal of each payment that settles.

Each slot that holds a bid must name a builder of the registry. -/
private theorem foldlM_withdrawals {pre : BeaconState preset .hegota}
    {registered : Array BLSPubkey} {quorum : Gwei} (payments : List BuilderPendingPayment)
    (found : ∀ payment ∈ payments, payment.withdrawal.amount ≠ 0 →
      payment.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size)
    (init : Array BuilderPendingWithdrawal) :
    payments.foldlM (m := Except TransitionError) (fun withdrawals payment => do
        if payment.withdrawal.amount == 0 then return withdrawals
        let builder ← liftAccessor (getBuilder pre (by decide) payment.withdrawal.builderIndex)
        if !registered.contains builder.pubkey && quorum ≤ payment.weight then
          return withdrawals.push payment.withdrawal
        return withdrawals) init =
      .ok (init ++ ((payments.filter fun payment => payment.withdrawal.amount != 0 &&
          ((pre.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]?).any
            (fun builder => !registered.contains builder.pubkey) &&
          decide (quorum ≤ payment.weight)).map (·.withdrawal)).toArray) := by
  induction payments generalizing init with
  | nil => simp [pure, Except.pure]
  | cons payment payments ih =>
    have rest := ih fun other member => found other (List.mem_cons_of_mem _ member)
    rw [List.foldlM_cons, List.filter_cons]
    simp only [rest]
    by_cases empty : payment.withdrawal.amount = 0
    · simp [empty, pure, Except.pure, bind, Except.bind]
    · have nonzero : (payment.withdrawal.amount == 0) = false := by simpa using empty
      have inside := found payment List.mem_cons_self empty
      simp only [nonzero, Bool.false_eq_true, ↓reduceIte, getBuilder,
        Array.getElem?_eq_getElem inside, liftAccessor, Except.mapError, bind, Except.bind,
        Option.any_some]
      by_cases member :
          ((pre.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]).pubkey ∈
            registered <;>
        by_cases enough : quorum ≤ payment.weight <;>
        simp [member, enough, empty, pure, Except.pure]

/-- The builder withdrawals of PQ that the upgrade computes, and when they compute.

Each slot that holds a bid must name a builder of the registry. -/
private theorem computeBuilderPendingWithdrawals_eq_ok_iff {pre : BeaconState preset .hegota}
    {out : BuilderPendingWithdrawals}
    (found : ∀ payment ∈ (pre.builderPendingPayments (by decide)).elements,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size) :
    computeBuilderPendingWithdrawals pre = .ok out ↔
      ∃ quorum, getBuilderPaymentQuorumThreshold pre = .ok quorum ∧
        out.data.toList = (pre.builderPendingWithdrawals (by decide)).data.toList ++
          ((pre.builderPendingPayments (by decide)).elements.toList.filter fun payment =>
            payment.withdrawal.amount != 0 &&
              ((pre.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]?).any
                (fun builder =>
                  !(getBuilderPqRegistrations pre).any (·.builderPubkey == builder.pubkey)) &&
              decide (quorum ≤ payment.weight)).map (·.withdrawal) := by
  have foundList : ∀ payment ∈ (pre.builderPendingPayments (by decide)).elements.toList,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size :=
    fun payment member => found payment (Vector.mem_toList_iff.mp member)
  unfold computeBuilderPendingWithdrawals
  simp only [← Array.foldlM_toList, Vector.toList_toArray]
  simp only [foldlM_withdrawals _ foundList]
  simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
    contains_map_builderPubkey]
  constructor
  · rintro ⟨quorum, read, _, rfl, rfl⟩
    exact ⟨quorum, read, by simp⟩
  · rintro ⟨quorum, read, listed⟩
    refine ⟨quorum, read, _, rfl, ?_⟩
    cases out
    congr 1
    apply Array.toList_inj.mp
    rw [listed]
    simp

/-- A cut window of payload committees, read as lists, and when the cut succeeds. -/
private theorem cutPtcWindow_eq_ok_iff {pre : BeaconState preset .hegota}
    {cut : PayloadTimelinessCommitteeWindow preset .pq} :
    cutPtcWindow .pq (pre.ptcWindow (by decide)) = .ok cut ↔
      (ptcSize preset .pq).toNat ≤ (ptcSize preset .hegota).toNat ∧
        cut.elements.toList.map (·.toList) = (pre.ptcWindow (by decide)).elements.toList.map
          (·.toList.take (ptcSize preset .pq).toNat) := by
  rw [cutPtcWindow_ok_iff]
  generalize pre.ptcWindow (by decide) = window
  have listed : ∀ fits : (ptcSize preset .pq).toNat ≤ (ptcSize preset .hegota).toNat,
      (window.elements.map (cutPtc .pq fits)).toList.map (·.toList) =
        window.elements.toList.map
          (·.toList.take (ptcSize preset .pq).toNat) := by
    intro fits
    rw [Vector.toList_map, List.map_map]
    apply List.map_congr_left
    intro committee _
    simp [cutPtc, Vector.toList_cast, Vector.toList_extract]
  constructor
  · rintro ⟨fits, rfl⟩
    exact ⟨fits, listed fits⟩
  · rintro ⟨fits, list⟩
    refine ⟨fits, RootedVector.ext (Vector.toList_inj.mp ?_)⟩
    apply List.map_injective_iff.mpr fun _ _ same => Vector.toList_inj.mp same
    exact list.trans (listed fits).symm

/-- In two arrays of one size, the first pair whose left entry matches is at the first match. -/
private theorem find?_zip_eq {α β : Type} {as : Array α} {bs : Array β} {p : α → Bool}
    (same : bs.size = as.size) :
    ((as.zip bs).find? fun pair => p pair.1).map (·.2) = (as.findIdx? p).bind (bs[·]?) := by
  cases first : as.findIdx? p with
  | some position =>
    obtain ⟨inside, hit, earlier⟩ := Array.findIdx?_eq_some_iff_getElem.mp first
    have pair : (as.zip bs).find? (fun pair => p pair.1) = some (as[position], bs[position]) :=
      Array.find?_eq_some_iff_getElem.mpr ⟨hit, position, by simp [same, inside], by simp,
        fun j before => by simpa using earlier j before⟩
    simp [pair, Array.getElem?_eq_getElem (same ▸ inside)]
  | none =>
    have none : (as.zip bs).find? (fun pair => p pair.1) = none := by
      rw [Array.find?_eq_none]
      intro pair member
      have left := (Array.of_mem_zip member).1
      simpa using Array.findIdx?_eq_none_iff.mp first _ left
    simp [none]

/-- A pending deposit of PQ that the upgrade computes, from the deposit at its position. -/
private theorem computePendingDeposits_getElem? {pre : BeaconState preset .hegota}
    {validators : Array Validator} (same : validators.size = pre.validators.data.size)
    {position : Nat} {deposit : PendingDeposit}
    (found : (pre.pendingDeposits (by decide)).data[position]? = some deposit) :
    (computePendingDeposits pre validators).data[position]? = some
      (match (pre.validators.data.findIdx? (·.pubkey == deposit.pubkey)).bind
          (validators[·]?) with
      | some validator => { deposit with pubkey := requestPubkey validator.xmssPubkey }
      | none => deposit) := by
  obtain ⟨inside, here⟩ := Array.getElem?_eq_some_iff.mp found
  rw [Array.getElem?_eq_getElem (by rw [computePendingDeposits_size]; exact inside),
    computePendingDeposits_getElem]
  · simp only [here]
    have key := find?_zip_eq (p := fun validator : Validator => validator.pubkey == deposit.pubkey)
      same
    split <;> split <;> simp_all
  · exact inside

/-- The builders of PQ that the upgrade computes, position by position.

A builder with a registration takes the key of the last one of its BLS key.

A registration of a legacy key of a builder does not count.

Another builder takes its legacy key and becomes withdrawable now, unless sooner. -/
theorem computeBuilders_eq_iff {pre : BeaconState preset .hegota} {builders : Builders .pq} :
    computeBuilders pre = builders ↔
      builders.data.size = (pre.builders (by decide)).data.size ∧
        ∀ (position : Nat) (builder : Builder),
          (pre.builders (by decide)).data[position]? = some builder →
            builders.data[position]? = some
              (match (getBuilderPqRegistrations pre).findRev?
                  (·.builderPubkey == builder.pubkey) with
              | some registration =>
                { builder with
                  pubkey := requestPubkey ⟨pqKey registration.pqData⟩
                  xmssPubkey := ⟨pqKey registration.pqData⟩ }
              | none =>
                { builder with
                  pubkey := requestPubkey (computeLegacyXmssPubkey builder.pubkey.bytes)
                  withdrawableEpoch := min builder.withdrawableEpoch (getCurrentEpoch pre)
                  xmssPubkey := computeLegacyXmssPubkey builder.pubkey.bytes }) := by
  have images : ∀ (position : Nat) (builder : Builder),
      (pre.builders (by decide)).data[position]? = some builder →
        (computeBuilders pre).data[position]? = some
          (match (getBuilderPqRegistrations pre).findRev?
              (·.builderPubkey == builder.pubkey) with
          | some registration =>
            { builder with
              pubkey := requestPubkey ⟨pqKey registration.pqData⟩
              xmssPubkey := ⟨pqKey registration.pqData⟩ }
          | none =>
            { builder with
              pubkey := requestPubkey (computeLegacyXmssPubkey builder.pubkey.bytes)
              withdrawableEpoch := min builder.withdrawableEpoch (getCurrentEpoch pre)
              xmssPubkey := computeLegacyXmssPubkey builder.pubkey.bytes }) := by
    intro position builder found
    simp only [computeBuilders, Array.getElem?_map, found, Option.map_some]
    rfl
  constructor
  · rintro rfl
    exact ⟨computeBuilders_size pre, images⟩
  · rintro ⟨size, images'⟩
    have same := eq_of_getElem?_some (computeBuilders_size pre) size images images'
    cases builders
    exact congrArg ProgressiveList.mk same

/-- The fields of a PQ state that the upgrade takes from the Heze state alone.

They stay, or take the new fork versions, or start empty. -/
structure CarriedToPq (config : Config) (pre : BeaconState preset .hegota)
    (after : BeaconState preset .pq) : Prop where
  /-- The genesis time stays. -/
  genesisTime : after.genesisTime = pre.genesisTime
  /-- The genesis validators root stays. -/
  genesisValidatorsRoot : after.genesisValidatorsRoot = pre.genesisValidatorsRoot
  /-- The slot stays. -/
  slot : after.slot = pre.slot
  /-- The current version becomes the previous one, the PQ version is current, from this epoch. -/
  forkVersions : after.forkVersions =
    { previousVersion := pre.forkVersions.currentVersion
      currentVersion := config.PQ_FORK_VERSION
      epoch := getCurrentEpoch pre }
  /-- The latest block header stays. -/
  latestBlockHeader : after.latestBlockHeader = pre.latestBlockHeader
  /-- The block roots stay. -/
  blockRoots : after.blockRoots = pre.blockRoots
  /-- The state roots stay. -/
  stateRoots : after.stateRoots = pre.stateRoots
  /-- The historical roots stay. -/
  historicalRoots : after.historicalRoots = pre.historicalRoots
  /-- The balances stay. -/
  balances : after.balances.data = pre.balances.data
  /-- The RANDAO mixes stay. -/
  randaoMixes : after.randaoMixes = pre.randaoMixes
  /-- The slashings stay. -/
  slashings : after.slashings = pre.slashings
  /-- The participation flags of the previous epoch stay. -/
  previousEpochParticipation : (after.previousEpochParticipation (by decide)).data =
    (pre.previousEpochParticipation (by decide)).data
  /-- The participation flags of the current epoch stay. -/
  currentEpochParticipation : (after.currentEpochParticipation (by decide)).data =
    (pre.currentEpochParticipation (by decide)).data
  /-- The justification bits stay. -/
  justificationBits : after.justificationBits = pre.justificationBits
  /-- The previous justified checkpoint stays. -/
  previousJustifiedCheckpoint : after.previousJustifiedCheckpoint = pre.previousJustifiedCheckpoint
  /-- The current justified checkpoint stays. -/
  currentJustifiedCheckpoint : after.currentJustifiedCheckpoint = pre.currentJustifiedCheckpoint
  /-- The finalized checkpoint stays. -/
  finalizedCheckpoint : after.finalizedCheckpoint = pre.finalizedCheckpoint
  /-- The inactivity scores stay. -/
  inactivityScores : (after.inactivityScores (by decide)).data =
    (pre.inactivityScores (by decide)).data
  /-- The latest block hash stays. -/
  latestBlockHash : after.latestBlockHash (by decide) = pre.latestBlockHash (by decide)
  /-- The next withdrawal index stays. -/
  nextWithdrawalIndex : after.nextWithdrawalIndex (by decide) = pre.nextWithdrawalIndex (by decide)
  /-- The next validator of the withdrawal sweep stays. -/
  nextWithdrawalValidatorIndex : after.nextWithdrawalValidatorIndex (by decide) =
    pre.nextWithdrawalValidatorIndex (by decide)
  /-- The historical summaries stay. -/
  historicalSummaries : after.historicalSummaries (by decide) =
    pre.historicalSummaries (by decide)
  /-- The deposit balance to consume stays. -/
  depositBalanceToConsume : after.depositBalanceToConsume (by decide) =
    pre.depositBalanceToConsume (by decide)
  /-- The exit balance to consume stays. -/
  exitBalanceToConsume : after.exitBalanceToConsume (by decide) =
    pre.exitBalanceToConsume (by decide)
  /-- The earliest exit epoch stays. -/
  earliestExitEpoch : after.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide)
  /-- The consolidation balance to consume stays. -/
  consolidationBalanceToConsume : after.consolidationBalanceToConsume (by decide) =
    pre.consolidationBalanceToConsume (by decide)
  /-- The earliest consolidation epoch stays. -/
  earliestConsolidationEpoch : after.earliestConsolidationEpoch (by decide) =
    pre.earliestConsolidationEpoch (by decide)
  /-- The pending partial withdrawals stay. -/
  pendingPartialWithdrawals : (after.pendingPartialWithdrawals (by decide)).data =
    (pre.pendingPartialWithdrawals (by decide)).data
  /-- The pending consolidations stay. -/
  pendingConsolidations : (after.pendingConsolidations (by decide)).data =
    (pre.pendingConsolidations (by decide)).data
  /-- The proposer lookahead stays. -/
  proposerLookahead : after.proposerLookahead (by decide) = pre.proposerLookahead (by decide)
  /-- The next builder of the withdrawal sweep stays. -/
  nextWithdrawalBuilderIndex : after.nextWithdrawalBuilderIndex (by decide) =
    pre.nextWithdrawalBuilderIndex (by decide)
  /-- The availability bits of execution payloads stay. -/
  executionPayloadAvailability : after.executionPayloadAvailability (by decide) =
    pre.executionPayloadAvailability (by decide)
  /-- The latest bid stays, as a bid of PQ. -/
  latestExecutionPayloadBid : after.latestExecutionPayloadBid (by decide) =
    carryBid (by decide) (pre.latestExecutionPayloadBid (by decide))
  /-- The expected withdrawals of the payload stay. -/
  payloadExpectedWithdrawals : (after.payloadExpectedWithdrawals (by decide)).data =
    (pre.payloadExpectedWithdrawals (by decide)).data
  /-- The validator preregistrations start empty. -/
  validatorPreregistrations : (after.validatorPreregistrations (by decide)).data = #[]
  /-- The builder preregistrations start empty. -/
  builderPreregistrations : (after.builderPreregistrations (by decide)).data = #[]

/-- The fields of the upgrade give a PQ state exactly when it has the carried fields.

Each computed part must also be in its field.

The pending deposits are those of the Heze state, read against the computed validators.

The builders are those that the upgrade computes.

The window of aggregation committees is empty. -/
theorem upgradePqFields_eq_iff {pre : BeaconState preset .hegota} {validators : Array Validator}
    {payments : BuilderPendingPayments preset} {withdrawals : BuilderPendingWithdrawals}
    {ptcWindow : PayloadTimelinessCommitteeWindow preset .pq} {after : BeaconState preset .pq} :
    upgradePqFields config pre validators payments withdrawals ptcWindow = after ↔
      CarriedToPq config pre after ∧ after.validators.data = validators ∧
        after.pendingDeposits (by decide) = computePendingDeposits pre validators ∧
        after.builders (by decide) = computeBuilders pre ∧
        after.builderPendingPayments (by decide) = payments ∧
        after.builderPendingWithdrawals (by decide) = withdrawals ∧
        after.ptcWindow (by decide) = ptcWindow ∧
        after.aggregationCommitteeWindow (by decide) = Vector.replicate _ ⟨#[]⟩ := by
  constructor
  · rintro rfl
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨carried, rfl, _, _, rfl, rfl, rfl, _⟩
    cases carried
    cases after
    unfold upgradePqFields
    -- Each field is a hypothesis, or a function on an empty domain.
    congr 1 <;> (try funext _) <;> first
      | exact absurd ‹_› (by decide)
      | exact RootedForkList.ext rfl
      | (apply Eq.symm; assumption)
      | (apply forkList_ext; apply Eq.symm; assumption)
      | (apply progressiveList_ext; apply Eq.symm; assumption)

/-- The state of PQ that the upgrade of a Heze state gives, field by field.

The fields that the Heze state alone gives come first.

The last four fields are conditions under which the upgrade succeeds.

The quorum of the builder withdrawals and the computed window are the other two. -/
structure UpgradedToPq (config : Config) (pre : BeaconState preset .hegota)
    (after : BeaconState preset .pq) : Prop extends CarriedToPq config pre after where
  /-- The registry keeps its size. -/
  validatorsSize : after.validators.data.size = pre.validators.data.size
  /-- A validator with a registration takes the key and VRF root of its last one.

  A registration of a legacy key of a validator does not count.

  Another validator takes its legacy keys and exits now, unless sooner.

  Unless slashed, it becomes withdrawable after the unregistered delay, unless sooner. -/
  validators : ∀ (position : Nat) (validator : Validator),
    pre.validators.data[position]? = some validator →
      after.validators.data[position]? = some
        (match (getValidatorPqRegistrations pre).findRev?
            (·.validatorIndex == position.toUInt64) with
        | some registration =>
          { validator with
            pubkey := requestPubkey ⟨pqKey registration.pqData⟩
            xmssPubkey := ⟨pqKey registration.pqData⟩
            vrfRoot := pqVrfRoot registration.pqData }
        | none =>
          { validator with
            pubkey := requestPubkey (computeLegacyXmssPubkey validator.pubkey.bytes)
            xmssPubkey := computeLegacyXmssPubkey validator.pubkey.bytes
            vrfRoot := computeLegacyVrfRoot validator.pubkey.bytes
            exitEpoch := min validator.exitEpoch (getCurrentEpoch pre)
            withdrawableEpoch := if validator.slashed then validator.withdrawableEpoch
              else min validator.withdrawableEpoch
                (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) })
  /-- The pending deposits keep their number. -/
  pendingDepositsSize : (after.pendingDeposits (by decide)).data.size =
    (pre.pendingDeposits (by decide)).data.size
  /-- A deposit for the key of a validator names that validator's leanXMSS key, in request form.

  The first validator with the key counts; a deposit for another key stays. -/
  pendingDeposits : ∀ (position : Nat) (deposit : PendingDeposit),
    (pre.pendingDeposits (by decide)).data[position]? = some deposit →
      (after.pendingDeposits (by decide)).data[position]? = some
        (match (pre.validators.data.findIdx? (·.pubkey == deposit.pubkey)).bind
            (after.validators.data[·]?) with
        | some validator => { deposit with pubkey := requestPubkey validator.xmssPubkey }
        | none => deposit)
  /-- The builders keep their number. -/
  buildersSize : (after.builders (by decide)).data.size = (pre.builders (by decide)).data.size
  /-- A builder with a registration takes the key of the last one of its BLS key.

  A registration of a legacy key of a builder does not count.

  Another builder takes its legacy key and becomes withdrawable now, unless sooner. -/
  builders : ∀ (position : Nat) (builder : Builder),
    (pre.builders (by decide)).data[position]? = some builder →
      (after.builders (by decide)).data[position]? = some
        (match (getBuilderPqRegistrations pre).findRev? (·.builderPubkey == builder.pubkey) with
        | some registration =>
          { builder with
            pubkey := requestPubkey ⟨pqKey registration.pqData⟩
            xmssPubkey := ⟨pqKey registration.pqData⟩ }
        | none =>
          { builder with
            pubkey := requestPubkey (computeLegacyXmssPubkey builder.pubkey.bytes)
            withdrawableEpoch := min builder.withdrawableEpoch (getCurrentEpoch pre)
            xmssPubkey := computeLegacyXmssPubkey builder.pubkey.bytes })
  /-- A payment slot stays if it holds no bid or its builder registered, and else is emptied. -/
  builderPendingPayments : ∀ (slot : Nat) (inside : slot < 2 * preset.SLOTS_PER_EPOCH.toNat),
    (after.builderPendingPayments (by decide)).elements[slot] =
      let payment := (pre.builderPendingPayments (by decide)).elements[slot]
      if payment.withdrawal.amount = 0 ∨
          ((pre.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]?).any
            fun builder => (getBuilderPqRegistrations pre).any (·.builderPubkey == builder.pubkey)
      then payment else .empty
  /-- The builder withdrawals gain, in slot order, each payment that settles at the fork.

  It settles when it holds a bid of an unregistered builder and reaches the payment quorum. -/
  builderPendingWithdrawals : ∃ quorum, getBuilderPaymentQuorumThreshold pre = .ok quorum ∧
    (after.builderPendingWithdrawals (by decide)).data.toList =
      (pre.builderPendingWithdrawals (by decide)).data.toList ++
        ((pre.builderPendingPayments (by decide)).elements.toList.filter fun payment =>
          payment.withdrawal.amount != 0 &&
            ((pre.builders (by decide)).data[payment.withdrawal.builderIndex.toNat]?).any
              (fun builder =>
                !(getBuilderPqRegistrations pre).any (·.builderPubkey == builder.pubkey)) &&
            decide (quorum ≤ payment.weight)).map (·.withdrawal)
  /-- Each payload committee of the window keeps its first members, as many as at PQ. -/
  ptcWindow : (after.ptcWindow (by decide)).elements.toList.map (·.toList) =
    (pre.ptcWindow (by decide)).elements.toList.map (·.toList.take (ptcSize preset .pq).toNat)
  /-- The window of aggregation committees is the one computed on the result with it empty. -/
  aggregationCommitteeWindow : initializeAggregationCommitteeWindow config
      { after with aggregationCommitteeWindow := fun _ => Vector.replicate _ ⟨#[]⟩ } =
    .ok (after.aggregationCommitteeWindow (by decide))
  /-- Each position of the registry fits a 64-bit validator index. -/
  registryFits : pre.validators.data.size ≤ 2 ^ 64
  /-- For each unregistered validator not slashed, the current epoch plus the delay fits 64 bits. -/
  delayFits : ∀ (position : Nat) (validator : Validator),
    pre.validators.data[position]? = some validator →
      (getValidatorPqRegistrations pre).findRev? (·.validatorIndex == position.toUInt64) = none →
        validator.slashed = false →
          (getCurrentEpoch pre).toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
            < 2 ^ 64
  /-- Each payment slot that holds a bid names a builder of the registry. -/
  buildersFound : ∀ payment ∈ (pre.builderPendingPayments (by decide)).elements,
    payment.withdrawal.amount ≠ 0 →
      payment.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size
  /-- A payload committee of PQ is no larger than one of Heze. -/
  ptcFits : (ptcSize preset .pq).toNat ≤ (ptcSize preset .hegota).toNat

/-- The upgrade of a Heze state to PQ succeeds and gives a state exactly when the contract holds.

The contract states each field of that state, and the conditions of success. -/
theorem upgradeToPq_eq_ok_iff {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} :
    upgradeToPq config pre = .ok after ↔ UpgradedToPq config pre after := by
  constructor
  · intro upgraded
    obtain ⟨validators, payments, withdrawals, ptcWindow, window, computed, paid, withdrawn, cut,
      initialized, rfl⟩ := upgradeToPq_ok_iff.mp upgraded
    obtain ⟨size, fits, images, delays⟩ := computeValidators_eq_ok_iff.mp computed
    obtain ⟨found, slots⟩ := computeBuilderPendingPayments_eq_ok_iff.mp paid
    obtain ⟨ptcFits, committees⟩ := cutPtcWindow_eq_ok_iff.mp cut
    exact {
      genesisTime := rfl
      genesisValidatorsRoot := rfl
      slot := rfl
      forkVersions := rfl
      latestBlockHeader := rfl
      blockRoots := rfl
      stateRoots := rfl
      historicalRoots := rfl
      validatorsSize := size
      validators := images
      balances := rfl
      randaoMixes := rfl
      slashings := rfl
      previousEpochParticipation := rfl
      currentEpochParticipation := rfl
      justificationBits := rfl
      previousJustifiedCheckpoint := rfl
      currentJustifiedCheckpoint := rfl
      finalizedCheckpoint := rfl
      inactivityScores := rfl
      latestBlockHash := rfl
      nextWithdrawalIndex := rfl
      nextWithdrawalValidatorIndex := rfl
      historicalSummaries := rfl
      depositBalanceToConsume := rfl
      exitBalanceToConsume := rfl
      earliestExitEpoch := rfl
      consolidationBalanceToConsume := rfl
      earliestConsolidationEpoch := rfl
      pendingDepositsSize := computePendingDeposits_size pre validators
      pendingDeposits := fun _ _ deposit => computePendingDeposits_getElem? size deposit
      pendingPartialWithdrawals := rfl
      pendingConsolidations := rfl
      proposerLookahead := rfl
      buildersSize := computeBuilders_size pre
      builders := (computeBuilders_eq_iff.mp rfl).2
      nextWithdrawalBuilderIndex := rfl
      executionPayloadAvailability := rfl
      builderPendingPayments := slots
      builderPendingWithdrawals := (computeBuilderPendingWithdrawals_eq_ok_iff found).mp withdrawn
      latestExecutionPayloadBid := rfl
      payloadExpectedWithdrawals := rfl
      ptcWindow := committees
      validatorPreregistrations := rfl
      builderPreregistrations := rfl
      aggregationCommitteeWindow := initialized
      registryFits := fits
      delayFits := delays
      buildersFound := found
      ptcFits := ptcFits }
  · intro upgraded
    -- Each computed part succeeds, and gives the field of the result.
    have computed := computeValidators_eq_ok_iff.mpr ⟨upgraded.validatorsSize,
      upgraded.registryFits, upgraded.validators, upgraded.delayFits⟩
    have paid := computeBuilderPendingPayments_eq_ok_iff.mpr
      ⟨upgraded.buildersFound, upgraded.builderPendingPayments⟩
    have withdrawn := (computeBuilderPendingWithdrawals_eq_ok_iff upgraded.buildersFound).mpr
      upgraded.builderPendingWithdrawals
    have cut := cutPtcWindow_eq_ok_iff.mpr ⟨upgraded.ptcFits, upgraded.ptcWindow⟩
    -- The fields of the result, with the window of aggregation committees empty.
    have fields : upgradePqFields config pre after.validators.data
        (after.builderPendingPayments (by decide)) (after.builderPendingWithdrawals (by decide))
        (after.ptcWindow (by decide)) =
          { after with aggregationCommitteeWindow := fun _ => Vector.replicate _ ⟨#[]⟩ } :=
      upgradePqFields_eq_iff.mpr ⟨{ upgraded.toCarriedToPq with }, rfl,
        forkList_ext (eq_of_getElem?_some upgraded.pendingDepositsSize
          (computePendingDeposits_size pre _) upgraded.pendingDeposits
          (fun _ _ deposit => computePendingDeposits_getElem? upgraded.validatorsSize deposit)),
        (computeBuilders_eq_iff.mpr ⟨upgraded.buildersSize, upgraded.builders⟩).symm,
        rfl, rfl, rfl, rfl⟩
    refine upgradeToPq_ok_iff.mpr ⟨_, _, _, _, after.aggregationCommitteeWindow (by decide),
      computed, paid, withdrawn, cut, by rw [fields]; exact upgraded.aggregationCommitteeWindow, ?_⟩
    rw [fields]

/-- A validator migrates to PQ exactly when it takes the value that the upgrade contract states.

That value comes from the last registration of its index, or else from its legacy keys.

Without a registration, and unless slashed, the current epoch plus the delay must fit 64 bits. -/
theorem pqMigrated_iff {pre : BeaconState preset .hegota} {index : ValidatorIndex}
    {validator migrated : Validator} :
    PqMigrated config pre index validator migrated ↔
      migrated =
          (match (getValidatorPqRegistrations pre).findRev? (·.validatorIndex == index) with
          | some registration =>
            { validator with
              pubkey := requestPubkey ⟨pqKey registration.pqData⟩
              xmssPubkey := ⟨pqKey registration.pqData⟩
              vrfRoot := pqVrfRoot registration.pqData }
          | none =>
            { validator with
              pubkey := requestPubkey (computeLegacyXmssPubkey validator.pubkey.bytes)
              xmssPubkey := computeLegacyXmssPubkey validator.pubkey.bytes
              vrfRoot := computeLegacyVrfRoot validator.pubkey.bytes
              exitEpoch := min validator.exitEpoch (getCurrentEpoch pre)
              withdrawableEpoch := if validator.slashed then validator.withdrawableEpoch
                else min validator.withdrawableEpoch
                  (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) }) ∧
        ((getValidatorPqRegistrations pre).findRev? (·.validatorIndex == index) = none →
          validator.slashed = false →
            (getCurrentEpoch pre).toNat +
              config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) := by
  unfold PqMigrated
  rw [validatorPqData_getElem?_eq]
  cases (getValidatorPqRegistrations pre).findRev? (·.validatorIndex == index) <;>
    simp [and_comm]

/-- After the upgrade to PQ, the validator at each position is the one there before, migrated. -/
theorem UpgradedToPq.pqMigrated {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (upgraded : UpgradedToPq config pre after) {position : Nat}
    {validator migrated : Validator} (before : pre.validators.data[position]? = some validator)
    (now : after.validators.data[position]? = some migrated) :
    PqMigrated config pre position.toUInt64 validator migrated := by
  have image := upgraded.validators position validator before
  rw [now] at image
  exact pqMigrated_iff.mpr ⟨Option.some.inj image, upgraded.delayFits position validator before⟩

end EthLib.Consensus
