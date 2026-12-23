module

public import EthLib.Base.Proofs.MapM
public import EthLib.Base.Proofs.Uint64
public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Proofs.Transition.BuilderRequests
public import EthLib.Consensus.Proofs.Transition.Withdrawals
public import EthLib.Consensus.Transition.Operations
import EthLib.Consensus.Proofs.PayloadTimeliness
import EthLib.Consensus.Proofs.Participation

/-!
# Proofs: the operations of a block

For each operation of a block, these proofs state what a valid one checks and what it changes.

The operations of a block hold every outstanding deposit, up to the most per block.

They keep one balance for each validator.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz SszType

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {parentSlot : Slot}

/-- The sum of the balances, on natural numbers. -/
def balanceSum (state : BeaconState preset fork) : Nat :=
  (state.balances.data.toList.map (·.toNat)).sum

/-- The sum of the amounts of a list of pending deposits, on natural numbers. -/
def pendingAmount (deposits : List PendingDeposit) : Nat :=
  (deposits.map (·.amount.toNat)).sum

/-- The registry and the balances have one entry for each validator. -/
def BalancesMatch (state : BeaconState preset fork) : Prop :=
  state.balances.data.size = state.validators.data.size

/-- The public keys of the validators, in the order of the registry. -/
def validatorKeys (state : BeaconState preset fork) : List BLSPubkey :=
  state.validators.data.toList.map (·.pubkey)

/-- When the old keys are a prefix of the new ones and the size stays, the keys stay the same. -/
theorem validatorKeys_eq_of_prefix_size {post : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset post} (pref : validatorKeys state <+: validatorKeys after)
    (size : after.validators.data.size = state.validators.data.size) :
    validatorKeys after = validatorKeys state :=
  (pref.eq_of_length (by simp [validatorKeys, size])).symm

/-- No two validators of the registry have the same public key. -/
def PubkeysDistinct (state : BeaconState preset fork) : Prop :=
  (validatorKeys state).Nodup

/-- With distinct keys, two positions holding the same key are the same position. -/
theorem PubkeysDistinct.index_eq {state : BeaconState preset fork}
    (unique : PubkeysDistinct state) {i j : Nat} {v w : Validator}
    (one : state.validators.data[i]? = some v) (two : state.validators.data[j]? = some w)
    (key : v.pubkey = w.pubkey) : i = j := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp one
  obtain ⟨hj, rfl⟩ := Array.getElem?_eq_some_iff.mp two
  exact unique.eq_of_getElem_eq (by simpa [validatorKeys] using hi)
    (by simpa [validatorKeys] using hj) (by simpa [validatorKeys] using key)

/-- Every key of the registry passes validation. -/
def KeysValid (state : BeaconState preset fork) : Prop :=
  ∀ validator ∈ state.validators.data,
    ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point

/-- A state with the same keys keeps their validity. -/
theorem KeysValid.of_keys {post : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset post} (same : validatorKeys after = validatorKeys state)
    (valid : KeysValid state) : KeysValid after := by
  intro validator member
  have key : validator.pubkey ∈ validatorKeys after :=
    List.mem_map_of_mem (Array.mem_toList_iff.mpr member)
  rw [same] at key
  obtain ⟨other, otherMember, otherKey⟩ := List.mem_map.mp key
  rw [← otherKey]
  exact valid other (Array.mem_toList_iff.mp otherMember)

theorem balancesMatch_of_sameSizes (sizes : SameSizes state after)
    (holds : BalancesMatch state) : BalancesMatch after := by
  unfold BalancesMatch at holds ⊢
  rw [sizes.1, sizes.2, holds]

/-- Raising a balance adds the amount to the sum of the balances. -/
theorem balanceSum_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) :
    balanceSum after = balanceSum state + delta.toNat := by
  simp only [increaseBalance, bind_ok_iff, liftArith, mapError_ok_iff, addChecked_ok_iff]
    at computed
  obtain ⟨balance, found, raised, ⟨_, summed⟩, set⟩ := computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  unfold getBalance at found
  split at found
  · rename_i read
    cases found
    obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp read
    unfold balanceSum BeaconState.putBalance
    simp only [Array.toList_set, List.map_set]
    have := sum_set_add (l := state.balances.data.toList.map (·.toNat)) (i := index.toNat)
      (by simpa using inside) raised.toNat
    simp only [List.getElem_map, Array.getElem_toList] at this
    omega
  · cases found

/-- Lowering a balance by at most itself takes the amount from the sum of the balances. -/
theorem balanceSum_decreaseBalance {index : ValidatorIndex} {delta balance : Gwei}
    (found : getBalance state index = .ok balance) (le : delta ≤ balance)
    (computed : decreaseBalance state index delta = .ok after) :
    balanceSum after + delta.toNat = balanceSum state := by
  simp only [decreaseBalance, found, bind, Except.bind] at computed
  obtain ⟨_, rfl⟩ := setBalance_ok computed
  unfold getBalance at found
  split at found
  · rename_i read
    cases found
    obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp read
    unfold balanceSum BeaconState.putBalance
    simp only [Array.toList_set, List.map_set]
    have := sum_set_add (l := state.balances.data.toList.map (·.toNat)) (i := index.toNat)
      (by simpa using inside) (saturatingSub state.balances.data[index.toNat] delta).toNat
    simp only [List.getElem_map, Array.getElem_toList] at this
    have sub : (saturatingSub state.balances.data[index.toNat] delta).toNat + delta.toNat =
        state.balances.data[index.toNat].toNat := by
      rw [toNat_saturatingSub]
      have := UInt64.le_iff_toNat_le.mp le
      omega
    omega
  · cases found

/-- Withdrawals that the balances of validators cover lower their sum by the amounts. -/
private theorem balanceSum_foldlM_applyWithdrawal :
    -- For any withdrawals and two states.
    ∀ (withdrawals : List Withdrawal) (state after : BeaconState preset fork),
    -- The withdrawals, applied in order, take `state` to `after`.
    withdrawals.foldlM applyWithdrawal state = .ok after →
    -- Before Gloas, or for an index that names no builder, the withdrawals from it are covered.
    (∀ (index : ValidatorIndex), (fork < .glamsterdam ∨ isBuilderIndex index = false) →
      -- The total that the withdrawals take from the index is at most its balance in `state`.
      ∀ (balance : Gwei), state.balances.data[index.toNat]? = some balance →
      withdrawnFrom withdrawals.toArray index ≤ balance.toNat) →
    -- The sum of the balances of `after`, plus the amounts of the withdrawals, is that of `state`.
    balanceSum after + (withdrawals.map fun withdrawal =>
      -- From Gloas, a withdrawal of a builder counts zero.
      if .glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true then 0
      else withdrawal.amount.toNat).sum = balanceSum state
  | [], state, after, computed, _ => by
    cases computed
    simp
  | withdrawal :: rest, state, after, computed, covered => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, step, restOk⟩ := computed
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨_, ⟨builder, _, rfl⟩ | ⟨validator, lowered⟩⟩ := applyWithdrawal_cases step
    · -- A withdrawal of a builder changes no balance of a validator.
      rw [ite_eq_left builder, Nat.zero_add]
      have rest := balanceSum_foldlM_applyWithdrawal rest _ after restOk
        fun index named balance found => by
          have bound := covered index named balance found
          rw [withdrawnFrom_cons] at bound
          omega
      exact rest
    · -- Any other lowers the balance of its validator by its amount, which the balance covers.
      rw [ite_eq_right validator]
      obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      have found : state.balances.data[withdrawal.validatorIndex.toNat]? =
          some state.balances.data[withdrawal.validatorIndex.toNat] :=
        Array.getElem?_eq_getElem inside
      have named : fork < .glamsterdam ∨ isBuilderIndex withdrawal.validatorIndex = false := by
        by_cases gloas : .glamsterdam ≤ fork
        · exact .inr (by simpa [gloas] using validator)
        · exact .inl (Nat.lt_of_not_le gloas)
      have bound := covered _ named _ found
      rw [withdrawnFrom_cons, ite_eq_left rfl] at bound
      have taken := balanceSum_decreaseBalance (by unfold getBalance; rw [found])
        (UInt64.le_iff_toNat_le.mpr (by omega)) lowered
      have rest := balanceSum_foldlM_applyWithdrawal rest _ after restOk
        fun index named balance read => by
          by_cases same : withdrawal.validatorIndex = index
          · subst same
            simp only [BeaconState.putBalance, Array.getElem?_set_self inside,
              Option.some.injEq] at read
            subst read
            rw [toNat_saturatingSub]
            omega
          · have apart : withdrawal.validatorIndex.toNat ≠ index.toNat :=
              fun h => same (UInt64.toNat_inj.mp h)
            have := covered index named balance
              (by simpa [BeaconState.putBalance, apart] using read)
            rw [withdrawnFrom_cons, ite_eq_right same] at this
            omega
      omega

/-- The expected withdrawals lower the sum of the balances of validators by their amounts.

From Gloas a withdrawal of a builder counts zero, as it lowers the balance of its builder. -/
theorem balanceSum_applyExpectedWithdrawals {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    (expectedOk : getExpectedWithdrawals state capella = .ok expected)
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    balanceSum after + (expected.withdrawals.toList.map fun withdrawal =>
      if .glamsterdam ≤ fork ∧ isBuilderIndex withdrawal.validatorIndex = true then 0
      else withdrawal.amount.toNat).sum = balanceSum state := by
  obtain ⟨applied, appliedOk, balances, -⟩ := applyExpectedWithdrawals_balances computed
  rw [applyWithdrawals, ← Array.foldlM_toList] at appliedOk
  have total := balanceSum_foldlM_applyWithdrawal _ _ _ appliedOk
    fun _ named _ found => by
      simpa using getExpectedWithdrawals_withdrawnFrom named expectedOk found
  rwa [balanceSum, balances]

/-! ## Attestations -/

/-- Recording a pending attestation appends it to its epoch's list, and changes nothing else. -/
theorem recordPendingAttestation_ok
    -- The fork is before Altair.
    {before : fork < .altair} {current : Bool}
    {pending : PendingAttestation preset}
    -- Recording the pending attestation in the current epoch, or the previous, gives `after`.
    (computed : recordPendingAttestation state before current pending = .ok after) :
    -- For the current epoch, its list of pending attestations gets the attestation at its end.
    if current then
      (after.currentEpochAttestations before).data =
          (state.currentEpochAttestations before).data.push pending ∧
        -- Apart from that list, `after` is `state`.
        { after with currentEpochAttestations := state.currentEpochAttestations } = state
    else
      -- For the previous epoch, its list gets the attestation at its end.
      (after.previousEpochAttestations before).data =
          (state.previousEpochAttestations before).data.push pending ∧
        -- Apart from that list, `after` is `state`.
        { after with previousEpochAttestations := state.previousEpochAttestations } = state := by
  cases current <;>
    simp only [recordPendingAttestation, Bool.false_eq_true, ↓reduceIte] at computed ⊢ <;>
    split at computed <;> cases computed <;> simp

theorem sameSizes_recordPendingAttestation {before : fork < .altair} {current : Bool}
    {pending : PendingAttestation preset}
    (computed : recordPendingAttestation state before current pending = .ok after) :
    SameSizes state after := by
  cases current <;>
    simp only [recordPendingAttestation, Bool.false_eq_true, ↓reduceIte] at computed <;>
    split at computed <;> cases computed <;> exact SameSizes.refl _

/-- Before Altair, what a valid attestation satisfies. -/
theorem processAttestation_checks {attestation : Attestation preset fork}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The attestation, read with the parent slot `parentSlot`, takes `state` to `after`.
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
      -- Its target is the current or the previous epoch.
      (attestation.data.target.epoch = getPreviousEpoch state ∨
        attestation.data.target.epoch = getCurrentEpoch state) ∧
      -- Its target is the epoch of its slot.
      attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
      -- It is included at least the least inclusion delay after its slot.
      attestation.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤
        state.slot.toNat ∧
      -- It is included at most one epoch after its slot.
      state.slot.toNat ≤ attestation.data.slot.toNat + preset.SLOTS_PER_EPOCH.toNat ∧
      -- It names a committee of its slot, with one bit for each member.
      attestation.data.index < getCommitteeCountPerSlot config state attestation.data.target.epoch ∧
      (∃ committee, getBeaconCommittee config state attestation.data.slot attestation.data.index =
          .ok committee ∧ attestation.aggregationBits.bits.size = committee.size) ∧
      -- Its source is the justified checkpoint that the state holds for its target epoch.
      attestation.data.source =
        if attestation.data.target.epoch = getCurrentEpoch state then
          state.currentJustifiedCheckpoint
        else state.previousJustifiedCheckpoint := by
  unfold processAttestation at computed
  split at computed
  · exact absurd ‹_› (Nat.not_le_of_lt before)
  have countOk := getCommitteeCountPerSlotChecked_of_within (config := config)
    (state.validators.size_le (Nat.lt_trans before (by decide))) attestation.data.target.epoch
  dsimp only at computed
  rw [countOk] at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff,
    addChecked_ok_iff, Except.ok.injEq] at computed
  obtain ⟨_, recent, _, slotEpoch, earliest, ⟨_, earliestSum⟩, _, early, latest,
    ⟨_, latestSum⟩, _, late, count, countEq, _, index, committee, found, _, bits,
    _, _, _, source, _⟩ :=
    computed
  subst count
  refine ⟨recent, slotEpoch, ?_, ?_, index, ⟨committee, found, bits⟩, ?_⟩
  · rw [← earliestSum]
    exact UInt64.le_iff_toNat_le.mp early
  · rw [← latestSum]
    exact UInt64.le_iff_toNat_le.mp late
  · simpa [beq_iff_eq] using source

/-- Before Altair, a valid attestation joins the pending attestations of its target epoch. -/
theorem processAttestation_records {attestation : Attestation preset fork}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- The attestation, read with the parent slot, takes `state` to `after`.
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    -- A pending attestation exists.
    ∃ pending : PendingAttestation preset,
      -- The pending attestation holds the aggregation bits of the attestation.
      pending.aggregationBits.bits = attestation.aggregationBits.bits ∧
      -- The pending attestation holds the data of the attestation.
      pending.data = attestation.data ∧
      -- The inclusion delay is the slot of `state` minus the slot of the attestation.
      pending.inclusionDelay = state.slot - attestation.data.slot ∧
      -- The proposer that it records is the current proposer of `state`.
      getBeaconProposerIndex state = .ok pending.proposerIndex ∧
      -- Recording it in the list of the target epoch, current or previous, gives `after`.
      recordPendingAttestation state before
          (attestation.data.target.epoch == getCurrentEpoch state) pending = .ok after ∧
      -- The attestation has an indexed form on `after`.
      ∃ indexed, getIndexedAttestation config after attestation
          (.absent (Nat.lt_trans before (by decide))) = .ok indexed ∧
        -- The indexed form is valid on `after`, the state that holds it.
        isValidIndexedAttestation config checks after indexed = .ok true := by
  unfold processAttestation at computed
  split at computed
  · exact absurd ‹_› (Nat.not_le_of_lt before)
  have countOk := getCommitteeCountPerSlotChecked_of_within (config := config)
    (state.validators.size_le (Nat.lt_trans before (by decide))) attestation.data.target.epoch
  dsimp only at computed
  rw [countOk] at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, proposer, proposerOk, _, _,
    updated, recorded, indexed, indexedOk, valid, validOk, _, validTrue, rfl⟩ := computed
  subst validTrue
  exact ⟨_, rfl, rfl, rfl, proposerOk, recorded, indexed, indexedOk, validOk⟩

/-- Writing the flags of an epoch changes only the flags of that epoch, current or previous. -/
theorem setEpochParticipation_eq
    -- A state, and whether the current epoch is written rather than the previous one.
    (state : BeaconState preset fork) (current : Bool)
    -- The new flags.
    (participation : EpochParticipation preset fork) :
    -- Writing the flags gives `state` with two fields set.
    setEpochParticipation state current participation =
      { state with
        -- The flags of the current epoch are the new ones when it is written, else they stay.
        currentEpochParticipation :=
          if current then fun _ => participation else state.currentEpochParticipation
        -- The flags of the previous epoch stay when the current one is written, else are new.
        previousEpochParticipation :=
          if current then state.previousEpochParticipation else fun _ => participation } := by
  cases current <;> rfl

/-- From Altair, writing the flags of an epoch keeps the sizes of the registry and the balances.
-/
theorem sameSizes_setEpochParticipation (current : Bool)
    (participation : EpochParticipation preset fork) :
    SameSizes state (setEpochParticipation state current participation) := by
  rw [setEpochParticipation_eq]
  exact SameSizes.refl _

/-- Before Deneb, the inclusion deadline passes exactly when two facts hold.

The slot one epoch after the given slot fits in 64 bits.

The slot of the state is at most that slot. -/
theorem checkInclusionDeadline_ok_iff {slot : Slot} (before : fork < .dencun) :
    checkInclusionDeadline state slot = .ok () ↔
      slot.toNat + preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
        state.slot.toNat ≤ slot.toNat + preset.SLOTS_PER_EPOCH.toNat := by
  simp only [checkInclusionDeadline, before, ↓reduceIte, bind_ok_iff, ensure_ok_iff,
    liftAccessor_ok, liftArith, mapError_ok_iff, addChecked_ok_iff]
  constructor
  · rintro ⟨latest, ⟨fits, sum⟩, le⟩
    exact ⟨fits, sum ▸ UInt64.le_iff_toNat_le.mp le⟩
  · rintro ⟨fits, le⟩
    have sum : (slot + preset.SLOTS_PER_EPOCH).toNat = slot.toNat + preset.SLOTS_PER_EPOCH.toNat :=
      toNat_add_of_lt fits
    exact ⟨_, ⟨fits, sum⟩, UInt64.le_iff_toNat_le.mpr (sum ▸ le)⟩

/-- From Deneb, the inclusion deadline always passes, whatever the slots. -/
theorem checkInclusionDeadline_of_dencun {slot : Slot} (dencun : .dencun ≤ fork) :
    checkInclusionDeadline state slot = .ok () := by
  have notBefore : ¬fork < .dencun := Nat.not_lt.mpr dencun
  simp only [checkInclusionDeadline, notBefore, ↓reduceIte]
  rfl

/-- From Electra: with a shuffle that has a value, the committees are checked on that shuffle. -/
theorem attestationCommitteesSize_of_attesterShuffle {rulesFork : Base.Fork}
    {data : AttestationData}
    {active : Array ValidatorIndex} {shuffled : Array UInt64}
    -- The shuffle of the epoch of the slot of the data is `(active, shuffled)`.
    (shuffleOk :
      -- Each committee is cut with the count per slot of the epoch of the slot.
      attesterShuffle state (computeEpochAtSlot preset data.slot) = .ok (active, shuffled))
    -- The checked count of committees per slot of the target epoch gives the plain count.
    (countOk : getCommitteeCountPerSlotChecked config state data.target.epoch rulesFork =
      .ok (getCommitteeCountPerSlot config state data.target.epoch rulesFork))
    -- Any bits, list of committee indices and offset.
    (bits : Array Bool) (committees : List CommitteeIndex) (offset : Nat) :
    -- The walk over the committees of the attestation equals the walk on that shuffle.
    attestationCommitteesSize config state data bits rulesFork committees offset =
      attestationCommitteesSizeOf preset data.slot bits
        -- Each index is checked against the count per slot of the target epoch.
        (getCommitteeCountPerSlot config state data.target.epoch rulesFork)
        (getCommitteeCountPerSlot config state
          (computeEpochAtSlot preset data.slot) rulesFork) active shuffled
        committees offset := by
  cases committees with
  | nil => rfl
  | cons index rest =>
    simp only [attestationCommitteesSize, attestationCommitteesSizeOf, countOk, shuffleOk,
      liftAccessor,
      Except.mapError, bind, Except.bind]
    -- The left side checks the first index twice, and a check that passed passes again.
    cases ensure (index < getCommitteeCountPerSlot config state data.target.epoch rulesFork)
      (TransitionError.committeeIndexOutOfRange index
        (getCommitteeCountPerSlot config state data.target.epoch rulesFork)) <;> rfl

/-- From Electra: the total size of no committee is the offset that it starts from. -/
theorem attestationCommitteesSize_nil {rulesFork : Base.Fork} (data : AttestationData)
    (bits : Array Bool) (offset : Nat) :
    attestationCommitteesSize config state data bits rulesFork [] offset = .ok offset :=
  rfl

/-- From Electra: the total size of a list of committees adds the first committee, then the rest. -/
theorem attestationCommitteesSize_cons {rulesFork : Base.Fork}
    -- The data and the aggregation bits of an attestation.
    (data : AttestationData) (bits : Array Bool)
    -- The first committee index, the other indices and the offset into the bits.
    (index : CommitteeIndex) (rest : List CommitteeIndex) (offset : Nat) :
    -- On both sides the same checks run in the same order, and fail with the same error.
    attestationCommitteesSize config state data bits rulesFork (index :: rest) offset = (do
      -- The count of committees per slot of the target epoch is read.
      let count ←
        liftAccessor (getCommitteeCountPerSlotChecked config state data.target.epoch rulesFork)
      -- The first index is below that count.
      ensure (index < count) (.committeeIndexOutOfRange index count)
      -- The first committee is read at the slot of the data.
      let committee ← liftAccessor (getBeaconCommittee config state data.slot index rulesFork)
      -- The attesters of the first committee are read from the bits at the offset.
      let attesters ← liftAccessor (committeeAttesters bits offset committee)
      -- The first committee has at least one attester.
      ensure (attesters ≠ []) (.noCommitteeAttester index)
      -- The walk goes on over the rest, past the size of the first committee.
      attestationCommitteesSize config state data bits rulesFork rest
        (offset + committee.size)) := by
  cases countOk : getCommitteeCountPerSlotChecked config state data.target.epoch rulesFork with
  | error error =>
    simp [attestationCommitteesSize, countOk, liftAccessor, Except.mapError, bind, Except.bind]
  | ok count =>
    have same := getCommitteeCountPerSlotChecked_ok countOk
    subst count
    -- Without the shuffle, the left side cuts each committee alone, as the right side does.
    cases shuffleOk : attesterShuffle state (computeEpochAtSlot preset data.slot) with
    | error e =>
      simp only [attestationCommitteesSize, countOk, shuffleOk, liftAccessor, Except.mapError, bind,
        Except.bind]
    | ok pair =>
      obtain ⟨active, shuffled⟩ := pair
      rw [getBeaconCommittee_eq_of_attesterShuffle shuffleOk]
      simp only [attestationCommitteesSize_of_attesterShuffle shuffleOk countOk,
        attestationCommitteesSizeOf, liftAccessor, Except.mapError, bind, Except.bind]

/-- The walk over committees whose bits sit as blocks one after the other reaches the bit count.

Each block, read alone with its one committee, passes the walk with its own size. -/
theorem attestationCommitteesSize_blocks {rulesFork : Base.Fork} {data : AttestationData}
    {bits : Array Bool} (blocks : List (CommitteeIndex × Array Bool))
    (good : ∀ block ∈ blocks,
      attestationCommitteesSize config state data block.2 rulesFork [block.1] 0 =
        .ok block.2.size)
    {before : List Bool} (split : bits.toList = before ++ blocks.flatMap (·.2.toList)) :
    attestationCommitteesSize config state data bits rulesFork (blocks.map (·.1)) before.length =
      .ok bits.size := by
  induction blocks generalizing before with
  | nil =>
    have lengths := congrArg List.length split
    simp only [Array.length_toList, List.flatMap_nil, List.append_nil] at lengths
    rw [List.map_nil, attestationCommitteesSize_nil, lengths]
  | cons block rest ih =>
    have alone := good block List.mem_cons_self
    rw [attestationCommitteesSize_cons] at alone
    obtain ⟨count, countOk, alone⟩ := bind_ok_iff.mp alone
    obtain ⟨⟨⟩, belowOk, alone⟩ := bind_ok_iff.mp alone
    obtain ⟨committee, committeeOk, alone⟩ := bind_ok_iff.mp alone
    obtain ⟨here, hereOk, alone⟩ := bind_ok_iff.mp alone
    obtain ⟨⟨⟩, someOk, alone⟩ := bind_ok_iff.mp alone
    rw [attestationCommitteesSize_nil, Except.ok.injEq, Nat.zero_add] at alone
    rw [List.flatMap_cons, ← List.append_assoc] at split
    -- The block sits inside the bits, so its committee has the same attesters there.
    have inBits := committeeAttesters_block split alone.symm
    have rest' := ih (fun other member => good other (List.mem_cons_of_mem _ member)) split
    simp only [List.length_append, Array.length_toList, ← alone] at rest'
    rw [List.map_cons, attestationCommitteesSize_cons]
    simp only [bind, Except.bind] at countOk belowOk committeeOk hereOk someOk ⊢
    simp only [countOk, belowOk, committeeOk, inBits, hereOk, someOk, rest']

/-- From Electra, an attestation passes the committee check exactly when two checks pass. -/
theorem checkAttestationCommittees_eq_ok_iff_of_electra
    {stateFork : Base.Fork} {state : BeaconState preset stateFork}
    {attestation : Attestation preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork) :
    -- The committee check passes exactly when the following two hold.
    checkAttestationCommittees config state attestation = .ok () ↔
      -- The data index is 0 or 1 from Gloas, and 0 before.
      (if .glamsterdam ≤ fork then attestation.data.index < 2
        else attestation.data.index = 0) ∧
      -- The walk over the committees of the attestation reaches its number of bits.
      attestationCommitteesSize config state attestation.data attestation.aggregationBits.bits
          fork (getCommitteeIndices (attestation.committeeBits electra)) 0 =
        .ok attestation.aggregationBits.bits.size := by
  unfold checkAttestationCommittees
  rw [dite_eq_left electra]
  -- The check is the index check, then the walk, then the length of the bits.
  by_cases gloas : Fork.glamsterdam ≤ fork
  all_goals
    simp only [gloas, ↓reduceIte, ensure_ok_iff, bind_ok_iff, exists_const, exists_eq_right']

/-- Each committee that a checked attestation names has an index below the count.

The count is that of the committees in each slot of the target epoch. -/
theorem lt_getCommitteeCountPerSlot_of_checkAttestationCommittees
    {stateFork : Base.Fork} {state : BeaconState preset stateFork}
    {attestation : Attestation preset fork} {index : CommitteeIndex}
    (checked : checkAttestationCommittees config state attestation = .ok ())
    (named : if electra : .pectra ≤ fork then
        index ∈ getCommitteeIndices (attestation.committeeBits electra)
      else index = attestation.data.index) :
    index < getCommitteeCountPerSlot config state attestation.data.target.epoch fork := by
  -- Each committee of the walk has its index checked against the count.
  have walk : ∀ {committees : List CommitteeIndex} {offset size : Nat},
      attestationCommitteesSize config state attestation.data attestation.aggregationBits.bits
        fork committees offset = .ok size →
      index ∈ committees →
        index < getCommitteeCountPerSlot config state attestation.data.target.epoch fork := by
    intro committees
    induction committees with
    | nil =>
      intro _ _ _ mem
      simp at mem
    | cons first rest ih =>
      intro offset size sized mem
      rw [attestationCommitteesSize_cons] at sized
      obtain ⟨count, countOk, sized⟩ := bind_ok_iff.mp sized
      rw [getCommitteeCountPerSlotChecked_ok (liftAccessor_ok.mp countOk)] at sized
      obtain ⟨below, sized⟩ := bind_unit_ok_iff.mp sized
      obtain ⟨committee, -, sized⟩ := bind_ok_iff.mp sized
      obtain ⟨attesters, -, sized⟩ := bind_ok_iff.mp sized
      obtain ⟨-, sized⟩ := bind_unit_ok_iff.mp sized
      rcases List.mem_cons.mp mem with rfl | later
      · exact ensure_ok_iff.mp below
      · exact ih sized later
  by_cases electra : .pectra ≤ fork
  · simp only [electra, ↓reduceDIte] at named
    exact walk ((checkAttestationCommittees_eq_ok_iff_of_electra electra).mp checked).2 named
  · simp only [electra, ↓reduceDIte] at named
    subst named
    simp only [checkAttestationCommittees, electra, ↓reduceDIte] at checked
    obtain ⟨count, countOk, checked⟩ := bind_ok_iff.mp checked
    rw [getCommitteeCountPerSlotChecked_ok (liftAccessor_ok.mp countOk)] at checked
    exact ensure_ok_iff.mp (bind_unit_ok_iff.mp checked).1

/-- An attester of an attestation that passes the committee check sits in one of its committees. -/
theorem exists_mem_getBeaconCommittee_of_checkAttestationCommittees
    {stateFork : Base.Fork} {state : BeaconState preset stateFork}
    {attestation : Attestation preset fork} {indexed : IndexedAttestation preset fork}
    {validator : ValidatorIndex} {proof : Since .pq fork (AttestationProof preset)}
    -- The attestation passes the committee check.
    (checked : checkAttestationCommittees config state attestation = .ok ())
    -- The indexed form of the attestation is `indexed`.
    (indexedOk : getIndexedAttestation config state attestation proof = .ok indexed)
    -- The validator index is among the attesters of the indexed form.
    (attests : validator ∈ indexed.attestingIndices.data.toList) :
    -- A committee index and a committee exist.
    ∃ index committee,
      -- The index is below the count of committees per slot of the target epoch.
      index < getCommitteeCountPerSlot config state attestation.data.target.epoch fork ∧
      -- The committee is the one at that index of the slot of the attestation.
      getBeaconCommittee config state attestation.data.slot index fork = .ok committee ∧
      -- The validator index is in the committee.
      validator ∈ committee := by
  obtain ⟨attesters, attestersOk, data⟩ := getAttestingIndices_of_getIndexedAttestation indexedOk
  rw [data] at attests
  obtain ⟨index, committee, named, committeeOk, member⟩ :=
    exists_mem_getBeaconCommittee_of_getAttestingIndices attestersOk (by simpa using attests)
  exact ⟨index, committee, lt_getCommitteeCountPerSlot_of_checkAttestationCommittees checked named,
    committeeOk, member⟩

/-- From Gloas, weighing the payment of a block changes only the pending payments of builders. -/
theorem recordPaymentWeight_eq {gloas : .glamsterdam ≤ fork} {data : AttestationData}
    {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex}
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after) :
    after = { state with builderPendingPayments := after.builderPendingPayments } := by
  unfold recordPaymentWeight at computed
  dsimp only at computed
  split at computed
  rotate_left
  · cases computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, rfl⟩ := computed
  rfl

/-- From Gloas, weighing a payment reads whether the vote is for the block of its own slot. -/
theorem recordPaymentWeight_sameSlot {gloas : .glamsterdam ≤ fork}
    {data : AttestationData} {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex}
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after) :
    ∃ sameSlot, isAttestationSameSlot state data = .ok sameSlot := by
  unfold recordPaymentWeight at computed
  dsimp only at computed
  split at computed
  rotate_left
  · cases computed
  simp only [bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨sameSlot, sameOk, _⟩ := computed
  exact ⟨sameSlot, sameOk⟩

/-- From Gloas, the payment that an attestation weighs is inside the vector of payments. -/
theorem attestationPaymentPosition_lt_of_recordPaymentWeight {gloas : .glamsterdam ≤ fork}
    {data : AttestationData} {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex}
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after) :
    attestationPaymentPosition preset current data.slot <
      (state.builderPendingPayments gloas).elements.size := by
  unfold recordPaymentWeight at computed
  dsimp only at computed
  split at computed
  · assumption
  · cases computed

/-- From Gloas, weighing a payment leaves every payment at another position as it was. -/
theorem recordPaymentWeight_other {gloas : .glamsterdam ≤ fork} {data : AttestationData}
    {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex} {position : Nat}
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after)
    (other : position ≠ attestationPaymentPosition preset current data.slot) :
    (after.builderPendingPayments gloas)[position]? =
      (state.builderPendingPayments gloas)[position]? := by
  unfold recordPaymentWeight at computed
  dsimp only at computed
  split at computed
  rotate_left
  · cases computed
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, _, _, _, rfl⟩ := computed
  simp [Ne.symm other]

/-- From Gloas, a payment gains no weight unless the vote is for the block of its own slot. -/
theorem recordPaymentWeight_of_noWeight
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {data : AttestationData}
    -- The epoch of the vote, current or previous, the flags before and after it, and the attesters.
    {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex}
    -- Weighing the payment of the slot of the data takes `state` to `after`.
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after)
    -- The vote is not for the block of its own slot.
    (noWeight : isAttestationSameSlot state data = .ok false ∨
      -- Or the payment at the position of the slot is of no amount.
      ∀ payment, (state.builderPendingPayments gloas)[
        attestationPaymentPosition preset current data.slot]? = some payment →
          payment.withdrawal.amount = 0) :
    -- The state is unchanged.
    after = state := by
  unfold recordPaymentWeight at computed
  dsimp only at computed
  split at computed
  rotate_left
  · cases computed
  rename_i inside
  simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨sameSlot, sameOk, weight, weightOk, rfl⟩ := computed
  have found : (state.builderPendingPayments gloas)[
      attestationPaymentPosition preset current data.slot]? =
      some (state.builderPendingPayments gloas)[
        attestationPaymentPosition preset current data.slot] := by
    rw [RootedVector.getElem?_eq]
    exact Vector.getElem?_eq_getElem inside
  have notWeighed : ¬(sameSlot = true ∧ 0 <
      (state.builderPendingPayments gloas)[
        attestationPaymentPosition preset current data.slot].withdrawal.amount) := by
    rintro ⟨same, positive⟩
    rcases noWeight with notSame | zero
    · rw [notSame, same] at sameOk
      cases sameOk
    · rw [zero _ found] at positive
      exact absurd positive (by decide)
  simp only [notWeighed, ↓reduceIte, Except.ok.injEq] at weightOk
  subst weightOk
  have kept : (fun _ => (state.builderPendingPayments gloas).set
      (attestationPaymentPosition preset current data.slot)
        { (state.builderPendingPayments gloas)[
          attestationPaymentPosition preset current data.slot] with
          weight := (state.builderPendingPayments gloas)[
            attestationPaymentPosition preset current data.slot].weight } inside) =
      state.builderPendingPayments := by
    funext gloas'
    have same : gloas' = gloas := rfl
    subst same
    apply RootedVector.ext
    rw [RootedVector.elements_set]
    ext index bound
    by_cases same : index = attestationPaymentPosition preset current data.slot
    · subst same
      simp
      rfl
    · exact Vector.getElem_set_ne _ _ (Ne.symm same)
  simp only [kept]

/-- From Gloas, the weight of a payment after one attester. -/
theorem addPaymentWeight_eq_ok_iff {before updated : EpochParticipation preset fork}
    {weight result : Gwei} {index : ValidatorIndex} :
    -- Adding the attester at `index` to `weight` gives `result` exactly in the cases below.
    addPaymentWeight state before updated weight index = .ok result ↔
      -- The attester has an entry in both participation lists, else the index is out of range.
      ∃ old new, before.data[index.toNat]? = some old ∧ updated.data[index.toNat]? = some new ∧
        -- It adds its effective balance exactly when it had no flag before and has one after.
        if old = 0 ∧ new ≠ 0 then
          -- The attester is then a validator of the registry.
          ∃ validator, state.validators.data[index.toNat]? = some validator ∧
            -- The weight plus its effective balance is less than `2^64`, else it is an overflow.
            weight.toNat + validator.effectiveBalance.toNat < 2 ^ 64 ∧
            -- The result is that sum.
            result.toNat = weight.toNat + validator.effectiveBalance.toNat
        -- An attester that had a flag before, or has none after, leaves the weight as it was.
        else result = weight := by
  unfold addPaymentWeight
  rcases oldAt : before.data[index.toNat]? with _ | old
  · simp
  rcases newAt : updated.data[index.toNat]? with _ | new
  · simp
  simp only [Option.some.injEq, exists_and_left, exists_eq_left']
  by_cases zero : old = 0
  · subst zero
    by_cases unflagged : new = 0
    · subst unflagged
      simp [pure, Except.pure, eq_comm]
    · rcases found : state.validators.data[index.toNat]? with _ | validator <;>
        simp [unflagged, found, getValidator, bind_ok_iff, liftAccessor_ok, liftArith,
          mapError_ok_iff, addChecked_ok_iff]
  · simp [zero, pure, Except.pure, eq_comm]

/-- From Gloas, an attester that already had a flag in the epoch adds no weight to a payment.

That holds even when the attester gains another flag. -/
theorem addPaymentWeight_of_ne_zero {before updated : EpochParticipation preset fork}
    {weight : Gwei} {index : ValidatorIndex} {old new : ParticipationFlags}
    (oldAt : before.data[index.toNat]? = some old) (flagged : old ≠ 0)
    (newAt : updated.data[index.toNat]? = some new) :
    addPaymentWeight state before updated weight index = .ok weight :=
  addPaymentWeight_eq_ok_iff.mpr ⟨old, new, oldAt, newAt, by simp [flagged]⟩

/-- From Gloas, when no attester fails, the attesters add their effective balances to a weight.

Each adds its balance when it had no flag before and has one after, and nothing otherwise. -/
theorem foldlM_addPaymentWeight {before updated : EpochParticipation preset fork} :
    ∀ {attesters : List ValidatorIndex} {weight result : Gwei},
      attesters.foldlM (addPaymentWeight state before updated) weight = .ok result →
        result.toNat = weight.toNat + (attesters.map fun index =>
          if before.data[index.toNat]? = some 0 ∧ updated.data[index.toNat]? ≠ some 0 then
            ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0
          else 0).sum
  | [], _, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    simp [computed]
  | index :: rest, weight, result, computed => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨next, step, folded⟩ := computed
    rw [foldlM_addPaymentWeight folded, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    congr 1
    obtain ⟨old, new, oldAt, newAt, value⟩ := addPaymentWeight_eq_ok_iff.mp step
    rw [oldAt, newAt]
    split at value
    · rename_i fresh
      obtain ⟨validator, found, _, sum⟩ := value
      simp [fresh, found, sum]
    · rename_i fresh
      have notFresh : ¬(some old = some (0 : ParticipationFlags) ∧ some new ≠ some 0) := by
        simpa using fresh
      simp only [notFresh, value, ite_false, Nat.add_zero]

/-- The new attesters of a list, each added in turn, weigh a payment when the sum fits.

Each attester must have a byte before and after, and be a validator of the registry. -/
theorem foldlM_addPaymentWeight_exists {before updated : EpochParticipation preset fork} :
    ∀ (attesters : List ValidatorIndex) (weight : Gwei),
      (∀ attester ∈ attesters, attester.toNat < before.data.size ∧
        attester.toNat < updated.data.size ∧ attester.toNat < state.validators.data.size) →
      weight.toNat + (attesters.map fun index =>
        if before.data[index.toNat]? = some 0 ∧ updated.data[index.toNat]? ≠ some 0 then
          ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0
        else 0).sum < 2 ^ 64 →
      ∃ result, attesters.foldlM (addPaymentWeight state before updated) weight = .ok result
  | [], weight, _, _ => ⟨weight, rfl⟩
  | attester :: rest, weight, inside, fits => by
    obtain ⟨oldInside, newInside, registered⟩ := inside attester List.mem_cons_self
    rw [List.map_cons, List.sum_cons] at fits
    have oldAt := Array.getElem?_eq_getElem oldInside
    have newAt := Array.getElem?_eq_getElem newInside
    have found := Array.getElem?_eq_getElem registered
    -- The first attester adds its effective balance when it is new, which fits.
    obtain ⟨next, step, nextFits⟩ : ∃ next,
        addPaymentWeight state before updated weight attester = .ok next ∧
        next.toNat + (rest.map fun index =>
          if before.data[index.toNat]? = some 0 ∧ updated.data[index.toNat]? ≠ some 0 then
            ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0
          else 0).sum < 2 ^ 64 := by
      by_cases fresh : before.data[attester.toNat] = 0 ∧ updated.data[attester.toNat] ≠ 0
      · have head : (if before.data[attester.toNat]? = some 0 ∧
            updated.data[attester.toNat]? ≠ some 0 then
              ((state.validators.data[attester.toNat]?).map (·.effectiveBalance.toNat)).getD 0
            else 0) = state.validators.data[attester.toNat].effectiveBalance.toNat := by
          simp [oldAt, newAt, found, fresh]
        rw [head] at fits
        have added : weight.toNat + state.validators.data[attester.toNat].effectiveBalance.toNat <
            2 ^ 64 := by omega
        refine ⟨weight + state.validators.data[attester.toNat].effectiveBalance,
          addPaymentWeight_eq_ok_iff.mpr ⟨_, _, oldAt, newAt, ?_⟩, ?_⟩
        · rw [ite_eq_left fresh]
          exact ⟨_, found, added, Uint64.toNat_add_of_lt added⟩
        · rw [Uint64.toNat_add_of_lt added]
          omega
      · have head : (if before.data[attester.toNat]? = some 0 ∧
            updated.data[attester.toNat]? ≠ some 0 then
              ((state.validators.data[attester.toNat]?).map (·.effectiveBalance.toNat)).getD 0
            else 0) = 0 := by
          simp only [oldAt, newAt, Option.some.injEq, ne_eq]
          exact ite_eq_right fresh
        rw [head] at fits
        refine ⟨weight, addPaymentWeight_eq_ok_iff.mpr ⟨_, _, oldAt, newAt, ?_⟩, ?_⟩
        · rw [ite_eq_right fresh]
        · omega
    obtain ⟨result, folded⟩ := foldlM_addPaymentWeight_exists rest next
      (fun other member => inside other (List.mem_cons_of_mem _ member)) nextFits
    exact ⟨result, by rw [List.foldlM_cons, step]; exact folded⟩

/-- From Gloas, an attestation weighs the payment of its slot by the balances of new attesters. -/
theorem recordPaymentWeight_weight
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {data : AttestationData}
    -- The epoch of the vote, current or previous, and the flags before and after it.
    {current : Bool} {before updated : EpochParticipation preset fork}
    -- The attesters, whether the vote is for the block of its own slot, and a payment.
    {attesters : List ValidatorIndex} {sameSlot : Bool} {payment : BuilderPendingPayment}
    -- Weighing the payment of the slot of the data takes `state` to `after`.
    (computed : recordPaymentWeight state gloas data current before updated attesters = .ok after)
    -- Whether the vote is for the block of its own slot is `sameSlot`.
    (same : isAttestationSameSlot state data = .ok sameSlot)
    -- The payment at the position of the slot is `payment`.
    (found : (state.builderPendingPayments gloas)[
      attestationPaymentPosition preset current data.slot]? = some payment) :
    -- In `after`, the payment at that position is `payment` with a new weight `weight`.
    ∃ weight : Gwei, (after.builderPendingPayments gloas)[
        attestationPaymentPosition preset current data.slot]? = some { payment with weight } ∧
      -- The new weight is the old weight plus an amount.
      weight.toNat = payment.weight.toNat +
        -- The amount is zero unless the vote is for its own slot and the payment is positive.
        if sameSlot = true ∧ 0 < payment.withdrawal.amount then
          -- The amount is then the sum of the effective balances of the new attesters.
          (attesters.map fun index =>
            -- A new attester had no flag before the attestation and has one after it.
            if before.data[index.toNat]? = some 0 ∧ updated.data[index.toNat]? ≠ some 0 then
              ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0
            else 0).sum
        else 0 := by
  unfold recordPaymentWeight at computed
  dsimp only at computed
  split at computed
  rotate_left
  · cases computed
  rename_i inside
  have stored : (state.builderPendingPayments gloas)[
      attestationPaymentPosition preset current data.slot] = payment := by
    rw [RootedVector.getElem?_eq, Vector.getElem?_eq_getElem inside] at found
    exact Option.some.inj found
  subst stored
  simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨sameSlot', sameOk, weight, weightOk, rfl⟩ := computed
  rw [same, Except.ok.injEq] at sameOk
  subst sameOk
  refine ⟨weight, by simp, ?_⟩
  split at weightOk
  · rename_i weighs
    simp only [weighs, and_self, ite_true]
    exact foldlM_addPaymentWeight weightOk
  · rename_i weighs
    simp only [Except.ok.injEq] at weightOk
    simp [weighs, weightOk]

/-- From Gloas, weighing a payment with the same flags before and after returns the state.

No attester is new, so the payment gains no weight. -/
theorem recordPaymentWeight_of_same {gloas : .glamsterdam ≤ fork} {data : AttestationData}
    {current : Bool} {participation : EpochParticipation preset fork}
    {attesters : List ValidatorIndex}
    (computed : recordPaymentWeight state gloas data current participation participation
      attesters = .ok after) :
    after = state := by
  obtain ⟨sameSlot, same⟩ := recordPaymentWeight_sameSlot computed
  have inside := attestationPaymentPosition_lt_of_recordPaymentWeight computed
  have found : (state.builderPendingPayments gloas)[
      attestationPaymentPosition preset current data.slot]? =
      some (state.builderPendingPayments gloas)[
        attestationPaymentPosition preset current data.slot] := by
    rw [RootedVector.getElem?_eq]
    exact Vector.getElem?_eq_getElem inside
  obtain ⟨weight, weighed, sum⟩ := recordPaymentWeight_weight computed same found
  -- With the same flags before and after, no attester is new, so the weight gains nothing.
  have kept : weight = (state.builderPendingPayments gloas)[
      attestationPaymentPosition preset current data.slot].weight :=
    UInt64.toNat_inj.mp (by simpa [List.map_const'] using sum)
  subst kept
  have payments : after.builderPendingPayments = state.builderPendingPayments := by
    funext gloas'
    apply RootedVector.ext
    apply Vector.ext
    intro position bound
    apply Option.some.inj
    rw [← Vector.getElem?_eq_getElem bound, ← Vector.getElem?_eq_getElem bound,
      ← RootedVector.getElem?_eq, ← RootedVector.getElem?_eq]
    by_cases here : position = attestationPaymentPosition preset current data.slot
    · subst here
      rw [weighed, found]
    · exact recordPaymentWeight_other computed here
  rw [recordPaymentWeight_eq computed, payments]

/-- From Gloas, a vote weighs the payment of its slot when its own slot is known and the sum fits.

The position must be in the vector of payments. -/
theorem recordPaymentWeight_exists {gloas : .glamsterdam ≤ fork} {data : AttestationData}
    {current : Bool} {before updated : EpochParticipation preset fork}
    {attesters : List ValidatorIndex} {same : Bool}
    (sameOk : isAttestationSameSlot state data = .ok same)
    (position : attestationPaymentPosition preset current data.slot <
      2 * preset.SLOTS_PER_EPOCH.toNat)
    (inside : ∀ attester ∈ attesters, attester.toNat < before.data.size ∧
      attester.toNat < updated.data.size ∧ attester.toNat < state.validators.data.size)
    (fits : (state.builderPendingPayments gloas)[
        attestationPaymentPosition preset current data.slot].weight.toNat +
      (attesters.map fun index =>
        if before.data[index.toNat]? = some 0 ∧ updated.data[index.toNat]? ≠ some 0 then
          ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0
        else 0).sum < 2 ^ 64) :
    ∃ after, recordPaymentWeight state gloas data current before updated attesters = .ok after := by
  unfold recordPaymentWeight
  have size : attestationPaymentPosition preset current data.slot <
      (state.builderPendingPayments gloas).elements.size := by simpa using position
  rw [dite_eq_left size]
  obtain ⟨weight, weighed⟩ : ∃ weight, (if same = true ∧ 0 < (state.builderPendingPayments
      gloas)[attestationPaymentPosition preset current data.slot].withdrawal.amount then
        attesters.foldlM (addPaymentWeight state before updated) (state.builderPendingPayments
          gloas)[attestationPaymentPosition preset current data.slot].weight
      else pure (state.builderPendingPayments gloas)[
        attestationPaymentPosition preset current data.slot].weight) = .ok weight := by
    split
    · exact foldlM_addPaymentWeight_exists _ _ inside fits
    · exact ⟨_, rfl⟩
  simp only [liftAccessor, sameOk, Except.mapError, bind, Except.bind]
  rw [weighed]
  exact ⟨_, rfl⟩

/-- Writing the flags of an epoch keeps the proposer of the slot, which reads no flag. -/
theorem getBeaconProposerIndex_setEpochParticipation (current : Bool)
    (participation : EpochParticipation preset fork) :
    getBeaconProposerIndex (setEpochParticipation state current participation) =
      getBeaconProposerIndex state := by
  cases current <;> rfl

/-- From Altair, the attestation step is the one of Altair and later forks. -/
theorem processAttestation_of_altair {state : BeaconState preset fork} {config : Config}
    {checks : SignatureChecks} {attestation : Attestation preset fork} {parentSlot : Slot}
    (altair : .altair ≤ fork) :
    processAttestation config checks state parentSlot attestation =
      processAttestationAltair config checks state attestation altair parentSlot := by
  simp [processAttestation, altair]

/-- From Altair, the checks and the values of a successful attestation, each value with its step.

It writes the flags of its target epoch, then raises the balance of the proposer.

From Gloas it then weighs a builder payment. -/
structure AttestationAltairRun (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (attestation : Attestation preset fork)
    (altair : .altair ≤ fork) (parentSlot : Slot) where
  /-- The target epoch is the previous or the current epoch of the state before the attestation. -/
  recentOk : attestation.data.target.epoch = getPreviousEpoch state ∨
    attestation.data.target.epoch = getCurrentEpoch state
  /-- The target epoch is the epoch of the slot of the attestation. -/
  slotEpochOk : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot
  /-- The attestation slot plus the least inclusion delay is at most the slot of the state. -/
  delayOk : attestation.data.slot.toNat + (minAttestationInclusionDelay preset fork).toNat ≤
    state.slot.toNat
  /-- The check of the inclusion deadline passes on the state before the attestation. -/
  deadlineOk : checkInclusionDeadline state attestation.data.slot = .ok ()
  /-- The check of the committees and the bits passes on the state before the attestation. -/
  committeesOk : checkAttestationCommittees config state attestation = .ok ()
  /-- The indices of the participation flags that the attestation earns. -/
  earned : List UInt64
  /-- The reading of the earned flags, from the state before the attestation, succeeds. -/
  earnedOk : getAttestationParticipationFlagIndices state attestation.data
    (state.slot - attestation.data.slot) parentSlot = .ok earned
  /-- Before PQ the indexing succeeds and the signature check of the indexed form is true.

  From PQ the attestation carries no signature, and the proof of the block shows it. -/
  signedOk : ∀ before : fork < .pq, ∃ indexed,
    getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
    isValidIndexedAttestation config checks state indexed = .ok true
  /-- The total active balance. -/
  total : Gwei
  /-- The reading of the total active balance, from the state before the attestation, succeeds. -/
  totalOk : getTotalActiveBalance state = .ok total
  /-- The attesters of the attestation. -/
  attesters : List ValidatorIndex
  /-- The reading of the attesters, from the state before the attestation, succeeds. -/
  attestersOk : getAttestingIndices config state attestation = .ok attesters
  /-- The flags of the target epoch after the flags of each attester are added. -/
  updated : EpochParticipation preset fork
  /-- The sum of the rewards of the new flags. -/
  numerator : Gwei
  /-- Adding the flags of each attester, from the flags of the target epoch before, succeeds. -/
  foldedOk : attesters.foldlM (addAttesterFlags state total earned)
    ((if attestation.data.target.epoch == getCurrentEpoch state then
      state.currentEpochParticipation altair
    else state.previousEpochParticipation altair), 0) = .ok (updated, numerator)
  /-- The proposer of the slot. -/
  proposer : ValidatorIndex
  /-- The proposer, read from the state before the attestation, since the new flags keep it. -/
  proposerOk : getBeaconProposerIndex state = .ok proposer
  /-- The state after the proposer reward. -/
  raised : BeaconState preset fork
  /-- The proposer reward succeeds from the state with the new flags. -/
  raisedOk : increaseBalance (setEpochParticipation state
      (attestation.data.target.epoch == getCurrentEpoch state) updated) proposer
    (numerator / ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR /
      PROPOSER_WEIGHT)) = .ok raised
  /-- The last state: after the weighing from Gloas, and after the proposer reward before. -/
  weighed : BeaconState preset fork
  /-- From Gloas, the weighing of the payment succeeds from the state after the proposer reward. -/
  weighedOk : ∀ gloas : .glamsterdam ≤ fork, recordPaymentWeight raised gloas attestation.data
    (attestation.data.target.epoch == getCurrentEpoch state)
    (if attestation.data.target.epoch == getCurrentEpoch state then
      state.currentEpochParticipation altair
    else state.previousEpochParticipation altair) updated attesters = .ok weighed
  /-- Before Gloas no payment is weighed, so the last state is the one after the proposer reward. -/
  weighedBefore : fork < .glamsterdam → weighed = raised

/-- The state after an attestation: the state after the weighing of the payment, if one runs. -/
abbrev AttestationAltairRun.result {attestation : Attestation preset fork}
    {altair : .altair ≤ fork}
    (run : AttestationAltairRun config checks state attestation altair parentSlot) :
    BeaconState preset fork :=
  run.weighed

/-- After the proposer reward, an attestation writes only the pending payments of the builders. -/
theorem AttestationAltairRun.result_writes {attestation : Attestation preset fork}
    {altair : .altair ≤ fork}
    (run : AttestationAltairRun config checks state attestation altair parentSlot) :
    run.result =
      { run.raised with builderPendingPayments := run.result.builderPendingPayments } := by
  by_cases gloas : .glamsterdam ≤ fork
  -- From Gloas the weighing of a payment writes only the pending payments.
  · exact recordPaymentWeight_eq (run.weighedOk gloas)
  -- Before Gloas the result is the state after the proposer reward.
  · have kept : run.result = run.raised := run.weighedBefore (Nat.lt_of_not_le gloas)
    rw [kept]

/-- The last step of a run gives its result: the weighing from Gloas, a plain return before. -/
theorem AttestationAltairRun.weigh_ok {attestation : Attestation preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    -- A run of the attestation from `state`, with its states and results.
    (run : AttestationAltairRun config checks state attestation altair parentSlot) :
    -- From Gloas, weighing the payment of the slot from the raised state gives the result.
    (if gloas : .glamsterdam ≤ fork then
      recordPaymentWeight run.raised gloas attestation.data
        -- The vote is for the current epoch when the target is the current epoch.
        (attestation.data.target.epoch == getCurrentEpoch state)
        -- The flags before are those of the target epoch, current or previous.
        (if attestation.data.target.epoch == getCurrentEpoch state then
          state.currentEpochParticipation altair
        else state.previousEpochParticipation altair) run.updated run.attesters
    -- Before Gloas, the result is the raised state.
    else pure run.raised) = .ok run.result := by
  split
  · exact run.weighedOk _
  · rename_i gloas
    rw [AttestationAltairRun.result, run.weighedBefore (Nat.lt_of_not_le gloas)]
    rfl

/-- From Altair, a successful attestation gives a run whose result is the state it returns.

The weighing of the payment runs from Gloas. -/
theorem processAttestationAltair_steps {attestation : Attestation preset fork}
    {altair : .altair ≤ fork}
    (computed :
      processAttestationAltair config checks state attestation altair parentSlot = .ok after) :
    ∃ run : AttestationAltairRun config checks state attestation altair parentSlot,
      after = run.result := by
  unfold processAttestationAltair at computed
  by_cases before : fork < .pq
  · simp only [before, ↓reduceDIte, bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftArith,
      mapError_ok_iff, addChecked_ok_iff, getBeaconProposerIndex_setEpochParticipation,
      Prod.exists] at computed
    obtain ⟨_, recent, _, slotEpoch, earliest, ⟨_, sum⟩, _, included, _, deadline, _,
      committees, earned, earnedOk, indexed, indexedOk, valid, validOk, _, validTrue, total,
      totalOk, attesters, attestersOk, updated, numerator, folded, proposer, proposerOk,
      raised, raisedOk, final⟩ := computed
    -- The signature check returned true.
    subst validTrue
    refine ⟨⟨recent, slotEpoch, ?_, deadline, committees, earned, earnedOk,
      fun _ => ⟨indexed, indexedOk, validOk⟩, total, totalOk, attesters, attestersOk, updated,
      numerator, folded, proposer, proposerOk, raised, raisedOk, after, fun gloas => ?_,
      fun early => ?_⟩, rfl⟩
    -- The earliest slot of inclusion is the sum without overflow.
    · rw [← sum]
      exact UInt64.le_iff_toNat_le.mp included
    -- A step under a fork bound runs on one side of the bound, and keeps the state on the other.
    · simpa only [gloas, ↓reduceDIte] using final
    · have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
      simp only [notGloas, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at final
      exact final.symm
  · simp only [before, ↓reduceDIte, bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftArith,
      mapError_ok_iff, addChecked_ok_iff, getBeaconProposerIndex_setEpochParticipation,
      Prod.exists] at computed
    obtain ⟨_, recent, _, slotEpoch, earliest, ⟨_, sum⟩, _, included, _, deadline, _,
      committees, earned, earnedOk, total, totalOk, attesters, attestersOk, updated, numerator,
      folded, proposer, proposerOk, raised, raisedOk, final⟩ := computed
    -- From PQ there is no signature to check.
    refine ⟨⟨recent, slotEpoch, ?_, deadline, committees, earned, earnedOk,
      fun later => absurd later before, total, totalOk, attesters, attestersOk, updated,
      numerator, folded, proposer, proposerOk, raised, raisedOk, after, fun gloas => ?_,
      fun early => ?_⟩, rfl⟩
    · rw [← sum]
      exact UInt64.le_iff_toNat_le.mp included
    · simpa only [gloas, ↓reduceDIte] using final
    · have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
      simp only [notGloas, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at final
      exact final.symm

/-- Given a run, an attestation from Altair succeeds and returns its result. -/
theorem processAttestationAltair_eq_result {attestation : Attestation preset fork}
    {altair : .altair ≤ fork}
    (run : AttestationAltairRun config checks state attestation altair parentSlot) :
    processAttestationAltair config checks state attestation altair parentSlot =
      .ok run.result := by
  -- The earliest slot of inclusion is at most the slot of the state, so it fits in 64 bits.
  have fits : attestation.data.slot.toNat + (minAttestationInclusionDelay preset fork).toNat <
      2 ^ 64 := Nat.lt_of_le_of_lt run.delayOk state.slot.toNat_lt
  unfold processAttestationAltair
  by_cases before : fork < .pq
  · obtain ⟨indexed, indexedOk, validOk⟩ := run.signedOk before
    simp only [before, ↓reduceDIte, bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftArith,
      mapError_ok_iff, addChecked_ok_iff, getBeaconProposerIndex_setEpochParticipation,
      Prod.exists]
    refine ⟨(), run.recentOk, (), run.slotEpochOk, _, ⟨fits, toNat_add_of_lt fits⟩, (), ?_, (),
      run.deadlineOk, (), run.committeesOk, run.earned, run.earnedOk, indexed, indexedOk,
      true, validOk, (), rfl, run.total, run.totalOk, run.attesters, run.attestersOk,
      run.updated, run.numerator, run.foldedOk, run.proposer, run.proposerOk, run.raised,
      run.raisedOk, run.weigh_ok⟩
    exact UInt64.le_iff_toNat_le.mpr (by rw [toNat_add_of_lt fits]; exact run.delayOk)
  · simp only [before, ↓reduceDIte, bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftArith,
      mapError_ok_iff, addChecked_ok_iff, getBeaconProposerIndex_setEpochParticipation,
      Prod.exists]
    refine ⟨(), run.recentOk, (), run.slotEpochOk, _, ⟨fits, toNat_add_of_lt fits⟩, (), ?_, (),
      run.deadlineOk, (), run.committeesOk, run.earned, run.earnedOk, run.total, run.totalOk,
      run.attesters, run.attestersOk, run.updated, run.numerator, run.foldedOk, run.proposer,
      run.proposerOk, run.raised, run.raisedOk, run.weigh_ok⟩
    exact UInt64.le_iff_toNat_le.mpr (by rw [toNat_add_of_lt fits]; exact run.delayOk)

/-- From Altair, an attestation passes exactly when its checks pass and each step succeeds. -/
theorem processAttestationAltair_eq_ok_iff {attestation : Attestation preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork} :
    -- With the parent slot, the attestation takes `state` to `after` exactly when all below hold.
    processAttestationAltair config checks state attestation altair parentSlot = .ok after ↔
      -- Its target is the previous or the current epoch.
      ((attestation.data.target.epoch = getPreviousEpoch state ∨
          attestation.data.target.epoch = getCurrentEpoch state) ∧
        -- Its target is the epoch of its slot.
        attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
        -- It is included at least the least inclusion delay after its slot.
        attestation.data.slot.toNat + (minAttestationInclusionDelay preset fork).toNat ≤
          state.slot.toNat ∧
        -- It meets the inclusion deadline, and its bits fit its committees.
        checkInclusionDeadline state attestation.data.slot = .ok () ∧
        checkAttestationCommittees config state attestation = .ok ()) ∧
      -- The reads follow the checks, which form one conjunct so that a new check moves no read.
      ∃ earned total attesters updated numerator proposer raised,
        -- It earns the flags `earned`, from its inclusion delay and the parent slot.
        getAttestationParticipationFlagIndices state attestation.data
          (state.slot - attestation.data.slot) parentSlot = .ok earned ∧
        -- Before PQ its indexed form passes the signature check.
        (∀ before : fork < .pq, ∃ indexed,
          -- Its indexed form is valid: nonempty, strictly increasing indices and a valid signature.
          getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
          isValidIndexedAttestation config checks state indexed = .ok true) ∧
        -- The total active balance is `total`.
        getTotalActiveBalance state = .ok total ∧
        -- Its attesters are `attesters`.
        getAttestingIndices config state attestation = .ok attesters ∧
        -- Each attester gets the flags it earned in the epoch of the target.
        attesters.foldlM (addAttesterFlags state total earned)
          -- The numerator starts at zero and sums the rewards of the new flags.
          ((if attestation.data.target.epoch == getCurrentEpoch state then
            state.currentEpochParticipation altair
          else state.previousEpochParticipation altair), 0) = .ok (updated, numerator) ∧
        -- The proposer of the slot is `proposer`.
        getBeaconProposerIndex state = .ok proposer ∧
        -- The new flags are written, and the proposer reward then gives `raised`.
        increaseBalance (setEpochParticipation state
            (attestation.data.target.epoch == getCurrentEpoch state) updated) proposer
          -- The reward is the numerator over `(64 - 8) * 64 / 8 = 448`, rounded down.
          --
          -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
          (numerator / ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR /
            PROPOSER_WEIGHT)) = .ok raised ∧
        -- From Gloas the new attesters weigh a builder payment, which takes `raised` to `after`.
        if gloas : .glamsterdam ≤ fork then
          recordPaymentWeight raised gloas attestation.data
            (attestation.data.target.epoch == getCurrentEpoch state)
            (if attestation.data.target.epoch == getCurrentEpoch state then
              state.currentEpochParticipation altair
            else state.previousEpochParticipation altair) updated attesters = .ok after
        -- Before Gloas the step ends with the proposer reward, so `after` is `raised`.
        else raised = after := by
  constructor
  · intro computed
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
    refine ⟨⟨run.recentOk, run.slotEpochOk, run.delayOk, run.deadlineOk, run.committeesOk⟩,
      run.earned, run.total, run.attesters, run.updated, run.numerator, run.proposer,
      run.raised, run.earnedOk, run.signedOk, run.totalOk, run.attestersOk, run.foldedOk,
      run.proposerOk, run.raisedOk, ?_⟩
    -- The last step is the weighing of the payment from Gloas, and a plain return before.
    split
    · exact run.weighedOk _
    · rename_i gloas
      exact (run.weighedBefore (Nat.lt_of_not_le gloas)).symm
  · rintro ⟨⟨recent, slotEpoch, delay, deadline, committees⟩, earned, total, attesters,
      updated, numerator, proposer, raised, earnedOk, signed, totalOk, attestersOk,
      folded, proposerOk, raisedOk, final⟩
    -- The facts are those of a run whose last state is the state after the attestation.
    refine processAttestationAltair_eq_result ⟨recent, slotEpoch, delay, deadline, committees,
      earned, earnedOk, signed, total, totalOk, attesters, attestersOk, updated, numerator,
      folded, proposer, proposerOk, raised, raisedOk, after, fun gloas => ?_, fun early => ?_⟩
    -- The last step is the weighing of the payment from Gloas, and a plain return before.
    · simpa only [gloas, ↓reduceDIte] using final
    · have notGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt early
      simp only [notGloas, ↓reduceDIte] at final
      exact final.symm

/-- From Altair, an attestation that passes meets its checks, and each of its reads succeeds. -/
theorem processAttestationAltair_reads {attestation : Attestation preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    -- The attestation, read with the parent slot, takes `state` to `after`.
    (computed :
      processAttestationAltair config checks state attestation altair parentSlot = .ok after) :
    -- Its target is the previous or the current epoch.
    ((attestation.data.target.epoch = getPreviousEpoch state ∨
        attestation.data.target.epoch = getCurrentEpoch state) ∧
      -- Its target is the epoch of its slot.
      attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
      attestation.data.slot.toNat + (minAttestationInclusionDelay preset fork).toNat ≤
        state.slot.toNat ∧
      -- It meets the inclusion deadline, and its bits fit its committees.
      checkInclusionDeadline state attestation.data.slot = .ok () ∧
      checkAttestationCommittees config state attestation = .ok ()) ∧
    -- The reads follow the checks, in the order of the equivalence.
    ∃ earned total attesters updated numerator proposer raised,
      -- It earns the flags `earned`, from its inclusion delay and the parent slot.
      getAttestationParticipationFlagIndices state attestation.data
        (state.slot - attestation.data.slot) parentSlot = .ok earned ∧
      (∀ before : fork < .pq, ∃ indexed,
        -- Its indexed form is valid: nonempty, strictly increasing indices and a valid signature.
        getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
        isValidIndexedAttestation config checks state indexed = .ok true) ∧
      -- The total active balance is `total`.
      getTotalActiveBalance state = .ok total ∧
      -- Its attesters are `attesters`.
      getAttestingIndices config state attestation = .ok attesters ∧
      -- Each attester gets the flags it earned in the epoch of the target.
      attesters.foldlM (addAttesterFlags state total earned)
        -- The numerator starts at zero and sums the rewards of the new flags.
        ((if attestation.data.target.epoch == getCurrentEpoch state then
          state.currentEpochParticipation altair
        else state.previousEpochParticipation altair), 0) = .ok (updated, numerator) ∧
      -- The proposer of the slot is `proposer`.
      getBeaconProposerIndex state = .ok proposer ∧
      -- The new flags are written, and the proposer reward then gives `raised`.
      increaseBalance (setEpochParticipation state
          (attestation.data.target.epoch == getCurrentEpoch state) updated) proposer
        -- The reward is the numerator over `(64 - 8) * 64 / 8 = 448`, rounded down.
        --
        -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
        (numerator / ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR /
          PROPOSER_WEIGHT)) = .ok raised ∧
      -- The steps after the proposer reward write only the pending payments of the builders.
      after = { raised with builderPendingPayments := after.builderPendingPayments } := by
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  exact ⟨⟨run.recentOk, run.slotEpochOk, run.delayOk, run.deadlineOk, run.committeesOk⟩,
    run.earned, run.total, run.attesters, run.updated, run.numerator, run.proposer,
    run.raised, run.earnedOk, run.signedOk, run.totalOk, run.attestersOk, run.foldedOk,
    run.proposerOk, run.raisedOk, run.result_writes⟩

/-- From Altair, an attestation writes the flags of its target epoch and raises one balance. -/
theorem processAttestationAltair_writes {attestation : Attestation preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    -- The attestation, read with the parent slot, takes `state` to `after`.
    (computed :
      processAttestationAltair config checks state attestation altair parentSlot = .ok after) :
    -- New flags, a proposer, a reward and a raised state exist.
    ∃ updated proposer reward raised,
      -- Writing the flags of the target epoch, then the reward to the proposer, gives `raised`.
      increaseBalance (setEpochParticipation state
          (attestation.data.target.epoch == getCurrentEpoch state) updated) proposer reward =
        .ok raised ∧
      -- Apart from the pending payments of the builders, `after` is `raised`.
      after = { raised with builderPendingPayments := after.builderPendingPayments } := by
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  exact ⟨run.updated, run.proposer, _, run.raised, run.raisedOk, run.result_writes⟩

/-- Before Gloas, an attestation that passes meets its checks, and each of its reads succeeds. -/
theorem processAttestationAltair_reads_of_lt_gloas {attestation : Attestation preset fork}
    -- The fork is Altair or later.
    {altair : .altair ≤ fork}
    -- The fork is before Gloas.
    (early : fork < .glamsterdam)
    -- The attestation, read with the parent slot, takes `state` to `after`.
    (computed :
      processAttestationAltair config checks state attestation altair parentSlot = .ok after) :
    -- Its target is the previous or the current epoch.
    ((attestation.data.target.epoch = getPreviousEpoch state ∨
        attestation.data.target.epoch = getCurrentEpoch state) ∧
      -- Its target is the epoch of its slot.
      attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
      -- It is included at least the least inclusion delay after its slot.
      attestation.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤
        state.slot.toNat ∧
      -- It meets the inclusion deadline, and its bits fit its committees.
      checkInclusionDeadline state attestation.data.slot = .ok () ∧
      checkAttestationCommittees config state attestation = .ok ()) ∧
    -- The reads follow the checks, in the order of the equivalence.
    ∃ earned total attesters updated numerator proposer,
      -- It earns the flags `earned`, from its inclusion delay and the parent slot.
      getAttestationParticipationFlagIndices state attestation.data
        (state.slot - attestation.data.slot) parentSlot = .ok earned ∧
      (∀ before : fork < .pq, ∃ indexed,
        -- Its indexed form is valid: nonempty, strictly increasing indices and a valid signature.
        getIndexedAttestation config state attestation (.absent before) = .ok indexed ∧
        isValidIndexedAttestation config checks state indexed = .ok true) ∧
      -- The total active balance is `total`.
      getTotalActiveBalance state = .ok total ∧
      -- Its attesters are `attesters`.
      getAttestingIndices config state attestation = .ok attesters ∧
      -- Each attester gets the flags it earned in the epoch of the target.
      attesters.foldlM (addAttesterFlags state total earned)
        -- The numerator starts at zero and sums the rewards of the new flags.
        ((if attestation.data.target.epoch == getCurrentEpoch state then
          state.currentEpochParticipation altair
        else state.previousEpochParticipation altair), 0) = .ok (updated, numerator) ∧
      -- The proposer of the slot is `proposer`.
      getBeaconProposerIndex state = .ok proposer ∧
      -- The new flags are written, and the proposer reward, the last step, gives `after`.
      increaseBalance (setEpochParticipation state
          (attestation.data.target.epoch == getCurrentEpoch state) updated) proposer
        -- The reward is the numerator over `(64 - 8) * 64 / 8 = 448`, rounded down.
        --
        -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
        (numerator / ((WEIGHT_DENOMINATOR - PROPOSER_WEIGHT) * WEIGHT_DENOMINATOR /
          PROPOSER_WEIGHT)) = .ok after := by
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  -- Before Gloas the step returns the state after the proposer reward.
  have kept : run.result = run.raised := run.weighedBefore early
  rw [kept]
  -- Before Gloas, and so before PQ, the least inclusion delay is `MIN_ATTESTATION_INCLUSION_DELAY`.
  have delay := run.delayOk
  rw [minAttestationInclusionDelay_of_lt_pq (Nat.lt_trans early (by decide))] at delay
  exact ⟨⟨run.recentOk, run.slotEpochOk, delay, run.deadlineOk, run.committeesOk⟩,
    run.earned, run.total, run.attesters, run.updated, run.numerator, run.proposer,
    run.earnedOk, run.signedOk, run.totalOk, run.attestersOk, run.foldedOk,
    run.proposerOk, run.raisedOk⟩

/-- From Altair, an attestation keeps the sizes of the registry and the balances. -/
theorem sameSizes_processAttestationAltair {attestation : Attestation preset fork}
    {altair : .altair ≤ fork}
    (computed :
      processAttestationAltair config checks state attestation altair parentSlot = .ok after) :
    SameSizes state after := by
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  have raised :=
    (sameSizes_setEpochParticipation _ _).trans (sameSizes_increaseBalance run.raisedOk)
  rw [run.result_writes]
  exact raised

theorem sameSizes_processAttestation {attestation : Attestation preset fork}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    SameSizes state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    exact sameSizes_processAttestationAltair computed
  · obtain ⟨_, _, _, _, _, recorded, _⟩ :=
      processAttestation_records (Nat.lt_of_not_le altair) computed
    exact sameSizes_recordPendingAttestation recorded

/-! ## Deposits -/

/-- Before PQ, a deposit names a validator by its key as it is. -/
theorem depositRegistryKey_of_lt_pq (before : fork < .pq) (pubkey : BLSPubkey) :
    depositRegistryKey fork pubkey = pubkey := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [depositRegistryKey, notPq, ↓reduceIte]

/-- Before PQ, a deposit is accepted when its signature is valid. -/
theorem depositSignatureAccepted_of_lt_pq (before : fork < .pq) (deposit : PendingDeposit) :
    depositSignatureAccepted config checks fork deposit =
      isValidDepositSignature config checks deposit.pubkey deposit.withdrawalCredentials
        deposit.amount deposit.signature := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [depositSignatureAccepted, notPq, ↓reduceIte]

/-- Before PQ, a deposit sets no extra field of its validator. -/
theorem depositExtras_of_lt_pq (before : fork < .pq) (deposit : PendingDeposit) :
    depositExtras config state deposit = .none := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp only [depositExtras, notPq, ↓reduceIte]

/-- Before PQ, a deposit checks no extra field. -/
theorem checkDepositExtras_of_lt_pq (before : fork < .pq) (deposit : PendingDeposit) :
    checkDepositExtras config state deposit = .ok () := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt before
  simp [checkDepositExtras, notPq, pure, Except.pure]

/-- The validator of a deposit neither exits nor withdraws, or it is from a legacy deposit at PQ.

That one has a withdrawable epoch within 64 bits.

It exits at the current epoch, and withdraws after the least withdrawal delay. -/
theorem depositExtras_cases (deposit : PendingDeposit) :
    -- The first case can occur at every fork.
    ((depositExtras config state deposit).exitEpoch = FAR_FUTURE_EPOCH ∧
      (depositExtras config state deposit).withdrawableEpoch = FAR_FUTURE_EPOCH) ∨
    -- The second case is a legacy deposit at PQ, with the withdrawable epoch within 64 bits.
    (.pq ≤ fork ∧ isLegacyPubkey deposit.pubkey.bytes = true ∧
      (depositExtras config state deposit).exitEpoch = getCurrentEpoch state ∧
      (depositExtras config state deposit).withdrawableEpoch.toNat =
        (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) := by
  by_cases late : Fork.pq ≤ fork
  · by_cases legacy : isLegacyPubkey deposit.pubkey.bytes = true ∧
        (getCurrentEpoch state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64
    · refine .inr ⟨late, legacy.1, ?_, ?_⟩ <;>
        simp only [depositExtras, late, legacy, ↓reduceIte, ↓reduceDIte, UInt64.toNat_add,
          Nat.mod_eq_of_lt legacy.2, and_self]
    · refine .inl ⟨?_, ?_⟩ <;>
        simp only [depositExtras, late, legacy, ↓reduceIte, ↓reduceDIte] <;> rfl
  · refine .inl ⟨?_, ?_⟩ <;> simp only [depositExtras, late, ↓reduceIte] <;> rfl

/-- At every fork, a successful deposit to a known key raises the balance of its first validator.

The key is in the form of the registry: from PQ, the request form of the leanXMSS key it names.

It adds the amount of the deposit at the index of that position, which is below `2^64`. -/
theorem applyPendingDeposit_known_increase {deposit : PendingDeposit} {position : Nat}
    -- The first validator with the registry form of the deposit key is at `position`.
    (known : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey) =
      some position)
    -- The deposit takes `state` to `after`.
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    -- The index of that position is below `2^64`.
    ∃ index : ValidatorIndex, index.toNat = position ∧
      -- The deposit raises the balance at that index by its amount.
      increaseBalance state index deposit.amount = .ok after := by
  simp only [applyPendingDeposit, known, liftAccessor_ok, bind_ok_iff, liftArith,
    mapError_ok_iff] at computed
  obtain ⟨index, converted, raised⟩ := computed
  exact ⟨index, (ofNatChecked_ok_iff.mp converted).2, raised⟩

/-- Before PQ, a deposit credited to a key that a validator has adds the amount to its balance.

The sum of the balances grows by the amount, and the registry stays. -/
theorem applyPendingDeposit_known {deposit : PendingDeposit} {index : Nat} (early : fork < .pq)
    (known : state.validators.data.findIdx? (·.pubkey == deposit.pubkey) = some index)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    balanceSum after = balanceSum state + deposit.amount.toNat ∧
      after.validators = state.validators := by
  simp only [applyPendingDeposit, depositRegistryKey_of_lt_pq early, known, liftAccessor_ok,
    bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  exact ⟨balanceSum_increaseBalance computed, increaseBalance_validators computed⟩

/-- At every fork, a deposit to a key that a validator has keeps the registry.

It adds the amount to the sum of the balances. -/
theorem applyPendingDeposit_known_registry {deposit : PendingDeposit} {index : Nat}
    (known : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey) =
      some index)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    after.validators = state.validators ∧
      balanceSum after = balanceSum state + deposit.amount.toNat := by
  simp only [applyPendingDeposit, known, liftAccessor_ok, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  exact ⟨increaseBalance_validators computed, balanceSum_increaseBalance computed⟩

/-- Before Electra, a deposit to a key that a validator has adds the amount to its balance.

The sum of the balances grows by the amount, and the registry stays. -/
theorem applyDeposit_known {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {signature : BLSSignature} {index : Nat} (before : fork < .pectra)
    (known : state.validators.data.findIdx? (·.pubkey == pubkey) = some index)
    (computed :
      applyDeposit config checks state pubkey withdrawalCredentials amount signature = .ok after) :
    balanceSum after = balanceSum state + amount.toNat ∧ after.validators = state.validators := by
  have notElectra : ¬Fork.pectra ≤ fork := fun le => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le before le)
  simp only [applyDeposit, notElectra, ↓reduceDIte] at computed
  exact applyPendingDeposit_known (deposit := ⟨pubkey, withdrawalCredentials, amount, signature,
    GENESIS_SLOT⟩) (Nat.lt_trans before (by decide)) known computed

/-- A set or an append adds one entry exactly when the index is the size of the list. -/
theorem setOrAppendList_size {switch : Base.Fork} {α : Type} {limit : Nat}
    {progressive : Option Nat} {list list' : ForkList switch fork α limit progressive}
    {index : UInt64} {value : α}
    (computed : setOrAppendList list index value = .ok list') :
    list'.data.size = if index.toNat = list.data.size then list.data.size + 1
      else list.data.size := by
  unfold setOrAppendList at computed
  split at computed
  · rename_i atEnd
    unfold appendWithinLimit at computed
    split at computed
    · cases computed
      simp [atEnd]
    · cases computed
  · rename_i notEnd
    split at computed
    · cases computed
      simp [notEnd]
    · cases computed

/-- A set or an append puts the value at the index, and keeps every other entry. -/
theorem setOrAppendList_getElem? {switch : Base.Fork} {α : Type} {limit : Nat}
    {progressive : Option Nat} {list list' : ForkList switch fork α limit progressive}
    {index : UInt64} {value : α}
    (computed : setOrAppendList list index value = .ok list') (i : Nat) :
    list'.data[i]? = if i = index.toNat then some value else list.data[i]? := by
  unfold setOrAppendList at computed
  split at computed
  · rename_i atEnd
    unfold appendWithinLimit at computed
    split at computed
    · cases computed
      simp only [Array.getElem?_push, atEnd]
    · cases computed
  · split at computed
    · cases computed
      simp only [Array.getElem?_set, eq_comm]
    · cases computed

/-- A list with the value at the index and every other entry kept is what a set or append gives.

Such a list has no gap, so the index is at most the size of the list before the write. -/
theorem setOrAppendList_eq_ok_of_getElem? {switch : Base.Fork} {α : Type} {limit : Nat}
    {progressive : Option Nat} {list list' : ForkList switch fork α limit progressive}
    {index : UInt64} {value : α}
    (written : ∀ i, list'.data[i]? = if i = index.toNat then some value else list.data[i]?) :
    setOrAppendList list index value = .ok list' := by
  obtain ⟨data, bound⟩ := list'
  -- The new list holds the value at the index, so the index is below its size.
  have atIndex := written index.toNat
  rw [ite_eq_left rfl] at atIndex
  have below := (Array.getElem?_eq_some_iff.mp atIndex).1
  unfold setOrAppendList
  by_cases atEnd : index.toNat = list.data.size
  · -- At the size of the list, the new list is the list with the value pushed.
    have pushed : data = list.data.push value :=
      Array.ext_getElem? fun i => by rw [written, Array.getElem?_push, atEnd]
    subst pushed
    rw [Array.size_push] at bound
    rw [ite_eq_left atEnd, appendWithinLimit, dite_eq_left bound]
  · by_cases inside : index.toNat < list.data.size
    · -- Below the size, the new list is the list with the entry at the index replaced.
      have replaced : data = list.data.set index.toNat value inside :=
        Array.ext_getElem? fun i => by
          rw [written, Array.getElem?_set]
          by_cases same : i = index.toNat
          · simp [same]
          · simp [same, Ne.symm same]
      subst replaced
      simp only [atEnd, ↓reduceIte, inside, ↓reduceDIte]
    · -- Past the size, the old list has no entry at its size, but the new list has one.
      have missing := written list.data.size
      rw [ite_eq_right (Ne.symm atEnd), Array.getElem?_eq_none (Nat.le_refl _)] at missing
      exact absurd (Array.getElem?_eq_none_iff.mp missing) (by omega)

/-- A set or an append on a rooted list adds one entry exactly when the index is its size. -/
theorem setOrAppendRooted_size {switch : Base.Fork} {α : Type} {codec : SszType α}
    {limit : Nat}
    {progressive : Option Nat} {list list' : RootedForkList switch fork α limit progressive}
    {index : UInt64} {value : α}
    (computed : setOrAppendRooted list index value = .ok list') :
    list'.data.size = if index.toNat = list.data.size then list.data.size + 1
      else list.data.size := by
  unfold setOrAppendRooted at computed
  split at computed
  · rename_i atEnd
    split at computed
    · cases computed
      simp [atEnd]
    · cases computed
  · rename_i notEnd
    split at computed
    · cases computed
      simp [notEnd]
    · cases computed

/-- A set or an append on a rooted list has the outcome of the plain one, on the elements. -/
theorem setOrAppendRooted_toForkList {switch : Base.Fork} {α : Type} {codec : SszType α}
    {limit : Nat}
    {progressive : Option Nat} (list : RootedForkList switch fork α limit progressive)
    (index : UInt64) (value : α) :
    RootedForkList.toForkList <$> setOrAppendRooted list index value
      = setOrAppendList list.toForkList index value := by
  unfold setOrAppendRooted setOrAppendList appendWithinLimit
  by_cases atEnd : index.toNat = list.data.size
  · have atEnd' : index.toNat = list.toForkList.data.size := atEnd
    by_cases fits : withinBound (forkLimit switch fork limit progressive) (list.data.size + 1)
    · have fits' : withinBound (forkLimit switch fork limit progressive)
          (list.toForkList.data.size + 1) := fits
      rw [ite_eq_left atEnd, ite_eq_left atEnd', dite_eq_left fits, dite_eq_left fits']
      rfl
    · have fits' : ¬withinBound (forkLimit switch fork limit progressive)
          (list.toForkList.data.size + 1) := fits
      rw [ite_eq_left atEnd, ite_eq_left atEnd', dite_eq_right fits, dite_eq_right fits']
      rfl
  · by_cases inside : index.toNat < list.data.size
    · simp [atEnd, inside, RootedForkList.toForkList, Functor.map, Except.map]
    · simp [atEnd, inside, RootedForkList.toForkList, Functor.map, Except.map]

/-- A set or an append on a rooted list puts the value at the index, and keeps the rest. -/
theorem setOrAppendRooted_getElem? {switch : Base.Fork} {α : Type} {codec : SszType α}
    {limit : Nat}
    {progressive : Option Nat} {list list' : RootedForkList switch fork α limit progressive}
    {index : UInt64} {value : α}
    (computed : setOrAppendRooted list index value = .ok list') (i : Nat) :
    list'.data[i]? = if i = index.toNat then some value else list.data[i]? := by
  have plain := setOrAppendRooted_toForkList list index value
  rw [computed] at plain
  exact setOrAppendList_getElem? plain.symm i

/-- The validator that a deposit creates when the increment is not zero.

At a zero increment the deposit fails, where this validator has an effective balance of 0. -/
def validatorOfDeposit (preset : Preset) (fork : Fork) (pubkey : BLSPubkey)
    (withdrawalCredentials : Bytes32) (amount : Gwei) (extras : DepositExtras := .none) :
    Validator :=
  validatorOfRounded preset fork pubkey withdrawalCredentials
    (amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT) extras

/-- A validator from a deposit has an effective balance at most the amount of the deposit. -/
theorem validatorOfDeposit_effectiveBalance_le {extras : DepositExtras} (pubkey : BLSPubkey)
    (credentials : Bytes32) (amount : Gwei) :
    (validatorOfDeposit preset fork pubkey credentials amount extras).effectiveBalance ≤ amount :=
  UInt64.le_trans Std.min_le_left (UInt64.sub_le (Base.Uint64.mod_le _ _))

/-- A validator from a deposit has an effective balance at most its largest one.

Its largest one reads only its credentials, which it shares with the record it starts from. -/
theorem validatorOfDeposit_effectiveBalance_le_maxEffectiveBalanceAtFork {extras : DepositExtras}
    (pubkey : BLSPubkey) (credentials : Bytes32) (amount : Gwei) :
    (validatorOfDeposit preset fork pubkey credentials amount extras).effectiveBalance ≤
      maxEffectiveBalanceAtFork preset fork
        (validatorOfDeposit preset fork pubkey credentials amount extras) := by
  simp only [validatorOfDeposit, validatorOfRounded, maxEffectiveBalanceAtFork,
    getMaxEffectiveBalance, hasCompoundingWithdrawalCredential]
  exact Std.min_le_right

/-- A deposit creates its validator exactly when the increment is not zero. -/
theorem getValidatorFromDeposit_ok_iff {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {extras : DepositExtras} {validator : Validator} :
    getValidatorFromDeposit preset fork pubkey withdrawalCredentials amount extras =
        .ok validator ↔
      preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 ∧
        validatorOfDeposit preset fork pubkey withdrawalCredentials amount extras = validator := by
  simp only [getValidatorFromDeposit, validatorOfDeposit, bind_ok_iff, roundToIncrement_ok_iff,
    pure, Except.pure, Except.ok.injEq, and_assoc, exists_eq_left', exists_and_left]

/-- A deposit fails to create its validator exactly when the increment is zero.

Its only error is division by zero. -/
theorem getValidatorFromDeposit_error_iff {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {extras : DepositExtras} {fault : ArithError} :
    getValidatorFromDeposit preset fork pubkey withdrawalCredentials amount extras =
        .error fault ↔
      fault = .divisionByZero ∧ preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  simp only [getValidatorFromDeposit, bind_eq_error_iff, roundToIncrement_error_iff, pure,
    Except.pure, reduceCtorEq, and_false, exists_false, or_false]

/-- The index of a new validator is the size of the registry, which must be below `2^64`. -/
theorem getIndexForNewValidator_ok_iff {index : ValidatorIndex} :
    getIndexForNewValidator state = .ok index ↔
      state.validators.data.size < 2 ^ 64 ∧ index.toNat = state.validators.data.size := by
  rw [getIndexForNewValidator, liftArith, mapError_ok_iff, ofNatChecked_ok_iff]

/-- The index of a new validator, and each list that it writes with the fact of the write.

The validator joins the end of the registry, and its balance goes at one position.

From Altair its flags and its score are zero. -/
structure AddValidatorRun (state : BeaconState preset fork) (pubkey : BLSPubkey)
    (withdrawalCredentials : Bytes32) (amount : Gwei) (extras : DepositExtras) where
  /-- The index of the new validator, which the step computes from Altair.

  Before Altair the step computes no index, and the balance may sit at another position. -/
  index : ValidatorIndex
  /-- The index is the size of the registry before the deposit. -/
  indexOk : index.toNat = state.validators.data.size
  /-- The registry after the deposit. -/
  validators : Validators preset fork
  /-- The validator that the deposit gives joins the end of the registry. -/
  validatorsOk : validators.data = state.validators.data.push
    (validatorOfDeposit preset fork pubkey withdrawalCredentials amount extras)
  /-- The position of the new balance. -/
  position : Nat
  /-- From Altair, the position is the size of the registry before the deposit. -/
  positionOk : .altair ≤ fork → position = state.validators.data.size
  /-- Before Altair, the position is the size of the balances before the deposit. -/
  positionBefore : fork < .altair → position = state.balances.data.size
  /-- The balances after the deposit. -/
  balances : Balances preset fork
  /-- The amount goes at the position, and every other balance stays. -/
  balancesOk : ∀ i : Nat,
    balances.data[i]? = if i = position then some amount else state.balances.data[i]?
  /-- From Altair, the participation flags of the previous epoch after the deposit. -/
  previous : Since .altair fork (EpochParticipation preset fork)
  /-- From Altair, the new validator has no flag in the previous epoch, and each other entry stays.
  -/
  previousOk : ∀ altair : .altair ≤ fork, ∀ i : Nat,
    (previous altair).data[i]? = if i = state.validators.data.size then some 0
      else (state.previousEpochParticipation altair).data[i]?
  /-- From Altair, the participation flags of the current epoch after the deposit. -/
  current : Since .altair fork (EpochParticipation preset fork)
  /-- From Altair, the new validator has no flag in the current epoch, and each other entry stays.
  -/
  currentOk : ∀ altair : .altair ≤ fork, ∀ i : Nat,
    (current altair).data[i]? = if i = state.validators.data.size then some 0
      else (state.currentEpochParticipation altair).data[i]?
  /-- From Altair, the inactivity scores after the deposit. -/
  scores : Since .altair fork (InactivityScores preset fork)
  /-- From Altair, the new validator has a score of 0, and every other score stays. -/
  scoresOk : ∀ altair : .altair ≤ fork, ∀ i : Nat,
    (scores altair).data[i]? = if i = state.validators.data.size then some 0
      else (state.inactivityScores altair).data[i]?
  /-- The increment that the effective balance is rounded down to is not zero. -/
  increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0

/-- The state after the deposit: the state before it, with the five lists of the run. -/
abbrev AddValidatorRun.result {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {extras : DepositExtras}
    (run : AddValidatorRun state pubkey withdrawalCredentials amount extras) :
    BeaconState preset fork :=
  { state with
    validators := run.validators, balances := run.balances
    -- The flags of both epochs and the scores, which hold a value from Altair.
    previousEpochParticipation := run.previous
    currentEpochParticipation := run.current
    inactivityScores := run.scores }

/-- The new balance goes at the end of the registry or at the end of the balances. -/
theorem AddValidatorRun.position_cases {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {extras : DepositExtras}
    (run : AddValidatorRun state pubkey withdrawalCredentials amount extras) :
    run.position = state.validators.data.size ∨ run.position = state.balances.data.size := by
  by_cases altair : .altair ≤ fork
  · exact .inl (run.positionOk altair)
  · exact .inr (run.positionBefore (Nat.lt_of_not_le altair))

/-- With one balance for each validator, the new balance goes at the end of the registry. -/
theorem AddValidatorRun.position_eq_size {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {extras : DepositExtras}
    (run : AddValidatorRun state pubkey withdrawalCredentials amount extras)
    (holds : BalancesMatch state) : run.position = state.validators.data.size := by
  rcases run.position_cases with position | position
  · exact position
  · rw [position, holds]

/-- With the position at the size of the balances, the amount is pushed onto the balances. -/
theorem AddValidatorRun.balances_eq_push {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {extras : DepositExtras}
    (run : AddValidatorRun state pubkey withdrawalCredentials amount extras)
    (atEnd : run.position = state.balances.data.size) :
    run.balances.data = state.balances.data.push amount :=
  Array.ext_getElem? fun i => by rw [run.balancesOk, Array.getElem?_push, atEnd]

/-- A new validator gives a run whose result is the state it returns. -/
theorem addValidatorToRegistry_ok {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {extras : DepositExtras}
    (computed :
      addValidatorToRegistry state pubkey withdrawalCredentials amount extras = .ok after) :
    ∃ run : AddValidatorRun state pubkey withdrawalCredentials amount extras,
      after = run.result := by
  unfold addValidatorToRegistry at computed
  split at computed
  · rename_i altair
    simp only [addValidatorToRegistryAltair, liftAccessor_ok, liftArith, mapError_ok_iff,
      bind_ok_iff, getValidatorFromDeposit_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨index, indexOk, _, ⟨increment, rfl⟩, validators, validatorsOk, balances, balancesOk,
      previous, previousOk, current, currentOk, scores, scoresOk, rfl⟩ := computed
    -- The index of the new validator is the size of the registry.
    have atEnd := (getIndexForNewValidator_ok_iff.mp indexOk).2
    -- Each list after the deposit is the one that its set or append gives, at that index.
    refine ⟨⟨index, atEnd, validators, ?_, index.toNat, fun _ => atEnd,
      fun early => absurd altair (Nat.not_le_of_lt early), balances,
      setOrAppendList_getElem? balancesOk, fun _ => previous, fun _ i => ?_, fun _ => current,
      fun _ i => ?_, fun _ => scores, fun _ i => ?_, increment⟩, rfl⟩
    · simp only [setOrAppendRooted, atEnd, ↓reduceIte] at validatorsOk
      split at validatorsOk
      · cases validatorsOk
        rfl
      · cases validatorsOk
    · rw [setOrAppendList_getElem? previousOk, atEnd]
    · rw [setOrAppendList_getElem? currentOk, atEnd]
    · rw [setOrAppendList_getElem? scoresOk, atEnd]
  · rename_i notAltair
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff, bind_ok_iff,
      getValidatorFromDeposit_ok_iff] at computed
    obtain ⟨_, ⟨increment, rfl⟩, computed⟩ := computed
    split at computed
    · rename_i fits
      cases computed
      -- The registry is below its limit, so its size fits a validator index.
      have small : state.validators.data.size < 2 ^ 64 :=
        Nat.lt_trans fits.1 preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
      -- Before Altair the validator and the balance are pushed, and the lists of Altair stay.
      exact ⟨⟨state.validators.data.size.toUInt64, by simpa using small, _, rfl,
        state.balances.data.size, fun altair => absurd altair notAltair, fun _ => rfl, _,
        fun _ => Array.getElem?_push, state.previousEpochParticipation,
        fun altair => absurd altair notAltair, state.currentEpochParticipation,
        fun altair => absurd altair notAltair, state.inactivityScores,
        fun altair => absurd altair notAltair, increment⟩, rfl⟩
    · cases computed

/-- Given a run, a new validator succeeds and returns the result of the run. -/
theorem addValidatorToRegistry_eq_result {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {extras : DepositExtras}
    (run : AddValidatorRun state pubkey withdrawalCredentials amount extras) :
    addValidatorToRegistry state pubkey withdrawalCredentials amount extras = .ok run.result := by
  obtain ⟨index, indexOk, validators, validatorsOk, position, positionOk, positionBefore,
    balances, balancesOk, previous, previousOk, current, currentOk, scores, scoresOk,
    increment⟩ := run
  -- The increment is not zero, so the deposit creates its validator.
  have created : getValidatorFromDeposit preset fork pubkey withdrawalCredentials amount extras =
      .ok (validatorOfDeposit preset fork pubkey withdrawalCredentials amount extras) :=
    getValidatorFromDeposit_ok_iff.mpr ⟨increment, rfl⟩
  -- The registry after the deposit has one more validator, within its limit.
  have room := validators.bound
  rw [validatorsOk, Array.size_push] at room
  unfold addValidatorToRegistry
  split
  · rename_i altair
    -- From Altair the step computes the index of the run, the size of the registry.
    have indexStep : getIndexForNewValidator state = .ok index :=
      getIndexForNewValidator_ok_iff.mpr ⟨indexOk ▸ index.toNat_lt, indexOk⟩
    -- The validator joins the end of the registry, which has room for it.
    have validatorsStep : setOrAppendRooted state.validators index
        (validatorOfDeposit preset fork pubkey withdrawalCredentials amount extras) =
          .ok validators := by
      simp only [setOrAppendRooted, indexOk, ↓reduceIte, dite_eq_left room]
      exact congrArg Except.ok (RootedForkList.ext (by simp [validatorsOk]))
    -- Each other list of the run is what its set or append gives at the index.
    have balancesStep : setOrAppendList state.balances index amount = .ok balances :=
      setOrAppendList_eq_ok_of_getElem? fun i => by rw [balancesOk, positionOk altair, indexOk]
    have previousStep : setOrAppendList (state.previousEpochParticipation altair) index 0 =
        .ok (previous altair) :=
      setOrAppendList_eq_ok_of_getElem? fun i => by rw [previousOk altair, indexOk]
    have currentStep : setOrAppendList (state.currentEpochParticipation altair) index 0 =
        .ok (current altair) :=
      setOrAppendList_eq_ok_of_getElem? fun i => by rw [currentOk altair, indexOk]
    have scoresStep : setOrAppendList (state.inactivityScores altair) index 0 =
        .ok (scores altair) :=
      setOrAppendList_eq_ok_of_getElem? fun i => by rw [scoresOk altair, indexOk]
    -- Each step gives the value of the run, so the steps return its result.
    simp only [addValidatorToRegistryAltair, indexStep, created, validatorsStep, balancesStep,
      previousStep, currentStep, scoresStep, liftAccessor, liftArith, bind, Except.bind, pure,
      Except.pure, Except.mapError]
  · rename_i notAltair
    have early := Nat.lt_of_not_le notAltair
    -- The balances after the deposit are those before, with the amount pushed.
    have pushed : balances.data = state.balances.data.push amount :=
      Array.ext_getElem? fun i => by rw [balancesOk, positionBefore early, Array.getElem?_push]
    -- Before Altair both lists are below the registry limit, since each fits it after the push.
    have fits : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
        state.balances.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat := by
      have validatorsBelow := validators.size_le (Nat.lt_trans early (by decide))
      have balancesBelow := balances.size_le (Nat.lt_trans early (by decide))
      rw [validatorsOk, Array.size_push] at validatorsBelow
      rw [pushed, Array.size_push] at balancesBelow
      omega
    simp only [created, liftArith, liftAccessor, Except.mapError, ok_bind]
    rw [dite_eq_left fits]
    obtain ⟨data, bound⟩ := balances
    subst pushed
    -- Before Altair the three lists of Altair hold no value, so the run holds those of the state.
    have previousKept : previous = state.previousEpochParticipation :=
      funext fun altair => absurd altair notAltair
    have currentKept : current = state.currentEpochParticipation :=
      funext fun altair => absurd altair notAltair
    have scoresKept : scores = state.inactivityScores :=
      funext fun altair => absurd altair notAltair
    subst previousKept currentKept scoresKept
    exact congrArg Except.ok (by congr 1; exact RootedForkList.ext (by simp [validatorsOk]))

/-- From Altair, a new validator keeps the deposit data and the next deposit index. -/
theorem addValidatorToRegistryAltair_eth1 {altair : .altair ≤ fork} {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed :
      addValidatorToRegistryAltair state altair pubkey withdrawalCredentials amount extras =
        .ok after) :
    after.eth1DepositIndex = state.eth1DepositIndex ∧ after.eth1Data = state.eth1Data := by
  -- From Altair the new-validator step is the Altair step, so its run applies.
  have lifted :
      addValidatorToRegistry state pubkey withdrawalCredentials amount extras = .ok after :=
    (dite_eq_left altair).trans computed
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok lifted
  exact ⟨rfl, rfl⟩

/-- A new validator keeps one balance for each validator. -/
theorem balancesMatch_addValidatorToRegistry {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras = .ok after)
    (holds : BalancesMatch state) : BalancesMatch after := by
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok computed
  -- The new balance goes at the size of the registry, which is the size of the balances.
  have pushed := run.balances_eq_push ((run.position_eq_size holds).trans holds.symm)
  unfold BalancesMatch at holds ⊢
  -- The registry and the balances each gain one entry.
  rw [pushed, run.validatorsOk, Array.size_push, Array.size_push, holds]

/-- Setting or appending an entry of a list never fails on arithmetic. -/
private theorem setOrAppendList_ne_arith {switch : Fork} {α : Type} {limit : Nat}
    {progressive : Option Nat} {list : ForkList switch fork α limit progressive}
    {index : UInt64} {value : α} {fault : ArithError} :
    setOrAppendList list index value ≠ .error (.arith fault) := by
  unfold setOrAppendList appendWithinLimit
  split
  · split <;> simp
  · split <;> simp

/-- Setting or appending an entry of a rooted list never fails on arithmetic. -/
private theorem setOrAppendRooted_ne_arith {switch : Fork} {α : Type} [SszType α] {limit : Nat}
    {progressive : Option Nat} {list : RootedForkList switch fork α limit progressive}
    {index : UInt64} {value : α} {fault : ArithError} :
    setOrAppendRooted list index value ≠ .error (.arith fault) := fun failed =>
  setOrAppendList_ne_arith ((setOrAppendRooted_toForkList list index value).symm.trans
    (map_eq_error_iff.mpr failed))

/-- Adding a validator divides by zero exactly on a zero increment that it reaches.

From Altair its index comes first, which overflows for a registry of `2^64` validators or more. -/
theorem addValidatorToRegistry_eq_divisionByZero_iff {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {extras : DepositExtras} :
    addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
        .error (.accessor (.arith .divisionByZero)) ↔
      preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
        (.altair ≤ fork → state.validators.data.size < 2 ^ 64) := by
  unfold addValidatorToRegistry
  split
  · rename_i altair
    simp only [addValidatorToRegistryAltair, liftAccessor, mapError_eq_error_iff,
      TransitionError.accessor.injEq, exists_eq_right, bind_eq_error_iff, liftArith,
      mapError_ok_iff, setOrAppendRooted_ne_arith, setOrAppendList_ne_arith, pure, Except.pure,
      reduceCtorEq, and_false, exists_false, or_false, AccessorError.arith.injEq,
      getValidatorFromDeposit_error_iff, true_and, getIndexForNewValidator, altair,
      forall_const]
    constructor
    · rintro (overflow | ⟨index, indexOk, zero⟩)
      · exact absurd (ofNatChecked_error_iff.mp overflow).1 (by simp)
      · exact ⟨zero, (ofNatChecked_ok_iff.mp indexOk).1⟩
    · rintro ⟨zero, small⟩
      exact .inr ⟨_, ofNatChecked_of_lt small, zero⟩
  · rename_i early
    simp only [liftAccessor, liftArith, bind_eq_error_iff, mapError_eq_error_iff,
      getValidatorFromDeposit_error_iff, early, false_implies, and_true]
    constructor
    · rintro (⟨_, ⟨_, ⟨-, zero⟩, -⟩, -⟩ | ⟨_, -, failed⟩)
      · exact zero
      · split at failed <;> simp at failed
    · exact fun zero => .inl ⟨_, ⟨_, ⟨rfl, zero⟩, rfl⟩, rfl⟩

/-- From Altair, a new validator keeps one balance for each validator. -/
theorem balancesMatch_addValidatorToRegistryAltair {altair : .altair ≤ fork} {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed :
      addValidatorToRegistryAltair state altair pubkey withdrawalCredentials amount extras =
        .ok after)
    (holds : BalancesMatch state) : BalancesMatch after :=
  -- From Altair the new-validator step is the Altair step.
  balancesMatch_addValidatorToRegistry ((dite_eq_left altair).trans computed) holds

/-- A new validator joins the end of the registry. -/
theorem addValidatorToRegistry_validators_eq_push {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    after.validators.data = state.validators.data.push
      (validatorOfDeposit preset fork pubkey withdrawalCredentials amount extras) := by
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok computed
  exact run.validatorsOk

/-- A new validator keeps the queue of pending deposits. -/
theorem addValidatorToRegistry_pendingDeposits {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    after.pendingDeposits = state.pendingDeposits := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  rfl

/-- Adding a validator keeps the slot. -/
theorem addValidatorToRegistry_slot {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    after.slot = state.slot := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  rfl

/-- A new validator joins a registry of fewer than `2^64` validators.

So its position fits a validator index. -/
theorem addValidatorToRegistry_size_lt {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    state.validators.data.size < 2 ^ 64 := by
  obtain ⟨run, -⟩ := addValidatorToRegistry_ok computed
  -- The size of the registry is the index of the new validator, a 64-bit number.
  exact run.indexOk ▸ run.index.toNat_lt

/-- A new validator joins the end of the registry, and its balance joins the end of the balances.

That needs one balance for each validator. -/
theorem addValidatorToRegistry_push {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras = .ok after)
    (holds : BalancesMatch state) :
    after.validators.data = state.validators.data.push
        (validatorOfDeposit preset fork pubkey withdrawalCredentials amount extras) ∧
      after.balances.data = state.balances.data.push amount := by
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok computed
  -- The balance goes at the size of the registry, which is the size of the balances.
  exact ⟨run.validatorsOk, run.balances_eq_push ((run.position_eq_size holds).trans holds.symm)⟩

/-- A new validator raises the sum of the balances by at most its amount. -/
theorem balanceSum_addValidatorToRegistry_le {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    balanceSum after ≤ balanceSum state + amount.toNat := by
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok computed
  -- The sum after is the sum of the balances of the run.
  show (run.balances.data.toList.map (·.toNat)).sum ≤
    (state.balances.data.toList.map (·.toNat)).sum + amount.toNat
  by_cases inside : run.position < state.balances.data.size
  · -- Below the size of the balances, the amount replaces the balance at the position.
    have replaced : run.balances.data = state.balances.data.set run.position amount inside :=
      Array.ext_getElem? fun i => by
        rw [run.balancesOk, Array.getElem?_set]
        by_cases same : i = run.position
        · simp [same]
        · simp [same, Ne.symm same]
    simp only [replaced, Array.toList_set, List.map_set]
    -- Overwriting one balance raises the sum by at most the amount.
    have := sum_set_add (l := state.balances.data.toList.map (·.toNat))
      (i := run.position) (by simpa using inside) amount.toNat
    omega
  · have atEnd : run.position = state.balances.data.size := by
      refine Nat.le_antisymm (Nat.le_of_not_lt fun past => ?_) (Nat.le_of_not_lt inside)
      -- The balances after hold the amount at the position, so the position is below their size.
      have held := run.balancesOk run.position
      rw [ite_eq_left rfl] at held
      have below := (Array.getElem?_eq_some_iff.mp held).1
      -- The balances before have no entry at their size, so neither do the balances after.
      have missing := run.balancesOk state.balances.data.size
      rw [ite_eq_right (Nat.ne_of_lt past), Array.getElem?_eq_none (Nat.le_refl _)] at missing
      have := Array.getElem?_eq_none_iff.mp missing
      omega
    -- At the size of the balances the amount is pushed, so the sum grows by the amount.
    simp [run.balances_eq_push atEnd]

/-- A new validator keeps the deposit data and the next deposit index. -/
theorem addValidatorToRegistry_eth1 {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras =
      .ok after) :
    after.eth1DepositIndex = state.eth1DepositIndex ∧ after.eth1Data = state.eth1Data := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  exact ⟨rfl, rfl⟩

/-- Before Altair, a deposit to a new key with a valid signature adds a validator and its balance.
-/
theorem applyDeposit_new_valid {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    -- The amount and the signature of the deposit.
    {amount : Gwei} {signature : BLSSignature}
    -- The fork is before Altair.
    (before : fork < .altair)
    -- No validator has the public key.
    (new : state.validators.data.findIdx? (·.pubkey == pubkey) = none)
    -- The signature of the deposit is valid.
    (valid : isValidDepositSignature config checks pubkey withdrawalCredentials amount signature =
      .ok true)
    -- The deposit takes `state` to `after`.
    (computed :
      applyDeposit config checks state pubkey withdrawalCredentials amount signature = .ok after) :
    -- The registry gets the validator of the deposit at its end.
    after.validators.data = state.validators.data.push
        (validatorOfDeposit preset fork pubkey withdrawalCredentials amount) ∧
      -- The balances get the amount at their end.
      after.balances.data = state.balances.data.push amount := by
  have notElectra : ¬Fork.pectra ≤ fork := fun le =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_trans before (by decide)) le)
  have notHeze : ¬Fork.hegota ≤ fork := fun le =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_trans before (by decide)) le)
  have early : fork < .pq := Nat.lt_trans before (by decide)
  simp only [applyDeposit, notElectra, ↓reduceDIte, applyPendingDeposit,
    depositRegistryKey_of_lt_pq early, new, depositSignatureAccepted_of_lt_pq early, valid,
    checkDepositExtras_of_lt_pq early, depositExtras_of_lt_pq early, bind, Except.bind,
    ↓reduceIte, notHeze, false_and] at computed
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok computed
  -- Before Altair the new balance goes at the size of the balances.
  exact ⟨run.validatorsOk, run.balances_eq_push (run.positionBefore before)⟩

/-- Before Electra, a deposit to a new key with an invalid signature changes nothing. -/
theorem applyDeposit_new_invalid {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {signature : BLSSignature} (before : fork < .pectra)
    (new : state.validators.data.findIdx? (·.pubkey == pubkey) = none)
    (invalid : isValidDepositSignature config checks pubkey withdrawalCredentials amount signature =
      .ok false) :
    applyDeposit config checks state pubkey withdrawalCredentials amount signature = .ok state := by
  have notElectra : ¬Fork.pectra ≤ fork := fun le => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le before le)
  have early : fork < .pq := Nat.lt_trans before (by decide)
  simp [applyDeposit, applyPendingDeposit, notElectra, depositRegistryKey_of_lt_pq early, new,
    depositSignatureAccepted_of_lt_pq early, invalid, bind, Except.bind, pure, Except.pure]

/-- A new validator is the only change to the registry.

Each validator after is the validator at the same index before, or the validator of the deposit.
-/
theorem addValidatorToRegistry_validator {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei}
    {extras : DepositExtras}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount extras = .ok after)
    {i : Nat} {validator : Validator} (found : after.validators.data[i]? = some validator) :
    state.validators.data[i]? = some validator ∨
      validator = validatorOfDeposit preset fork pubkey withdrawalCredentials amount extras := by
  obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok computed
  rw [show _ = _ from run.validatorsOk, Array.getElem?_push] at found
  split at found
  · exact .inr (Option.some.inj found).symm
  · exact .inl found

/-- A pending deposit changes nothing, raises a balance, or adds a fresh key. -/
theorem applyPendingDeposit_cases {deposit : PendingDeposit}
    -- The pending deposit takes `state` to `after`.
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    -- The first case covers a new key with an invalid signature or, from Heze, BLS credentials.
    after = state ∨
    -- The second case is a deposit to a known key.
    (∃ index : ValidatorIndex, increaseBalance state index deposit.amount = .ok after) ∨
    -- No other validator has its key in the form of the registry, and the deposit is accepted.
    ((depositRegistryKey fork deposit.pubkey ∉ validatorKeys state ∧
        depositSignatureAccepted config checks fork deposit = .ok true) ∧
      -- The deposit check accepts the deposit.
      addValidatorToRegistry state deposit.pubkey deposit.withdrawalCredentials deposit.amount
        (depositExtras config state deposit) = .ok after) := by
  unfold applyPendingDeposit at computed
  split at computed
  · rename_i absent
    split at computed
    · cases computed
      exact .inl rfl
    simp only [bind_ok_iff] at computed
    obtain ⟨verdict, accepted, computed⟩ := computed
    split at computed
    · rename_i valid
      obtain ⟨_, _, added⟩ := bind_ok_iff.mp computed
      refine .inr (.inr ⟨⟨?_, by rw [accepted, valid]⟩, added⟩)
      simp only [Array.findIdx?_eq_none_iff, beq_eq_false_iff_ne] at absent
      simpa [validatorKeys, List.mem_map] using absent
    · cases computed
      exact .inl rfl
  · simp only [liftAccessor_ok, bind_ok_iff, liftArith, mapError_ok_iff] at computed
    obtain ⟨index, _, computed⟩ := computed
    exact .inr (.inl ⟨index, computed⟩)

/-- A credited deposit keeps one balance for each validator, and the deposit data. -/
theorem applyPendingDeposit_kept {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    (BalancesMatch state → BalancesMatch after) ∧
      after.eth1DepositIndex = state.eth1DepositIndex ∧ after.eth1Data = state.eth1Data := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact ⟨id, rfl, rfl⟩
  · refine ⟨balancesMatch_of_sameSizes (sameSizes_increaseBalance raised), ?_⟩
    obtain ⟨_, set⟩ := increaseBalance_ok raised
    obtain ⟨_, rfl⟩ := setBalance_ok set
    exact ⟨rfl, rfl⟩
  · exact ⟨balancesMatch_addValidatorToRegistry added, addValidatorToRegistry_eth1 added⟩

/-- From Heze, a deposit to a new key with BLS withdrawal credentials changes nothing. -/
theorem applyPendingDeposit_of_blsCredentials {deposit : PendingDeposit} (heze : .hegota ≤ fork)
    (new : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey) =
      none)
    (bls : deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) :
    applyPendingDeposit config checks state deposit = .ok state := by
  simp only [applyPendingDeposit, new, heze, bls, and_self, ↓reduceIte, pure, Except.pure]

/-- From Heze, a credited deposit creates no validator with BLS withdrawal credentials.

Each validator after with BLS credentials is the validator at the same index before. -/
theorem applyPendingDeposit_blsValidator {deposit : PendingDeposit} (heze : .hegota ≤ fork)
    (computed : applyPendingDeposit config checks state deposit = .ok after) {i : Nat}
    {validator : Validator} (found : after.validators.data[i]? = some validator)
    (bls : validator.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) :
    state.validators.data[i]? = some validator := by
  unfold applyPendingDeposit at computed
  split at computed
  · split at computed
    · cases computed
      exact found
    rename_i notBls
    simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · obtain ⟨_, _, added⟩ := bind_ok_iff.mp computed
      refine (addValidatorToRegistry_validator added found).resolve_right fun same => ?_
      subst same
      exact notBls ⟨heze, bls⟩
    · cases computed
      exact found
  · simp only [liftAccessor_ok, bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    rw [increaseBalance_validators computed] at found
    exact found

/-- A pending deposit is droppable at a state under two conditions.

No validator has its key in the form of the registry.

It is not accepted or, from Heze, it has BLS withdrawal credentials. -/
def DepositDroppable (config : Config) (checks : SignatureChecks) (state : BeaconState preset fork)
    (deposit : PendingDeposit) : Prop :=
  state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey) = none ∧
    (depositSignatureAccepted config checks fork deposit = .ok false ∨
      .hegota ≤ fork ∧ deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0])

/-- A deposit droppable at a state is droppable at an earlier one whose validators all stay. -/
private theorem DepositDroppable.of_kept {earlier : BeaconState preset fork}
    {deposit : PendingDeposit}
    (kept : ∀ validator ∈ earlier.validators.data, validator ∈ state.validators.data)
    (droppable : DepositDroppable config checks state deposit) :
    DepositDroppable config checks earlier deposit := by
  obtain ⟨absent, reason⟩ := droppable
  refine ⟨?_, reason⟩
  have unknown := Array.findIdx?_eq_none_iff.mp absent
  exact Array.findIdx?_eq_none_iff.mpr fun validator member => unknown validator (kept _ member)

/-- Applying a deposit to a new key changes nothing in two cases.

One is a key that is not accepted.

The other is a key that has BLS credentials from Heze. -/
theorem applyPendingDeposit_of_droppable {deposit : PendingDeposit}
    (new : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey) =
      none)
    (reason : depositSignatureAccepted config checks fork deposit = .ok false ∨
      .hegota ≤ fork ∧ deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) :
    applyPendingDeposit config checks state deposit = .ok state := by
  rcases reason with invalid | ⟨heze, bls⟩
  · simp [applyPendingDeposit, new, invalid, bind, Except.bind, pure, Except.pure]
  · exact applyPendingDeposit_of_blsCredentials heze new bls

/-- A deposit adds its amount to the sum of the balances, or it is droppable and changes nothing.

That needs one balance for each validator. -/
theorem balanceSum_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    (holds : BalancesMatch state) :
    balanceSum after = balanceSum state + deposit.amount.toNat ∨
      after = state ∧ DepositDroppable config checks state deposit := by
  unfold applyPendingDeposit at computed
  split at computed
  · rename_i unknown
    split at computed
    · rename_i bls
      cases computed
      exact .inr ⟨rfl, unknown, .inr bls⟩
    simp only [bind_ok_iff] at computed
    obtain ⟨valid, checked, computed⟩ := computed
    split at computed
    · obtain ⟨_, _, added⟩ := bind_ok_iff.mp computed
      have pushed := (addValidatorToRegistry_push added holds).2
      exact .inl (by simp [balanceSum, pushed])
    · rename_i invalid
      simp only [pure, Except.pure, Except.ok.injEq] at computed
      simp only [Bool.not_eq_true] at invalid
      subst invalid
      exact .inr ⟨computed.symm, unknown, .inl checked⟩
  · simp only [liftAccessor_ok, bind_ok_iff, liftArith, mapError_ok_iff] at computed
    obtain ⟨index, _, computed⟩ := computed
    exact .inl (balanceSum_increaseBalance computed)

/-- A deposit raises the sum of the balances by at most its amount. -/
theorem balanceSum_applyPendingDeposit_le {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    balanceSum after ≤ balanceSum state + deposit.amount.toNat := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact Nat.le_add_right _ _
  · exact Nat.le_of_eq (balanceSum_increaseBalance raised)
  · exact balanceSum_addValidatorToRegistry_le added

/-- A valid deposit to a new key adds its validator and its amount at the ends of their lists. -/
theorem applyPendingDeposit_new_valid {deposit : PendingDeposit}
    -- No validator has the public key of the deposit.
    (new : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey) =
      none)
    -- From Heze, the withdrawal credentials are not BLS credentials.
    (notBls : ¬(.hegota ≤ fork ∧ deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]))
    -- The signature of the deposit is valid.
    (valid : depositSignatureAccepted config checks fork deposit = .ok true)
    -- The pending deposit takes `state` to `after`.
    (computed : applyPendingDeposit config checks state deposit = .ok after)
    -- The registry and the balances have one entry for each validator.
    (holds : BalancesMatch state) :
    -- The registry gets the validator of the deposit at its end.
    after.validators.data = state.validators.data.push (validatorOfDeposit preset fork
        deposit.pubkey deposit.withdrawalCredentials deposit.amount
        (depositExtras config state deposit)) ∧
      -- The balances get the amount at their end.
      after.balances.data = state.balances.data.push deposit.amount := by
  simp only [applyPendingDeposit, new, notBls, ↓reduceIte, bind, Except.bind, valid] at computed
  split at computed
  · cases computed
  · exact addValidatorToRegistry_push computed holds

/-- A successful deposit to a key that no validator has changes nothing, or adds a validator. -/
theorem applyPendingDeposit_new_cases {deposit : PendingDeposit}
    -- No validator has the public key of the deposit.
    (new : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey) =
      none)
    -- The pending deposit takes `state` to `after`.
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    -- The state is unchanged.
    after = state ∨
      depositSignatureAccepted config checks fork deposit = .ok true ∧
        -- Or the signature of the deposit is valid.
        addValidatorToRegistry state deposit.pubkey deposit.withdrawalCredentials deposit.amount
          (depositExtras config state deposit) = .ok after := by
  simp only [applyPendingDeposit, new] at computed
  split at computed
  · cases computed
    exact .inl rfl
  simp only [bind_ok_iff] at computed
  obtain ⟨verdict, accepted, computed⟩ := computed
  split at computed
  · rename_i valid
    obtain ⟨_, _, added⟩ := bind_ok_iff.mp computed
    exact .inr ⟨by rw [accepted, valid], added⟩
  · cases computed
    exact .inl rfl

/-- A block deposit changes nothing, queues a pending deposit, or applies at once. -/
theorem applyDeposit_cases {pubkey : BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    -- The signature of the deposit.
    {signature : BLSSignature}
    -- The deposit takes `state` to `after`.
    (computed : applyDeposit config checks state pubkey credentials amount signature = .ok after) :
    -- The state is unchanged.
    after = state ∨
    -- Or, from Electra, the deposit is queued from a state `middle`.
    (∃ electra : .pectra ≤ fork, ∃ middle pending,
      -- The state `middle` is `state`.
      (middle = state ∨
        -- Or the signature is valid.
        isValidDepositSignature config checks pubkey credentials amount signature = .ok true ∧
          -- Then `middle` adds the key to the registry with a balance of zero.
          addValidatorToRegistry state pubkey credentials 0 = .ok middle) ∧
        -- The queue `pending` is that of `middle` with the deposit appended, at the genesis slot.
        pending.data = (middle.pendingDeposits electra).data.push
          { pubkey, withdrawalCredentials := credentials, amount, signature,
            slot := GENESIS_SLOT } ∧
        -- The state `after` is `middle` with the queue `pending`.
        after = { middle with pendingDeposits := fun _ => pending }) ∨
    -- Or the fork is before Electra.
    (fork < .pectra ∧
      -- Then the deposit applies at once as a pending deposit at the genesis slot.
      applyPendingDeposit config checks state
        { pubkey, withdrawalCredentials := credentials, amount, signature, slot := GENESIS_SLOT } =
            .ok after) := by
  unfold applyDeposit at computed
  split at computed
  · rename_i electra
    unfold applyDepositElectra at computed
    split at computed
    · simp only [bind_ok_iff] at computed
      obtain ⟨verdict, accepted, computed⟩ := computed
      split at computed
      · rename_i valid
        simp only [bind_ok_iff, liftAccessor_ok, addPendingDeposit, pure, Except.pure,
          Except.ok.injEq] at computed
        obtain ⟨middle, added, pending, appended, rfl⟩ := computed
        exact .inr (.inl ⟨electra, middle, pending, .inr ⟨by rw [accepted, valid], added⟩,
          appendWithinLimit_data appended, rfl⟩)
      · cases computed
        exact .inl rfl
    · simp only [liftAccessor_ok, addPendingDeposit, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at computed
      obtain ⟨pending, appended, rfl⟩ := computed
      exact .inr (.inl ⟨electra, state, pending, .inl rfl, appendWithinLimit_data appended, rfl⟩)
  · rename_i early
    exact .inr (.inr ⟨Nat.lt_of_not_le early, computed⟩)

/-- A deposit adds at most one entry to the registry, and keeps each validator there. -/
theorem applyPendingDeposit_validators_size_le_and_mem {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    after.validators.data.size ≤ state.validators.data.size + 1 ∧
      ∀ validator ∈ state.validators.data, validator ∈ after.validators.data := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact ⟨Nat.le_succ _, fun _ member => member⟩
  · rw [increaseBalance_validators raised]
    exact ⟨Nat.le_succ _, fun _ member => member⟩
  · rw [addValidatorToRegistry_validators_eq_push added]
    exact ⟨by simp, fun _ member => Array.mem_push.mpr (.inl member)⟩

/-- At every fork, a deposit to a known key changes no balance at another index.

The key is in the form of the registry. -/
theorem applyPendingDeposit_known_others {deposit : PendingDeposit} {index : Nat}
    (known : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey) =
      some index)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    ∀ i, i ≠ index → after.balances.data[i]? = state.balances.data[i]? := by
  simp only [applyPendingDeposit, known, liftAccessor_ok, bind_ok_iff] at computed
  obtain ⟨validatorIndex, indexOk, computed⟩ := computed
  intro i other
  -- The top-up raises the balance at the index of the key only.
  simp only [increaseBalance, bind_ok_iff, liftArith, mapError_ok_iff] at computed
  simp only [liftArith, mapError_ok_iff, ofNatChecked_ok_iff] at indexOk
  obtain ⟨_, same⟩ := indexOk
  obtain ⟨_, _, _, _, set⟩ := computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  simp [BeaconState.putBalance, same, Ne.symm other]

/-- A deposit to a known key raises the balance at the index of that key by its amount.

No other balance changes. -/
theorem applyPendingDeposit_known_balances {deposit : PendingDeposit} {index : Nat}
    (early : fork < .pq)
    (known : state.validators.data.findIdx? (·.pubkey == deposit.pubkey) = some index)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    (∃ balance raised : Gwei, state.balances.data[index]? = some balance ∧
      after.balances.data[index]? = some raised ∧
        raised.toNat = balance.toNat + deposit.amount.toNat) ∧
      ∀ i, i ≠ index → after.balances.data[i]? = state.balances.data[i]? := by
  refine ⟨?_, applyPendingDeposit_known_others (by rwa [depositRegistryKey_of_lt_pq early])
    computed⟩
  simp only [applyPendingDeposit, depositRegistryKey_of_lt_pq early, known, liftAccessor_ok,
    bind_ok_iff] at computed
  obtain ⟨validatorIndex, indexOk, computed⟩ := computed
  simp only [increaseBalance, bind_ok_iff, liftArith,
    mapError_ok_iff, addChecked_ok_iff] at computed
  simp only [liftArith, mapError_ok_iff, ofNatChecked_ok_iff] at indexOk
  obtain ⟨_, same⟩ := indexOk
  obtain ⟨balance, found, raised, ⟨_, summed⟩, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setBalance_ok set
  unfold getBalance at found
  split at found
  · rename_i read
    cases found
    rw [same] at read inside
    refine ⟨_, raised, read, ?_, summed⟩
    simp [BeaconState.putBalance, same, inside]
  · cases found

/-- Applying deposits in order adds the amounts of some of them to the balances. -/
theorem foldlM_applyPendingDeposit_partition :
    -- For any deposits and two states.
    ∀ {deposits : List PendingDeposit} {state after : BeaconState preset fork},
      -- The deposits, applied in order, take `state` to `after`.
      deposits.foldlM (applyPendingDeposit config checks) state = .ok after →
      -- The registry and the balances of `state` have one entry for each validator.
      BalancesMatch state →
      -- The deposits split into those added and those dropped.
      ∃ added dropped : List PendingDeposit,
        -- The two lists together are a permutation of the deposits.
        (added ++ dropped).Perm deposits ∧
          -- Each dropped deposit is droppable at `state`.
          (∀ deposit ∈ dropped, DepositDroppable config checks state deposit) ∧
          -- The sum of the balances rises by the amounts of the added deposits.
          balanceSum after = balanceSum state + pendingAmount added
  | [], _, _, computed, _ => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨[], [], List.Perm.refl _, by simp, by simp [pendingAmount]⟩
  | deposit :: rest, state, after, computed, holds => by
    simp only [List.foldlM_cons, bind, Except.bind] at computed
    split at computed
    · cases computed
    rename_i next applied
    have grown := applyPendingDeposit_validators_size_le_and_mem applied
    obtain ⟨added, dropped, perm, all, sum⟩ :=
      foldlM_applyPendingDeposit_partition computed ((applyPendingDeposit_kept applied).1 holds)
    rcases balanceSum_applyPendingDeposit applied holds with raised | ⟨same, lost⟩
    · have front : pendingAmount (deposit :: added) =
          deposit.amount.toNat + pendingAmount added := by
        simp [pendingAmount]
      -- A key that no validator has after this deposit had none before it.
      exact ⟨deposit :: added, dropped, perm.cons deposit,
        fun _ member => DepositDroppable.of_kept grown.2 (all _ member), by omega⟩
    · subst same
      refine ⟨added, deposit :: dropped, List.perm_middle.trans (perm.cons deposit), ?_, sum⟩
      intro _ member
      rcases List.mem_cons.mp member with rfl | member
      · exact lost
      · exact all _ member

/-- Deposits applied in order raise the sum of the balances by at most their amounts. -/
theorem foldlM_applyPendingDeposit_le {deposits : List PendingDeposit}
    {state after : BeaconState preset fork}
    (computed : deposits.foldlM (applyPendingDeposit config checks) state = .ok after) :
    balanceSum after ≤ balanceSum state + pendingAmount deposits := by
  unfold pendingAmount
  exact foldlM_ok_le_add_sum balanceSum (·.amount.toNat)
    (fun _ _ _ applied => balanceSum_applyPendingDeposit_le applied) computed

/-- From Electra, a deposit keeps one balance for each validator, and the deposit data. -/
theorem applyDepositElectra_kept {electra : .pectra ≤ fork} {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {signature : BLSSignature}
    (computed : applyDepositElectra config checks state electra pubkey withdrawalCredentials amount
      signature = .ok after) :
    (BalancesMatch state → BalancesMatch after) ∧
      after.eth1DepositIndex = state.eth1DepositIndex ∧ after.eth1Data = state.eth1Data := by
  unfold applyDepositElectra at computed
  split at computed
  · simp only [bind, Except.bind] at computed
    split at computed
    · cases computed
    split at computed
    · split at computed
      · cases computed
      rename_i added
      have matched := balancesMatch_addValidatorToRegistry added
      have kept := addValidatorToRegistry_eth1 added
      obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp computed)
      exact ⟨matched, kept⟩
    · cases computed
      exact ⟨id, rfl, rfl⟩
  · obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp computed)
    exact ⟨id, rfl, rfl⟩

/-- A deposit keeps one balance for each validator. -/
theorem balancesMatch_applyDeposit {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {signature : BLSSignature}
    (computed :
      applyDeposit config checks state pubkey withdrawalCredentials amount signature = .ok after)
    (holds : BalancesMatch state) : BalancesMatch after := by
  unfold applyDeposit at computed
  split at computed
  · exact (applyDepositElectra_kept computed).1 holds
  · exact (applyPendingDeposit_kept computed).1 holds

/-- A deposit keeps the deposit data and the next deposit index. -/
theorem applyDeposit_eth1 {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei} {signature : BLSSignature}
    (computed :
      applyDeposit config checks state pubkey withdrawalCredentials amount signature = .ok after) :
    after.eth1DepositIndex = state.eth1DepositIndex ∧ after.eth1Data = state.eth1Data := by
  unfold applyDeposit at computed
  split at computed
  · exact (applyDepositElectra_kept computed).2
  · exact (applyPendingDeposit_kept computed).2

/-- Recording the start of the deposit requests changes no other field of the state. -/
theorem recordDepositRequestsStart_eq {index : UInt64} :
    ∃ start, recordDepositRequestsStart state index =
      { state with depositRequestsStartIndex := start } := by
  unfold recordDepositRequestsStart
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨state.depositRequestsStartIndex, rfl⟩
  · exact ⟨state.depositRequestsStartIndex, rfl⟩

/-- From Fulu, recording the start of the deposit requests keeps the state. -/
theorem recordDepositRequestsStart_of_fusaka (fulu : .fusaka ≤ fork) {index : UInt64} :
    recordDepositRequestsStart state index = state := by
  unfold recordDepositRequestsStart
  rw [dite_eq_right fun electra => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le electra.2 fulu)]

/-- From Fulu, a deposit request only joins the queue, at the current slot. -/
theorem processDepositRequest_of_fusaka {electra : .pectra ≤ fork}
    -- The fork is Fulu or later.
    (fulu : .fusaka ≤ fork) {request : DepositRequest} :
    -- The request adds its deposit, with the slot of the state, to the pending deposits.
    processDepositRequest state electra request =
      liftAccessor (addPendingDeposit state electra
        { pubkey := request.pubkey
          withdrawalCredentials := request.withdrawalCredentials
          amount := request.amount
          signature := request.signature
          slot := state.slot }) := by
  rw [processDepositRequest, recordDepositRequestsStart_of_fusaka fulu]

/-- From Electra: the values of a successful deposit request, each value with its fact.

Before Fulu the request may record the start index, then its deposit joins the pending deposits. -/
structure DepositRequestRun (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    (request : DepositRequest) where
  /-- The start index of the deposit requests after the request, from Electra to Gloas. -/
  depositRequestsStartIndex : During .pectra .hegota fork UInt64
  /-- Before Fulu, an unset start index becomes the index of the request, and a set one stays. -/
  depositRequestsStartIndexBefore : fork < .fusaka → ∀ during,
    depositRequestsStartIndex during =
      if state.depositRequestsStartIndex during = UNSET_DEPOSIT_REQUESTS_START_INDEX then
        request.index
      else state.depositRequestsStartIndex during
  /-- From Fulu, the start index stays. -/
  depositRequestsStartIndexOk : .fusaka ≤ fork →
    depositRequestsStartIndex = state.depositRequestsStartIndex
  /-- The pending deposits after the request. -/
  pending : PendingDeposits preset fork
  /-- The deposit of the request joins the end of the pending deposits, at the current slot. -/
  pendingOk : pending.data = (state.pendingDeposits electra).data.push
      ⟨request.pubkey, request.withdrawalCredentials, request.amount, request.signature,
        state.slot⟩

/-- The state after the deposit request: the state before it, with the two values of the run. -/
abbrev DepositRequestRun.result {electra : .pectra ≤ fork} {request : DepositRequest}
    (run : DepositRequestRun state electra request) : BeaconState preset fork :=
  -- The start index exists from Electra to Gloas, and the pending deposits from Electra.
  { state with
    depositRequestsStartIndex := run.depositRequestsStartIndex
    pendingDeposits := fun _ => run.pending }

/-- From Electra, a deposit request gives a run whose result is the state it returns. -/
theorem processDepositRequest_ok {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    ∃ run : DepositRequestRun state electra request, after = run.result := by
  -- The record writes no field but the start index.
  obtain ⟨start, recorded⟩ :=
    recordDepositRequestsStart_eq (state := state) (index := request.index)
  -- The start index of the run is the one that the record gives.
  have startEq :
      start = (recordDepositRequestsStart state request.index).depositRequestsStartIndex := by
    rw [recorded]
  -- Before Fulu the record runs, and sets the start index only if it was unset.
  have startBefore : fork < .fusaka → ∀ during,
      start during =
        if state.depositRequestsStartIndex during = UNSET_DEPOSIT_REQUESTS_START_INDEX then
          request.index
        else state.depositRequestsStartIndex during := by
    intro before during
    rw [startEq, recordDepositRequestsStart, dite_eq_left ⟨electra, before⟩]
    split <;> rfl
  -- From Fulu the record keeps the state.
  have startOk : .fusaka ≤ fork → start = state.depositRequestsStartIndex := by
    intro fulu
    rw [startEq, recordDepositRequestsStart_of_fusaka fulu]
  -- The step appends the deposit to the recorded state.
  simp only [processDepositRequest, recorded, liftAccessor_ok, addPendingDeposit, bind_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨pending, appended, rfl⟩ := computed
  exact ⟨⟨start, startBefore, startOk, pending, appendWithinLimit_data appended⟩, rfl⟩

/-- Given a run, a deposit request succeeds and returns the result of the run. -/
theorem processDepositRequest_eq_result {electra : .pectra ≤ fork}
    {request : DepositRequest} (run : DepositRequestRun state electra request) :
    processDepositRequest state electra request = .ok run.result := by
  obtain ⟨start, startBefore, startOk, pending, pendingOk⟩ := run
  -- The record gives the start index of the run.
  have recorded : recordDepositRequestsStart state request.index =
      { state with depositRequestsStartIndex := start } := by
    by_cases before : fork < .fusaka
    · rw [recordDepositRequestsStart, dite_eq_left ⟨electra, before⟩]
      split <;> rename_i unset
      · -- An unset start index becomes the index of the request, as in the run.
        congr 1
        funext during
        rw [startBefore before during, ite_eq_left unset]
      · -- A start index already set stays, so the run holds the start index of the state.
        have kept : start = state.depositRequestsStartIndex :=
          funext fun during => by rw [startBefore before during, ite_eq_right unset]
        subst kept
        rfl
    · -- From Fulu the record keeps the state, and the run keeps the start index.
      rw [recordDepositRequestsStart_of_fusaka (Nat.le_of_not_lt before),
        startOk (Nat.le_of_not_lt before)]
  -- The pending deposits of the run hold one more deposit, so the append has room for it.
  have appended : appendWithinLimit (state.pendingDeposits electra) ⟨request.pubkey,
      request.withdrawalCredentials, request.amount, request.signature, state.slot⟩ =
        .ok pending := by
    have fits := pending.bound
    rw [pendingOk, Array.size_push] at fits
    obtain ⟨data, bound⟩ := pending
    subst pendingOk
    -- The append pushes the deposit, which gives the list of the run.
    exact appendWithinLimit_of_fits fits _
  -- The record and the append give the values of the run, so the step returns its result.
  simp only [processDepositRequest, recorded, liftAccessor,
    addPendingDeposit, appended, bind, Except.bind, pure, Except.pure, Except.mapError]

/-- From Electra, a deposit request keeps the registry. -/
theorem validators_processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    after.validators = state.validators := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok computed
  rfl

/-- From Electra, a deposit request keeps the balances. -/
theorem balances_processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    after.balances = state.balances := by
  obtain ⟨_, rfl⟩ := processDepositRequest_ok computed
  rfl

/-- From Fulu, a deposit request keeps the start index of the deposit requests.

From Heze the state holds no start index, so both sides hold nothing. -/
theorem depositRequestsStartIndex_processDepositRequest_of_fusaka {electra : .pectra ≤ fork}
    (fulu : .fusaka ≤ fork) {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    after.depositRequestsStartIndex = state.depositRequestsStartIndex := by
  obtain ⟨run, rfl⟩ := processDepositRequest_ok computed
  exact run.depositRequestsStartIndexOk fulu

/-- A deposit request joins the end of the pending deposits, at the current slot. -/
theorem processDepositRequest_pendingDeposits {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    (after.pendingDeposits electra).data = (state.pendingDeposits electra).data.push
      ⟨request.pubkey, request.withdrawalCredentials, request.amount, request.signature,
        state.slot⟩ := by
  obtain ⟨run, rfl⟩ := processDepositRequest_ok computed
  exact run.pendingOk

/-- A deposit succeeds exactly when its data has a root and its Merkle branch checks. -/
theorem processDeposit_eq_ok_iff
    -- The fork is before Heze.
    {before : fork < .hegota} {deposit : Deposit} :
    -- Before Heze, the deposit takes `state` to `after` exactly when the following holds.
    processDeposit config checks before state deposit = .ok after ↔
    -- The root of the deposit data is `leaf`.
    ∃ leaf next, hashTreeRoot deposit.data = .ok leaf ∧
      -- The branch proves `leaf` at the deposit index under the deposit root of `state`.
      isValidMerkleBranch leaf deposit.proof.toList (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
        (state.eth1DepositIndex before).toNat (state.eth1Data before).depositRoot = true ∧
      -- The deposit index grows by one, to `next`, without overflow.
      addChecked (state.eth1DepositIndex before) 1 = .ok next ∧
      -- The deposit applies to `state` with the index `next`, and gives `after`.
      applyDeposit config checks { state with eth1DepositIndex := fun _ => next }
        deposit.data.pubkey deposit.data.withdrawalCredentials deposit.data.amount
        deposit.data.signature = .ok after := by
  simp only [processDeposit, bind_ok_iff, ensure_ok_iff, liftSsz_ok, liftAccessor_ok, liftArith,
    mapError_ok_iff, exists_const, exists_and_left]

/-- A valid deposit lies in the deposit tree, at the next deposit index. -/
theorem processDeposit_ok
    -- The fork is before Heze.
    {before : fork < .hegota} {deposit : Deposit}
    -- Before Heze, the deposit takes `state` to `after`.
    (computed : processDeposit config checks before state deposit = .ok after) :
    -- The root of the deposit data is `leaf`.
    (∃ leaf, hashTreeRoot deposit.data = .ok leaf ∧
      -- The branch proves `leaf` at the deposit index under the deposit root of `state`.
      isValidMerkleBranch leaf deposit.proof.toList (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
        (state.eth1DepositIndex before).toNat (state.eth1Data before).depositRoot = true) ∧
      -- The deposit index grows by one.
      (after.eth1DepositIndex before).toNat = (state.eth1DepositIndex before).toNat + 1 ∧
      -- The index plus one is some index `next`.
      ∃ next, (state.eth1DepositIndex before).toNat + 1 = next.toNat ∧
        -- The deposit applies to `state` with the index `next`, and gives `after`.
        applyDeposit config checks { state with eth1DepositIndex := fun _ => next }
          deposit.data.pubkey deposit.data.withdrawalCredentials deposit.data.amount
          deposit.data.signature = .ok after := by
  obtain ⟨leaf, next, leafOk, valid, summed, applied⟩ := processDeposit_eq_ok_iff.mp computed
  obtain ⟨-, summed⟩ := addChecked_ok_iff.mp summed
  have kept := (applyDeposit_eth1 applied).1
  refine ⟨⟨leaf, leafOk, valid⟩, ?_, next, by simpa using summed.symm, applied⟩
  rw [kept]
  simpa using summed

theorem balancesMatch_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after)
    (holds : BalancesMatch state) : BalancesMatch after := by
  obtain ⟨_, _, _, _, applied⟩ := processDeposit_ok computed
  exact balancesMatch_applyDeposit applied holds

/-- A deposit fails exactly when one step fails after the earlier steps pass. -/
theorem processDeposit_eq_error_iff
    -- The fork is before Heze.
    {before : fork < .hegota} {deposit : Deposit}
    {e : TransitionError} :
    -- Before Heze, the deposit fails with `e` exactly when one of four cases holds.
    processDeposit config checks before state deposit = .error e ↔
    -- The root of the deposit data fails with `se`.
    (∃ se, hashTreeRoot deposit.data = .error se ∧
      -- Then `e` is that error.
      e = .ssz se) ∨
    -- Or the root of the deposit data is `leaf`.
    (∃ leaf, hashTreeRoot deposit.data = .ok leaf ∧
      -- The branch does not prove `leaf` at the deposit index under the deposit root.
      isValidMerkleBranch leaf deposit.proof.toList (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
        (state.eth1DepositIndex before).toNat (state.eth1Data before).depositRoot = false ∧
      -- Then `e` names the deposit index, `leaf` and the deposit root.
      e = .invalidDepositProof (state.eth1DepositIndex before) leaf
        (state.eth1Data before).depositRoot) ∨
    -- Or the root of the deposit data is `leaf`.
    (∃ leaf, hashTreeRoot deposit.data = .ok leaf ∧
      -- The branch proves `leaf` at the deposit index under the deposit root.
      isValidMerkleBranch leaf deposit.proof.toList (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
        (state.eth1DepositIndex before).toNat (state.eth1Data before).depositRoot = true ∧
      -- The deposit index is the largest, `2^64 - 1`.
      (state.eth1DepositIndex before).toNat = 2 ^ 64 - 1 ∧
      -- Then `e` is an arithmetic overflow.
      e = .accessor (.arith .overflow)) ∨
    -- Or the root of the deposit data is `leaf`.
    (∃ leaf next, hashTreeRoot deposit.data = .ok leaf ∧
      -- The branch proves `leaf` at the deposit index under the deposit root.
      isValidMerkleBranch leaf deposit.proof.toList (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
        (state.eth1DepositIndex before).toNat (state.eth1Data before).depositRoot = true ∧
      -- The deposit index grows by one, to `next`.
      addChecked (state.eth1DepositIndex before) 1 = .ok next ∧
      -- The deposit then fails to apply with the index `next`, with the error `e`.
      applyDeposit config checks { state with eth1DepositIndex := fun _ => next }
        deposit.data.pubkey deposit.data.withdrawalCredentials deposit.data.amount
        deposit.data.signature = .error e) := by
  simp only [processDeposit, bind_eq_error_iff, mapError_eq_error_iff, liftSsz, liftAccessor,
    liftArith, mapError_ok_iff, ensure_eq_error_iff, ensure_ok_iff]
  -- The rooting step fails, or gives the leaf.
  rcases hashTreeRoot deposit.data with se | leaf
  · simp only [Except.error.injEq, reduceCtorEq, false_and, exists_false, or_false,
      exists_eq_left', eq_comm]
  · simp only [reduceCtorEq, false_and, exists_false, Except.ok.injEq, exists_and_left,
      exists_eq_left', false_or]
    -- The branch check fails, or the index grows.
    cases isValidMerkleBranch leaf deposit.proof.toList (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
      (state.eth1DepositIndex before).toNat (state.eth1Data before).depositRoot
    · simp only [Bool.false_eq_true, not_false_eq_true, true_and, false_and, or_false]
    · simp only [not_true_eq_false, false_and, false_or, true_and, exists_const]
      have := UInt64.toNat_lt (state.eth1DepositIndex before)
      rw [addChecked, UInt64.toNat_one]
      split
      -- Below the largest index the increment succeeds, so only the application can fail.
      · simp only [Except.ok.injEq, reduceCtorEq, false_and, exists_false, exists_eq_left',
          false_or]
        exact (or_iff_right fun ⟨top, _⟩ => by omega).symm
      -- At the largest index the increment overflows.
      · simp only [Except.error.injEq, reduceCtorEq, false_and, exists_false, or_false,
          exists_eq_left, eq_comm, false_or]
        exact ⟨fun overflow => ⟨by omega, overflow⟩, And.right⟩

/-- A successful list of deposits keeps the eth1 data, which holds the deposit root. -/
theorem foldlM_processDeposit_eth1Data {before : fork < .hegota} {deposits : List Deposit}
    (computed : deposits.foldlM (processDeposit config checks before) state = .ok after) :
    after.eth1Data = state.eth1Data :=
  foldlM_ok_invariant (fun b : BeaconState preset fork => b.eth1Data = state.eth1Data)
    (fun _ _ _ kept ok => by
      obtain ⟨-, -, _, _, applied⟩ := processDeposit_ok ok
      exact (applyDeposit_eth1 applied).2.trans kept)
    rfl computed

/-- A successful list of deposits advances the deposit index by the length of the list. -/
theorem foldlM_processDeposit_eth1DepositIndex {before : fork < .hegota}
    {deposits : List Deposit}
    (computed : deposits.foldlM (processDeposit config checks before) state = .ok after) :
    (after.eth1DepositIndex before).toNat =
      (state.eth1DepositIndex before).toNat + deposits.length := by
  induction deposits generalizing state with
  | nil =>
    cases computed
    rfl
  | cons deposit rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, folded⟩ := computed
    rw [ih folded, (processDeposit_ok first).2.1, List.length_cons]
    omega

/-- Each deposit of a successful list has a Merkle branch to the initial deposit root.

The branch checks at the initial deposit index plus the position of the deposit in the list. -/
theorem foldlM_processDeposit_branches {before : fork < .hegota} {deposits : List Deposit}
    (computed : deposits.foldlM (processDeposit config checks before) state = .ok after) :
    ∀ k, ∀ inside : k < deposits.length, ∃ leaf,
      hashTreeRoot deposits[k].data = .ok leaf ∧
      isValidMerkleBranch leaf deposits[k].proof.toList
        (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1) ((state.eth1DepositIndex before).toNat + k)
        (state.eth1Data before).depositRoot = true := by
  induction deposits generalizing state with
  | nil => exact fun _ inside => absurd inside (Nat.not_lt_zero _)
  | cons deposit rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, folded⟩ := computed
    -- The first deposit checks at the initial index, then the index grows by one.
    obtain ⟨proven, advanced, _, _, applied⟩ := processDeposit_ok first
    -- The deposit root stays, so the rest check against the same root.
    have kept : middle.eth1Data = state.eth1Data := (applyDeposit_eth1 applied).2
    rintro (_ | k) inside
    · simpa using proven
    · obtain ⟨leaf, rooted, valid⟩ := ih folded k (Nat.lt_of_succ_lt_succ inside)
      rw [kept, advanced, Nat.add_right_comm] at valid
      exact ⟨leaf, rooted, valid⟩

/-! ## Voluntary exits -/

/-- Before Deneb, the domain of a voluntary exit is that of the fork at the epoch of the exit. -/
theorem voluntaryExitDomain_of_lt {epoch : Epoch} (before : fork < .dencun) :
    voluntaryExitDomain config state epoch =
      liftAccessor (getDomain config state DOMAIN_VOLUNTARY_EXIT (some epoch)) := by
  have notDeneb : ¬Fork.dencun ≤ fork := Nat.not_le.mpr before
  simp only [voluntaryExitDomain, notDeneb, ↓reduceIte]

/-- From Deneb, the domain of a voluntary exit is that of the fork version of Capella.

It depends on neither the epoch of the exit nor the fork of the state. -/
theorem voluntaryExitDomain_of_dencun {epoch : Epoch} (dencun : .dencun ≤ fork) :
    voluntaryExitDomain config state epoch =
      liftSsz (computeDomain config DOMAIN_VOLUNTARY_EXIT config.CAPELLA_FORK_VERSION
        state.genesisValidatorsRoot) := by
  simp only [voluntaryExitDomain, dencun, ↓reduceIte]

/-- A valid voluntary exit is from an active validator that has not started to exit. -/
theorem processVoluntaryExit_checks {signed : SignedVoluntaryExit}
    -- The voluntary exit takes `state` to `after`.
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    -- The exit names the validator `validator`.
    ∃ validator, getValidator state signed.message.validatorIndex = .ok validator ∧
      -- The validator is active in the current epoch.
      isActiveValidator validator (getCurrentEpoch state) = true ∧
      -- The exit epoch of the validator is the far future.
      validator.exitEpoch = FAR_FUTURE_EPOCH ∧
      -- The exit is not for a later epoch than the current one.
      signed.message.epoch ≤ getCurrentEpoch state ∧
      -- The validator has been active for at least the shard committee period.
      validator.activationEpoch.toNat + config.SHARD_COMMITTEE_PERIOD.toNat ≤
        (getCurrentEpoch state).toNat ∧
      -- The validator has no pending partial withdrawal.
      checkNoPendingWithdrawal state signed.message.validatorIndex = .ok () ∧
      -- A domain and a signing root exist.
      ∃ domain signingRoot,
        -- The domain is the domain of a voluntary exit at the epoch of the exit.
        voluntaryExitDomain config state signed.message.epoch = .ok domain ∧
        -- The signing root is that of the exit under the domain.
        computeSigningRoot signed.message domain = .ok signingRoot ∧
        -- The signature of the exit verifies under the public key of the validator.
        checks.verify validator.pubkey (bytesOfVector signingRoot) signed.signature = true := by
  unfold processVoluntaryExit at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftSsz_ok, liftArith, mapError_ok_iff,
    addChecked_ok_iff] at computed
  obtain ⟨validator, found, _, active, _, notExiting, _, notLater, eligible, ⟨_, summed⟩, _,
    longEnough, ⟨⟩, noPending, domain, domainOk, signingRoot, rootOk, _, verified, _⟩ := computed
  refine ⟨validator, found, active, notExiting, notLater, ?_, noPending, domain,
    signingRoot, domainOk, rootOk, verified⟩
  rw [← summed]
  exact UInt64.le_iff_toNat_le.mp longEnough

/-- A successful voluntary exit is the exit call on the state before it. -/
theorem processVoluntaryExit_initiates {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    initiateValidatorExit config state signed.message.validatorIndex = .ok after := by
  unfold processVoluntaryExit at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftSsz_ok] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, exited⟩ := computed
  exact exited

/-- After a valid voluntary exit, its validator may withdraw a fixed delay after its exit epoch.

With a nonzero delay, the exit epoch is then not the far future epoch. -/
theorem processVoluntaryExit_exited {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    ∃ exited, getValidator after signed.message.validatorIndex = .ok exited ∧
      exited.withdrawableEpoch.toNat =
        exited.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
      (config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY ≠ 0 → exited.exitEpoch ≠ FAR_FUTURE_EPOCH) := by
  obtain ⟨validator, found, _, notExiting, _⟩ := processVoluntaryExit_checks computed
  obtain ⟨exitedValidator, read, sum⟩ :=
    initiateValidatorExit_withdrawableEpoch found notExiting
      (processVoluntaryExit_initiates computed)
  refine ⟨exitedValidator, read, sum, fun nonzero far => ?_⟩
  have bounded := exitedValidator.withdrawableEpoch.toNat_lt
  have positive : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    rcases Nat.eq_zero_or_pos config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat with zero | pos
    · exact absurd (UInt64.toNat_inj.mp (by simpa using zero)) nonzero
    · exact pos
  rw [far] at sum
  simp [FAR_FUTURE_EPOCH] at sum
  omega

theorem sameSizes_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    SameSizes state after :=
  sameSizes_initiateValidatorExit (processVoluntaryExit_initiates computed)

/-! ## All the operations of a block -/

/-- Before Electra, a valid block holds every outstanding deposit, up to the most per block. -/
theorem processOperations_deposits
    -- The fork is before Electra.
    (beforeElectra : fork < .pectra)
    {body : BeaconBlockBody preset fork}
    -- The operations of the body take `state` to `after`.
    (computed : processOperations config checks state body parentSlot = .ok after) :
    -- The fork is then before Heze.
    ∀ before : fork < .hegota,
      -- The deposit index is at most the deposit count of the eth1 data.
      (state.eth1DepositIndex before).toNat ≤ (state.eth1Data before).depositCount.toNat ∧
      -- The body holds `min(MAX_DEPOSITS, count - index)` deposits.
      (body.deposits before).data.size =
        min preset.MAX_DEPOSITS.toNat
          ((state.eth1Data before).depositCount.toNat - (state.eth1DepositIndex before).toNat) := by
  intro _
  have notElectra : ¬Fork.pectra ≤ fork := Nat.not_le.mpr beforeElectra
  have notFulu : ¬Fork.fusaka ≤ fork := fun le => notElectra (Nat.le_trans (by decide) le)
  unfold processOperations at computed
  split at computed
  · exact absurd ‹_› fun gloas => notElectra (Nat.le_trans (by decide) gloas)
  simp only [bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨expected, expectedOk, _, count, _⟩ := computed
  simp only [expectedDepositCount, notFulu, notElectra, ↓reduceIte, ↓reduceDIte, bind_ok_iff,
    liftAccessor_ok, liftArith, mapError_ok_iff, subChecked_ok_iff, pure, Except.pure,
    Except.ok.injEq] at expectedOk
  obtain ⟨outstanding, ⟨noUnderflow, difference⟩, rfl⟩ := expectedOk
  refine ⟨UInt64.le_iff_toNat_le.mp noUnderflow, ?_⟩
  rw [count, UInt64.min_def]
  split
  · rename_i le
    have := UInt64.le_iff_toNat_le.mp le
    omega
  · rename_i gt
    have := mt UInt64.le_iff_toNat_le.mpr gt
    omega

/-- From Fulu, the expected number of deposits is zero. -/
theorem expectedDepositCount_of_fusaka (fulu : .fusaka ≤ fork) {before : fork < .hegota} :
    expectedDepositCount state before = .ok 0 := by
  simp only [expectedDepositCount, fulu, ↓reduceIte]
  rfl

/-- From Capella to Heze, the changes of credentials of a body are those that it holds. -/
theorem BeaconBlockBody.credentialChanges_of_during {body : BeaconBlockBody preset fork}
    (during : .shapella ≤ fork ∧ fork < .pq) :
    body.credentialChanges = (body.blsToExecutionChanges during).data := by
  simp only [BeaconBlockBody.credentialChanges, during, and_self, ↓reduceDIte]

/-- Outside Capella to Heze, a body has no change of credentials. -/
theorem BeaconBlockBody.credentialChanges_of_not_during {body : BeaconBlockBody preset fork}
    (outside : ¬(.shapella ≤ fork ∧ fork < .pq)) : body.credentialChanges = #[] := by
  simp only [BeaconBlockBody.credentialChanges, outside, ↓reduceDIte]

/-- A body has no change of credentials when, at a fork with them, it holds none. -/
theorem BeaconBlockBody.credentialChanges_eq_empty {body : BeaconBlockBody preset fork}
    (none : ∀ during : .shapella ≤ fork ∧ fork < .pq,
      (body.blsToExecutionChanges during).data = #[]) :
    body.credentialChanges = #[] := by
  by_cases during : .shapella ≤ fork ∧ fork < .pq
  · rw [credentialChanges_of_during during, none during]
  · exact credentialChanges_of_not_during during

/-- The values that the operations of a block compute from Gloas, with the checks and the steps.

The values are the states after each kind of operation, in order. -/
structure OperationsGloasRun (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (body : BeaconBlockBody preset fork)
    (gloas : .glamsterdam ≤ fork) (parentSlot : Slot) where
  /-- The state after the proposer slashings. -/
  proposerSlashed : BeaconState preset fork
  /-- The state after the attester slashings. -/
  attesterSlashed : BeaconState preset fork
  /-- The state after the attestations. -/
  attested : BeaconState preset fork
  /-- The state after the voluntary exits. -/
  exited : BeaconState preset fork
  /-- The state after the changes of BLS credentials. -/
  changed : BeaconState preset fork
  /-- The state after the payload attestations. -/
  payloadAttested : BeaconState preset fork
  /-- The proposer slashings run in order. -/
  proposerSlashedOk : body.proposerSlashings.data.toList.foldlM
    (processProposerSlashing config checks) state = .ok proposerSlashed
  /-- The attester slashings run in order. -/
  attesterSlashedOk : body.attesterSlashings.data.toList.foldlM
    (processAttesterSlashing config checks) proposerSlashed = .ok attesterSlashed
  /-- The attestations run in order, with the slot of the parent block. -/
  attestedOk : body.attestations.data.toList.foldlM
    (processAttestation config checks · parentSlot ·) attesterSlashed = .ok attested
  /-- From PQ the proof of the block proves the signatures of its attestations. -/
  starkOk : ∀ pq : .pq ≤ fork, processStark config checks attested body pq = .ok ()
  /-- The voluntary exits run in order. -/
  exitedOk : body.exits.toList.foldlM
    (processVoluntaryExit config checks) attested = .ok exited
  /-- The changes of BLS credentials run in order. -/
  changedOk : body.credentialChanges.toList.foldlM
    (processBlsToExecutionChange config checks) exited = .ok changed
  /-- The payload attestations run in order. -/
  payloadAttestedOk : body.payloadVotes.toList.foldlM
    (processPayloadAttestation config checks · gloas ·) changed = .ok payloadAttested

/-- The state after the operations of a block from Gloas. -/
abbrev OperationsGloasRun.result {body : BeaconBlockBody preset fork}
    {gloas : .glamsterdam ≤ fork}
    (run : OperationsGloasRun config checks state body gloas parentSlot) :
    BeaconState preset fork :=
  run.payloadAttested

/-- The operations of a block from Gloas end in the state after the changes of BLS credentials.

The payload attestations run last, and each keeps the state. -/
theorem OperationsGloasRun.result_eq_changed {body : BeaconBlockBody preset fork}
    {gloas : .glamsterdam ≤ fork}
    (run : OperationsGloasRun config checks state body gloas parentSlot) :
    run.result = run.changed :=
  -- Each payload attestation keeps the state, so the fold over them does.
  foldlM_ok_rel (fun a b : BeaconState preset fork => b = a) (fun _ => rfl)
    (fun one two => two.trans one) (fun _ _ _ ok => processPayloadAttestation_eq ok)
    run.payloadAttestedOk

/-- From Gloas, a successful computation of the operations runs each list.

Its result is the state that the operations return. -/
theorem processOperationsGloas_steps {body : BeaconBlockBody preset fork}
    {gloas : .glamsterdam ≤ fork}
    (computed : processOperationsGloas config checks state body gloas parentSlot = .ok after) :
    ∃ run : OperationsGloasRun config checks state body gloas parentSlot, after = run.result := by
  unfold processOperationsGloas at computed
  by_cases pq : .pq ≤ fork
  · simp only [pq, ↓reduceDIte, bind_ok_iff, processBlsToExecutionChanges,
      ← Array.foldlM_toList] at computed
    obtain ⟨proposerSlashed, proposerSlashedOk, attesterSlashed, attesterSlashedOk, attested,
      attestedOk, ⟨⟩, stark, exited, exitedOk, changed, changedOk, paid⟩ := computed
    exact ⟨⟨proposerSlashed, attesterSlashed, attested, exited, changed, after,
      proposerSlashedOk, attesterSlashedOk, attestedOk, fun _ => stark, exitedOk, changedOk,
      paid⟩, rfl⟩
  · simp only [pq, ↓reduceDIte, bind_ok_iff, processBlsToExecutionChanges,
      ← Array.foldlM_toList] at computed
    obtain ⟨proposerSlashed, proposerSlashedOk, attesterSlashed, attesterSlashedOk, attested,
      attestedOk, exited, exitedOk, changed, changedOk, paid⟩ := computed
    -- Before PQ no proof is checked.
    exact ⟨⟨proposerSlashed, attesterSlashed, attested, exited, changed, after,
      proposerSlashedOk, attesterSlashedOk, attestedOk, fun later => absurd later pq, exitedOk,
      changedOk, paid⟩, rfl⟩

/-- From Gloas: given a run, the operations of a block succeed and return its result. -/
theorem processOperationsGloas_eq_result {body : BeaconBlockBody preset fork}
    {gloas : .glamsterdam ≤ fork}
    (run : OperationsGloasRun config checks state body gloas parentSlot) :
    processOperationsGloas config checks state body gloas parentSlot = .ok run.result := by
  unfold processOperationsGloas
  -- From PQ the proof of the block passes, and before PQ no proof is checked.
  --
  -- Each fold reads its state from the run.
  by_cases pq : .pq ≤ fork <;>
  simp only [pq, ↓reduceDIte, processBlsToExecutionChanges, ← Array.foldlM_toList,
    run.proposerSlashedOk, run.attesterSlashedOk, run.attestedOk, run.starkOk, run.exitedOk,
    run.changedOk, bind, Except.bind] <;>
  exact run.payloadAttestedOk

/-- From Gloas, a successful step of the operations of a block is a run of the operations of Gloas.

It runs each list in order, and returns the result of the run. -/
theorem processOperations_steps_of_gloas (gloas : .glamsterdam ≤ fork)
    {body : BeaconBlockBody preset fork}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    ∃ run : OperationsGloasRun config checks state body gloas parentSlot, after = run.result := by
  -- From Gloas the operations of a block are the operations of Gloas.
  simp only [processOperations, gloas, ↓reduceDIte] at computed
  exact processOperationsGloas_steps computed

/-- From Fulu, a valid block holds no deposit. -/
theorem processOperations_no_deposit (fulu : .fusaka ≤ fork) {body : BeaconBlockBody preset fork}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    ∀ before : fork < .hegota, (body.deposits before).data.size = 0 := by
  intro before
  by_cases gloas : .glamsterdam ≤ fork
  · exact Deposits.size_of_gloas gloas (body.deposits before)
  unfold processOperations at computed
  simp only [gloas, ↓reduceDIte, bind_ok_iff, ensure_ok_iff] at computed
  rw [expectedDepositCount_of_fusaka fulu] at computed
  obtain ⟨_, zero, rest⟩ := computed
  simp only [Except.ok.injEq] at zero
  subst zero
  obtain ⟨_, sized, _⟩ := rest
  simpa using sized

end EthLib.Consensus
