module

public import EthLib.Consensus.Proofs.HonestAttestationList
public import EthLib.Consensus.Proofs.HonestBlockInput
public import EthLib.Consensus.Proofs.Transition.ParentRequests
import EthLib.Consensus.Proofs.Containers.Block
import EthLib.Consensus.Proofs.Containers.State
import EthLib.Consensus.Proofs.HonestBlockDeposits
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.SyncAggregate
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: the block of an honest proposer passes its step in a run

From Altair, the steps of the block pass.

Before PQ the block also passes with its signature and its state root checked.

It carries honest attestations of some committees, or from Electra honest aggregates of slots.

On mainnet a block holds at most 128 attestations before Electra, 8 from Electra and 16 from PQ.

The Phase 0 and Electra beacon chain specifications set the first two, §Max operations per block.

From Gloas the honest block builds its own payload.

At Gloas its parent payload carries no request, a restriction of the model.

From Heze a full parent may carry requests, if the parent step and withdrawals pass.

From PQ its proof merges proofs of the signatures of its attestations, and no sync aggregate runs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz Serialization.Ssz.SszType Cryptography.Xmss
  Cryptography.Vrf

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The honest attestation of a committee is the same on two states.

The two states must agree on the slot, the fork versions and the genesis validators root.

They must also agree on the committees of the slot of the data. -/
theorem honestAttestation_eq_of_committees {state input : BeaconState preset fork}
    (slot : input.slot = state.slot) (forkVersions : input.forkVersions = state.forkVersions)
    (genesis : input.genesisValidatorsRoot = state.genesisValidatorsRoot)
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData} {committeeIndex : CommitteeIndex}
    (committees : ∀ index, getBeaconCommittee config input data.slot index =
      getBeaconCommittee config state data.slot index) :
    honestAttestation config input honest key prover xmssKey xmssLeaf data committeeIndex =
      honestAttestation config state honest key prover xmssKey xmssLeaf data committeeIndex := by
  -- The signature reads only the fork versions and the genesis validators root.
  have signature : getAttestationSignature config input = getAttestationSignature config state := by
    funext data key
    unfold getAttestationSignature signAtEpoch getDomain getCurrentEpoch
    rw [forkVersions, genesis, slot]
  have xmssSignature :
      getAttestationXmssSignature config input = getAttestationXmssSignature config state := by
    funext prover data key
    unfold getAttestationXmssSignature xmssSignAtEpoch getDomain getCurrentEpoch
    rw [forkVersions, genesis, slot]
  unfold honestAttestation honestCommitteeAggregate constructSingleAttestation constructAttestation
    constructAggregate constructAggregateOfSingleAttestations
  simp only [committees, signature, xmssSignature]

/-- The honest attestation of a committee of a recent slot is the same on two states. -/
theorem honestAttestation_eq_of_kept {state input : BeaconState preset fork}
    -- The two states agree on what the attestations read, and `honest` is a set of validators.
    (kept : AttestationReadsKept config state input) {honest : Finset ValidatorIndex}
    -- The secret key `key` of each validator index, and data `data`.
    {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData}
    -- The committee index `committeeIndex`.
    {committeeIndex : CommitteeIndex}
    -- The epoch of the slot of the data is at least the previous epoch of the first state.
    (low : getPreviousEpoch state ≤ computeEpochAtSlot preset data.slot)
    -- It is at most the current epoch of the first state.
    (high : computeEpochAtSlot preset data.slot ≤ getCurrentEpoch state) :
    -- The honest attestation of the committee on the data is the same on both states.
    honestAttestation config input honest key prover xmssKey xmssLeaf data committeeIndex =
      honestAttestation config state honest key prover xmssKey xmssLeaf data committeeIndex :=
  -- The committees of the slot of the data are the same on both states.
  honestAttestation_eq_of_committees kept.slot kept.forkVersions kept.genesisValidatorsRoot
    fun index => kept.committees _ low high data.slot index rfl

/-- From Electra, the honest aggregate of a slot is the same on two states.

The two states must agree on the slot, the fork versions and the genesis validators root.

They must also agree on the committees of the slot of the data, and on their count per slot. -/
theorem honestSlotAggregate_eq_of_committees
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    {state input : BeaconState preset fork}
    -- The two states agree on the slot and the fork versions.
    (slot : input.slot = state.slot) (forkVersions : input.forkVersions = state.forkVersions)
    -- They agree on the genesis validators root.
    (genesis : input.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The honest set, the keys and the data.
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {data : AttestationData}
    -- They agree on the count of committees of the epoch of the slot of the data.
    (count : getCommitteeCountPerSlot config input (computeEpochAtSlot preset data.slot) =
      getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot))
    -- They agree on the committees of that slot.
    (committees : ∀ index, getBeaconCommittee config input data.slot index =
      getBeaconCommittee config state data.slot index) :
    -- The honest aggregate of the slot on the data is the same on both states.
    honestSlotAggregate electra config input honest key prover xmssKey xmssLeaf data =
      honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf data := by
  -- The honest attestation of each committee is the same on both states.
  have attestations : honestAttestation config input honest key prover xmssKey xmssLeaf data =
      honestAttestation config state honest key prover xmssKey xmssLeaf data :=
    funext fun _ => honestAttestation_eq_of_committees slot forkVersions genesis committees
  unfold honestSlotAggregate honestCommittees
  simp only [count, committees, attestations]

/-- From Electra, the honest aggregate of a recent slot is the same on two states. -/
theorem honestSlotAggregate_eq_of_kept
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The states `state` and `input` agree on what the attestations read.
    {state input : BeaconState preset fork} (kept : AttestationReadsKept config state input)
    -- The honest set `honest` and the secret key `key` of each validator index.
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    -- The data `data`.
    {data : AttestationData}
    -- The epoch of the slot of the data is at least the previous epoch of the first state.
    (low : getPreviousEpoch state ≤ computeEpochAtSlot preset data.slot)
    -- It is at most the current epoch of the first state.
    (high : computeEpochAtSlot preset data.slot ≤ getCurrentEpoch state) :
    -- The honest aggregate of the slot on the data is the same on both states.
    honestSlotAggregate electra config input honest key prover xmssKey xmssLeaf data =
      honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf data := by
  -- The count of committees reads only the registry.
  refine honestSlotAggregate_eq_of_committees electra kept.slot kept.forkVersions
    kept.genesisValidatorsRoot ?_ fun index => kept.committees _ low high data.slot index rfl
  unfold getCommitteeCountPerSlot getActiveValidatorIndices
  rw [kept.validators]

/-! ## The sync aggregate of an honest block -/

/-- The sync reward of one member has a value, when the budget leaves room for it. -/
private theorem syncParticipantReward_exists {budget scoreBound : Nat}
    -- The state `state` is within the budget and the bound on inactivity scores.
    {state : BeaconState preset fork} (holds : WithinBudget budget scoreBound state)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The increment is at most the largest cap of an effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- An epoch has a slot.
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The sync committee has a member.
    (members : preset.SYNC_COMMITTEE_SIZE ≠ 0)
    -- The registry is not empty.
    (positive : 0 < state.validators.data.size)
    -- The budget plus 64 base reward bounds per validator fits in 64 bits.
    (fits : budget + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64) :
    -- The reward of a member of the sync committee has a value.
    ∃ reward, syncParticipantReward state = .ok reward := by
  -- The whole increments of the total active balance are at most twice those of the largest cap.
  --
  -- That bound is for each validator of the registry.
  --
  -- So the weighted base reward is at most four ceilings per validator, which fits.
  obtain ⟨total, totalOk, low, bounded⟩ := getTotalActiveBalance_exists_ok holds.within
    (by have := holds.effectiveBalanceSum_le; omega)
  obtain ⟨per, perOk, perLe⟩ := getBaseRewardPerIncrement_le increment scaled low
  have positiveE : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => increment (UInt64.toNat_inj.mp (by simpa using zero))
  have ratio : 1 ≤ preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    (Nat.one_le_div_iff positiveE).mpr incrementLe
  -- Each effective balance is at most the largest cap, so their sum is at most that many caps.
  have summed : effectiveBalanceSum state ≤
      state.validators.data.size * preset.largestEffectiveBalance := by
    simpa [effectiveBalanceSum] using Base.sum_map_le (xs := state.validators.data.toList)
      (f := (·.effectiveBalance.toNat)) fun validator inside =>
        (UInt64.le_iff_toNat_le.mp (holds.capped validator (by simpa using inside))).trans
          (maxEffectiveBalanceAtFork_le_largestEffectiveBalance preset fork validator)
  -- The whole increments of the total are at most two for each validator and cap ratio.
  have incrementsLe : total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      2 * (state.validators.data.size *
        (preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) := by
    have one : 1 ≤ state.validators.data.size *
        (preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    rcases bounded with rfl | le
    · rw [Nat.div_self positiveE]
      omega
    · -- The cap is less than one increment more than its whole increments.
      have capLt := Nat.lt_mul_div_succ preset.largestEffectiveBalance positiveE
      have below : state.validators.data.size * preset.largestEffectiveBalance /
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat < state.validators.data.size *
            (preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1) :=
        (Nat.div_lt_iff_lt_mul positiveE).mpr (by
          rw [Nat.mul_assoc, Nat.mul_comm _ preset.EFFECTIVE_BALANCE_INCREMENT.toNat]
          exact Nat.mul_lt_mul_of_pos_left capLt (by omega))
      have atMost := Nat.div_le_div_right (c := preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
        (le.trans summed)
      rw [Nat.mul_add, Nat.mul_one] at below
      have := Nat.le_mul_of_pos_right state.validators.data.size ratio
      omega
  -- So the base reward of the whole balance is at most two ceilings per validator.
  have baseLe : per.toNat * (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ≤
      2 * (state.validators.data.size * preset.baseRewardCeiling) := by
    refine (Nat.mul_le_mul perLe incrementsLe).trans (le_of_eq ?_)
    unfold Preset.baseRewardCeiling
    ring
  have spread : state.validators.data.size * (64 * preset.baseRewardCeiling) =
      64 * (state.validators.data.size * preset.baseRewardCeiling) := by ring
  have baseFits : per.toNat * (total / preset.EFFECTIVE_BALANCE_INCREMENT).toNat < 2 ^ 64 := by
    rw [UInt64.toNat_div]
    omega
  have weightedFits : (per * (total / preset.EFFECTIVE_BALANCE_INCREMENT)).toNat *
      SYNC_REWARD_WEIGHT.toNat < 2 ^ 64 := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt baseFits, UInt64.toNat_div,
      show SYNC_REWARD_WEIGHT.toNat = 2 from rfl]
    omega
  simp only [syncParticipantReward, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff]
  exact ⟨_, total, totalOk, per, perOk, _,
    Uint64.divChecked_ok_iff.mpr ⟨increment, UInt64.toNat_div _ _⟩, _,
    Uint64.mulChecked_of_lt baseFits, _, Uint64.mulChecked_of_lt weightedFits, _,
    Uint64.divChecked_ok_iff.mpr ⟨by decide, UInt64.toNat_div _ _⟩, _,
    Uint64.divChecked_ok_iff.mpr ⟨slots, UInt64.toNat_div _ _⟩,
    Uint64.divChecked_ok_iff.mpr ⟨members, UInt64.toNat_div _ _⟩⟩

/-- With no bit set, the sync aggregate checks the empty list of keys.

The committee must not be empty, or no bit set would mean that every member signed. -/
private theorem syncParticipantPubkeys_none [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    (committee : SyncCommittee preset)
    {bits : Serialization.Ssz.Bitvector preset.SYNC_COMMITTEE_SIZE.toNat}
    (none : ∀ bit ∈ bits.bits.toList, bit = false) :
    syncParticipantPubkeys committee bits = .ok #[] := by
  have counted : bits.bits.toArray.countP id = 0 :=
    Array.countP_eq_zero.mpr fun bit member => by
      simp [none bit (by simpa using member)]
  have size := NeZero.ne preset.SYNC_COMMITTEE_SIZE.toNat
  unfold syncParticipantPubkeys
  -- No pair of a key and a bit has its bit set, so the list of signing keys is empty.
  have empty : (committee.pubkeys.toArray.zip bits.bits.toArray).filter (·.2) = #[] := by
    refine Array.filter_eq_empty_iff.mpr fun pair member => ?_
    have := none pair.2 (by simpa using (Array.of_mem_zip member).2)
    simp [this]
  simp only [counted, SyncCommittee.participantKeys, empty, Ne.symm size, Nat.not_lt_zero,
    ↓reduceIte, Array.map_empty]
  rfl

/-- Each member that did not sign loses the participant reward.

That passes for members of the registry. -/
private theorem foldlM_applySyncReward_unsigned {reward proposerReward : Gwei}
    {proposer : Except AccessorError ValidatorIndex} :
    ∀ (members : List (ValidatorIndex × Bool)) (state : BeaconState preset fork),
      (∀ member ∈ members, member.2 = false ∧ member.1.toNat < state.balances.data.size) →
      ∃ after, members.foldlM (applySyncReward reward proposerReward proposer) state = .ok after
  | [], state, _ => ⟨state, rfl⟩
  | member :: members, state, unsigned => by
    obtain ⟨absent, inside⟩ := unsigned member List.mem_cons_self
    have paid : applySyncReward reward proposerReward proposer state member =
        .ok (state.putBalance member.1.toNat inside
          (Uint64.saturatingSub state.balances.data[member.1.toNat] reward)) :=
      (applySyncReward_ok_iff_of_unsigned absent).mpr (decreaseBalance_eq_ok_iff.mpr ⟨inside, rfl⟩)
    rw [List.foldlM_cons, paid]
    exact foldlM_applySyncReward_unsigned members _ fun other later =>
      ⟨(unsigned other (.tail _ later)).1, by
        simpa [BeaconState.putBalance] using (unsigned other (.tail _ later)).2⟩

/-- A key that a validator of the registry holds names an index of the registry. -/
private theorem validatorIndexOfPubkey_exists {state : BeaconState preset fork}
    {pubkey : BLSPubkey} (within : state.RegistryWithinLimit)
    (held : ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey) :
    ∃ index, validatorIndexOfPubkey state pubkey = .ok index ∧
      index.toNat < state.validators.data.size := by
  unfold validatorIndexOfPubkey
  split
  · rename_i position located
    have there := (Array.findIdx?_eq_some_iff_getElem.mp located).1
    have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
    unfold BeaconState.RegistryWithinLimit at within
    obtain ⟨index, named⟩ := Uint64.exists_toNat_eq (n := position) (by omega)
    refine ⟨index, ?_, by omega⟩
    simp only [liftAccessor_ok, liftArith, mapError_ok_iff]
    exact Uint64.ofNatChecked_ok_iff.mpr ⟨by omega, named⟩
  · rename_i missing
    obtain ⟨validator, member, keyed⟩ := held
    have := Array.findIdx?_eq_none_iff.mp missing validator (by simpa using member)
    simp [keyed] at this

/-- From Altair before PQ, an empty sync aggregate with the signature at infinity passes. -/
theorem processSyncAggregate_exists_of_empty [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    -- The configuration `config`, the signature checks `checks` and the state `state`.
    {config : Config} {checks : SignatureChecks} {state : BeaconState preset fork}
    -- The fork is Altair or later, before PQ.
    (altair : .altair ≤ fork ∧ fork < .pq)
    -- The sync aggregate `aggregate`.
    {aggregate : SyncAggregate preset}
    -- The aggregate sets no bit.
    (none : ∀ bit ∈ aggregate.syncCommitteeBits.bits.toList, bit = false)
    -- Its signature is the point at infinity.
    (infinity : aggregate.syncCommitteeSignature = Signatures.G2_POINT_AT_INFINITY)
    -- The state holds the root of the slot before its own.
    (rooted : ∃ root, getBlockRootAtSlot state (Uint64.saturatingSub state.slot 1) = .ok root)
    -- The reward of a member of the sync committee has a value.
    (rewarded : ∃ reward, syncParticipantReward state = .ok reward)
    -- Each key of the current sync committee is the key of a validator of the registry.
    (keys : ∀ pubkey ∈ (state.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The state has one balance for each validator.
    (matched : BalancesMatch state) :
    -- The sync aggregate step passes, with any signature checks.
    ∃ after, processSyncAggregate config checks state altair aggregate = .ok after := by
  obtain ⟨root, rootOk⟩ := rooted
  obtain ⟨reward, rewardOk⟩ := rewarded
  obtain ⟨share, shareOk, -⟩ :=
    BlockLedger.syncProposerReward_of_participant rewardOk
  obtain ⟨domain, domained⟩ := getDomain_total config state DOMAIN_SYNC_COMMITTEE
    (some (computeEpochAtSlot preset (Uint64.saturatingSub state.slot 1)))
  obtain ⟨signingRoot, signed⟩ := computeSigningRoot_total root (AlwaysSized.sized _) domain
  -- Each key of the committee names a validator of the registry.
  obtain ⟨members, membersOk, inside⟩ := mapM_exists_ok_forall
    (f := validatorIndexOfPubkey state)
    (holds := fun index : ValidatorIndex => index.toNat < state.validators.data.size)
    (state.currentSyncCommittee altair).value.pubkeys.toList
    fun pubkey member => validatorIndexOfPubkey_exists within (keys pubkey member)
  -- No member signed, so each pays its reward.
  obtain ⟨after, folded⟩ := foldlM_applySyncReward_unsigned (reward := reward)
    (proposerReward := share) (proposer := getBeaconProposerIndex state)
    (members.toArray.zip aggregate.syncCommitteeBits.bits.toArray).toList state
    fun ⟨index, bit⟩ listed => by
      have pair := List.of_mem_zip (by simpa using listed)
      unfold BalancesMatch at matched
      exact ⟨none bit (by simpa using pair.2), by rw [matched]; exact inside index pair.1⟩
  have arrayMembers : (state.currentSyncCommittee altair).value.pubkeys.toArray.mapM
      (validatorIndexOfPubkey state) = .ok members.toArray := by
    rw [Array.mapM_eq_mapM_toList]
    exact congrArg (List.toArray <$> ·) membersOk
  -- With no key, the signature of the point at infinity passes, whatever the checks.
  have verified : ∀ message, syncAggregateVerify checks #[] message
      aggregate.syncCommitteeSignature = true := fun message => by
    simp [syncAggregateVerify, infinity]
  -- The steps above are the values of a run, so the step succeeds with the state after the fold.
  refine ⟨after, processSyncAggregate_eq_result
    { pubkeys := #[], domain, root, signingRoot, reward, proposerReward := share,
      members := members.toArray, next := after,
      pubkeysOk := syncParticipantPubkeys_none _ none, domainOk := domained, rootOk,
      signingRootOk := signed, verified := verified _, rewardOk, proposerRewardOk := shareOk,
      membersOk := arrayMembers, nextOk := ?_ }⟩
  rw [← Array.foldlM_toList]
  exact folded

/-! ## The checks of an honest block -/

/-- From Altair, an attestation step that passes with some checks passes with others, to one state.

Before PQ the step reads only the aggregate check of the signature checks, and from PQ none. -/
private theorem processAttestation_ok_of_checks {checks other : SignatureChecks}
    (altair : .altair ≤ fork)
    (same : fork < .pq → checks.fastAggregateVerify = other.fastAggregateVerify)
    {parentSlot : Slot} {attestation : Attestation preset fork}
    {state after : BeaconState preset fork}
    (processed : processAttestation config checks state parentSlot attestation = .ok after) :
    processAttestation config other state parentSlot attestation = .ok after := by
  rw [processAttestation_of_altair altair] at processed ⊢
  obtain ⟨checked, earned, total, attesters, updated, numerator, proposer, raised, earnedOk,
    signed, final⟩ := processAttestationAltair_eq_ok_iff.mp processed
  refine processAttestationAltair_eq_ok_iff.mpr ⟨checked, earned, total, attesters, updated,
    numerator, proposer, raised, earnedOk, fun before => ?_, final⟩
  -- Before PQ the signature check reads only the aggregate check.
  obtain ⟨indexed, indexedOk, validOk⟩ := signed before
  refine ⟨indexed, indexedOk, ?_⟩
  rw [← validOk]
  unfold isValidIndexedAttestation
  simp only [before, ↓reduceDIte, same before]

/-- From Altair, attestation steps that pass with some checks pass with others, to one state.

The two checks must agree on the aggregate check before PQ. -/
private theorem foldlM_processAttestation_checks {checks other : SignatureChecks}
    (altair : .altair ≤ fork)
    (same : fork < .pq → checks.fastAggregateVerify = other.fastAggregateVerify)
    {parentSlot : Slot} {attestations : List (Attestation preset fork)}
    {state after : BeaconState preset fork}
    (computed : attestations.foldlM (processAttestation config checks · parentSlot ·) state =
      .ok after) :
    attestations.foldlM (processAttestation config other · parentSlot ·) state = .ok after := by
  induction attestations generalizing state with
  | nil =>
    rw [List.foldlM_nil] at computed ⊢
    exact computed
  | cons attestation rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed ⊢
    obtain ⟨middle, processed, computed⟩ := computed
    exact ⟨middle, processAttestation_ok_of_checks altair same processed, ih computed⟩

/-- The leanXMSS key that a statement reads at an index is the same on two registries.

The two registries must hold the same leanXMSS key at each position. -/
private theorem xmssPubkeyOf_eq {state other : BeaconState preset fork}
    (keys : ∀ position : Nat, (other.validators.data[position]?).map (·.xmssPubkey) =
      (state.validators.data[position]?).map (·.xmssPubkey)) (index : ValidatorIndex) :
    (do return (← liftAccessor (getValidator other index)).xmssPubkey :
      Except TransitionError XMSSPubkey) =
      (do return (← liftAccessor (getValidator state index)).xmssPubkey) := by
  have key := keys index.toNat
  show (do return (← liftAccessor (match other.validators.data[index.toNat]? with
      | some validator => .ok validator
      | none => .error (.indexOutOfRange index))).xmssPubkey : Except TransitionError XMSSPubkey) =
    (do return (← liftAccessor (match state.validators.data[index.toNat]? with
      | some validator => .ok validator
      | none => .error (.indexOutOfRange index))).xmssPubkey)
  generalize other.validators.data[index.toNat]? = found at key ⊢
  generalize state.validators.data[index.toNat]? = before at key ⊢
  cases found with
  | none =>
    cases before with
    | none => rfl
    | some validator =>
      change (none : Option XMSSPubkey) = some validator.xmssPubkey at key
      cases key
  | some validator =>
    cases before with
    | none =>
      change some validator.xmssPubkey = (none : Option XMSSPubkey) at key
      cases key
    | some old =>
      change (Except.ok validator.xmssPubkey : Except TransitionError XMSSPubkey) =
        .ok old.xmssPubkey
      exact congrArg _ (Option.some.inj key)

/-- From PQ, the statements of the attestations of a block are the same on two states.

The states agree on the active indices of the recent epochs and on the leanXMSS keys.

The statements read the shuffle of the epoch of each attestation, whose seed is then the same. -/
theorem getBlockStatements_eq_of_xmssPubkeys
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {state other : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (pq : .pq ≤ fork) (slot : other.slot = state.slot)
    (forkVersions : other.forkVersions = state.forkVersions)
    (genesis : other.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The mixes differ at most at the current epoch.
    (mixes : MixesKeptBut (getCurrentEpoch state) state other)
    (active : ∀ epoch, getPreviousEpoch state ≤ epoch → epoch ≤ getCurrentEpoch state →
      getActiveValidatorIndices other epoch = getActiveValidatorIndices state epoch ∧
        getActiveValidatorIndicesChecked other epoch = getActiveValidatorIndicesChecked state epoch)
    (keys : ∀ position : Nat, (other.validators.data[position]?).map (·.xmssPubkey) =
      (state.validators.data[position]?).map (·.xmssPubkey))
    -- Each attestation is of a recent epoch.
    (recent : ∀ attestation ∈ body.attestations.data.toList,
      getPreviousEpoch state ≤ computeEpochAtSlot preset attestation.data.slot ∧
        computeEpochAtSlot preset attestation.data.slot ≤ getCurrentEpoch state) :
    getBlockStatements config other body pq = getBlockStatements config state body pq := by
  -- The statements of each attestation of the block are the same on both states.
  have each : ∀ attestation ∈ body.attestations.data.toList,
      getAttestationStatements config other pq attestation =
        getAttestationStatements config state pq attestation := by
    intro attestation member
    obtain ⟨low, high⟩ := recent attestation member
    have previous := getPreviousEpoch_toNat state
    have current := getCurrentEpoch_toNat state
    have lowNat := UInt64.le_iff_toNat_le.mp low
    have seed := getSeed_eq_of_mixesKeptBut apart mixes high (by omega) DOMAIN_BEACON_ATTESTER
    obtain ⟨unchecked, checked⟩ := active _ low high
    have shuffle : attesterShuffle other (computeEpochAtSlot preset attestation.data.slot) =
        attesterShuffle state (computeEpochAtSlot preset attestation.data.slot) := by
      unfold attesterShuffle
      rw [seed, checked]
    -- The count of committees reads the active indices, and the domain the fork data.
    have count : getCommitteeCountPerSlot config other
        (computeEpochAtSlot preset attestation.data.slot) =
        getCommitteeCountPerSlot config state
          (computeEpochAtSlot preset attestation.data.slot) := by
      unfold getCommitteeCountPerSlot
      rw [unchecked]
    have domain : getDomain config other DOMAIN_BEACON_ATTESTER
        (some attestation.data.target.epoch) =
        getDomain config state DOMAIN_BEACON_ATTESTER (some attestation.data.target.epoch) := by
      unfold getDomain getCurrentEpoch
      rw [slot, forkVersions, genesis]
    unfold getAttestationStatements attestationStatementsOf
    simp only [shuffle, count, domain, xmssPubkeyOf_eq keys]
  unfold getBlockStatements
  rw [← Array.foldlM_toList, ← Array.foldlM_toList]
  -- The fold over the attestations then reads the same statements at each step.
  revert each
  generalize body.attestations.data.toList = attestations
  generalize (#[] : Array XMSSAggregateStatement) = start
  intro each
  induction attestations generalizing start with
  | nil => rfl
  | cons attestation rest ih =>
    simp only [List.foldlM_cons, each attestation List.mem_cons_self]
    congr 1
    funext statements
    exact ih statements fun other member => each other (List.mem_cons_of_mem _ member)

/-- From PQ, the statements of the attestations of a block are the same on two states.

The states agree on the registry, the slot, the fork versions and the genesis validators root.

Their mixes differ at most at the current epoch, and each attestation is of a recent epoch. -/
private theorem getBlockStatements_eq_of_kept
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {state other : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    (pq : .pq ≤ fork) (validators : other.validators = state.validators)
    (slot : other.slot = state.slot) (forkVersions : other.forkVersions = state.forkVersions)
    (genesis : other.genesisValidatorsRoot = state.genesisValidatorsRoot)
    (mixes : MixesKeptBut (getCurrentEpoch state) state other)
    (recent : ∀ attestation ∈ body.attestations.data.toList,
      getPreviousEpoch state ≤ computeEpochAtSlot preset attestation.data.slot ∧
        computeEpochAtSlot preset attestation.data.slot ≤ getCurrentEpoch state) :
    getBlockStatements config other body pq = getBlockStatements config state body pq :=
  getBlockStatements_eq_of_xmssPubkeys apart pq slot forkVersions genesis mixes
    (fun _ _ _ => ⟨by unfold getActiveValidatorIndices; rw [validators],
      by unfold getActiveValidatorIndicesChecked; rw [validators]⟩)
    (fun _ => by rw [validators]) recent

/-- From PQ, the statements of a block are those of its attestations, one after another. -/
private theorem getBlockStatements_eq_of_forall₂ (pq : .pq ≤ fork)
    {state : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {groups : List (Array XMSSAggregateStatement)}
    (stated : List.Forall₂ (fun attestation statements =>
      getAttestationStatements config state pq attestation = .ok statements)
        body.attestations.data.toList groups) :
    getBlockStatements config state body pq = .ok (groups.flatMap (·.toList)).toArray := by
  unfold getBlockStatements
  rw [← Array.foldlM_toList]
  suffices folded : ∀ (start : Array XMSSAggregateStatement)
      {attestations : List (Attestation preset fork)}
      {groups : List (Array XMSSAggregateStatement)},
      List.Forall₂ (fun attestation statements =>
        getAttestationStatements config state pq attestation = .ok statements)
          attestations groups →
      attestations.foldlM (fun statements attestation => do
          return statements ++ (← getAttestationStatements config state pq attestation)) start =
        .ok (start ++ (groups.flatMap (·.toList)).toArray) by
    simpa using folded #[] stated
  intro start attestations groups stated
  induction stated generalizing start with
  | nil => simp; rfl
  | @cons attestation statements rest restGroups head tail ih =>
    simp only [bind, Except.bind, pure, Except.pure] at ih
    simp only [List.foldlM_cons, head, bind, Except.bind, pure, Except.pure, ih]
    congr 1
    apply Array.toList_inj.mp
    simp

/-- From PQ, a block whose proof merges the proofs of the groups of its attestations passes.

Each attestation has a group of parts, whose statements are those of the attestation.

The checks accept the proof of each part for its statements, and the merge keeps them valid.

The statements of the block are read on a state that agrees with the state of the parts.

Each group has a part. -/
private theorem processStark_of_groups (pq : .pq ≤ fork) {checks : SignatureChecks}
    {merger : XMSSProver} (merges : merger.MergeSoundOn checks.xmss)
    {state other : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {groups : List (List (Array XMSSAggregateStatement × AttestationProof preset))}
    (stated : List.Forall₂ (fun attestation group =>
      getAttestationStatements config state pq attestation =
        .ok (group.flatMap (·.1.toList)).toArray) body.attestations.data.toList groups)
    (proved : ∀ group ∈ groups, ∀ part ∈ group,
      checks.xmss.verifyAggregates part.1 ⟨part.2.data⟩ = true)
    (filled : ∀ group ∈ groups, group ≠ [])
    (same : getBlockStatements config other body pq = getBlockStatements config state body pq)
    (merged : getBlockProof merger (groups.map (·.map (·.2))).flatten.toArray =
      .ok (body.proof pq)) :
    processStark config checks other body pq = .ok () := by
  refine processStark_ok_of_getBlockProof pq merges groups.flatten.toArray
    (fun part member => ?_) ?_ ?_ ?_
  · obtain ⟨group, listed, inside⟩ := List.mem_flatten.mp (List.mem_toArray.mp member)
    exact proved group listed part inside
  -- The block has one group for each attestation, and each group has a part.
  · rw [← Array.length_toList, stated.length_eq, List.size_toArray, List.length_eq_zero_iff,
      List.length_eq_zero_iff, List.flatten_eq_nil_iff]
    exact ⟨fun none => by simp [none], fun empty => List.eq_nil_iff_forall_not_mem.mpr
      fun group member => filled group member (empty group member)⟩
  · rw [same, getBlockStatements_eq_of_forall₂ pq (List.forall₂_map_right_iff.mpr stated)]
    congr 1
    apply Array.toList_inj.mp
    simp only [Array.toList_flatMap]
    clear stated proved merged same filled
    induction groups with
    | nil => rfl
    | cons group rest ih => simp [ih]
  · rw [← merged]
    congr 1
    simp [List.map_flatten]

/-- From PQ, the honest attestations of committees and their proofs form groups of parts.

Each attestation has one part, its statement with the proof of its aggregator.

Each honest member of the committee of each vote must own its leanXMSS key.

The aggregator must prove its signatures. -/
private theorem groups_of_honestAttestations (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover aggregator : XMSSProver} {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {checks : XMSSChecks}
    (proves : aggregator.ProveCompleteOn checks) :
    ∀ {votes : List (AttestationData × CommitteeIndex)}
      {attestations : List (Attestation preset fork)} {proofs : List (AttestationProof preset)},
      (∀ vote ∈ votes, ∀ committee, getBeaconCommittee config state vote.1.slot vote.2 =
        .ok committee → ∀ index ∈ committee, index ∈ honest → ∃ validator,
          getValidator state index = .ok validator ∧ ∀ root, checks.verify validator.xmssPubkey root
            (prover.sign (xmssKey index pq) (xmssLeaf index vote.1.target.epoch pq) root) = true) →
      List.Forall₂ (fun vote attestation => honestAttestation config state honest key prover
        xmssKey xmssLeaf vote.1 vote.2 = .ok attestation) votes attestations →
      List.Forall₂ (fun vote proof => honestAttestationProof pq config state honest key prover
        xmssKey xmssLeaf aggregator vote.1 vote.2 = .ok proof) votes proofs →
      ∃ groups : List (List (Array XMSSAggregateStatement × AttestationProof preset)),
        List.Forall₂ (fun attestation group =>
          getAttestationStatements config state pq attestation =
            .ok (group.flatMap (·.1.toList)).toArray) attestations groups ∧
        (∀ group ∈ groups, ∀ part ∈ group,
          checks.verifyAggregates part.1 ⟨part.2.data⟩ = true) ∧
        (∀ group ∈ groups, group ≠ []) ∧
        (groups.map (·.map (·.2))).flatten = proofs
  | [], _, _, _, built, proven => by
    rw [List.forall₂_nil_left_iff.mp built, List.forall₂_nil_left_iff.mp proven]
    exact ⟨[], .nil, nofun, nofun, rfl⟩
  | vote :: votes, _, _, keyPairs, .cons made built, .cons proofMade proven => by
    rename_i attestation attestations proof proofs
    obtain ⟨groups, stated, verified, filled, proved⟩ := groups_of_honestAttestations pq proves
      (fun other listed => keyPairs other (List.mem_cons_of_mem _ listed)) built proven
    obtain ⟨-, -, -, statement, -, -, -, -, -, verifies, statementsOf⟩ :=
      honestAttestationProof_spec pq (keyPairs vote List.mem_cons_self) proves proofMade
    refine ⟨[(#[statement], proof)] :: groups, .cons (by simpa using statementsOf _ made) stated,
      fun group member => ?_, fun group member => ?_, by simp [proved]⟩
    · rcases List.mem_cons.mp member with rfl | member
      · intro part inside
        rw [List.mem_singleton.mp inside]
        exact verifies
      · exact verified group member
    · rcases List.mem_cons.mp member with rfl | member
      · simp
      · exact filled group member

/-- From PQ, an honest aggregate of a slot covers a committee, so the slot has a proof.

Without a committee there is no aggregate to join. -/
private theorem honestSlotProofs_ne_nil (electra : .pectra ≤ fork) (pq : .pq ≤ fork)
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover aggregator : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64} {data : AttestationData}
    {attestation : Attestation preset fork} {proofs : List (AttestationProof preset)}
    (built : honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf data =
      .ok attestation)
    (proven : honestSlotProofs pq config state honest key prover xmssKey xmssLeaf aggregator data
      = .ok proofs) :
    proofs ≠ [] := by
  rintro rfl
  unfold honestSlotProofs at proven
  unfold honestSlotAggregate at built
  obtain ⟨committees, committeesOk, proven⟩ := bind_ok_iff.mp proven
  -- No proof means no committee.
  have none := List.forall₂_nil_right_iff.mp
    (List.mapM_eq_ok_iff_forall₂.mp (mapError_ok_iff.mp proven))
  subst none
  rw [committeesOk] at built
  simp [computeOnChainAggregate, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
    Except.mapError, pure, Except.pure] at built

/-- From PQ, the honest aggregates of slots and the proofs of their committees form groups of parts.

Each aggregate has one part for each committee it covers, its statement with its proof.

Each honest member of a committee of the slot of each aggregate must own its leanXMSS key.

The aggregators must prove their signatures. -/
private theorem groups_of_honestSlotAggregates (electra : .pectra ≤ fork) (pq : .pq ≤ fork)
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey} {prover aggregator : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {checks : XMSSChecks}
    (proves : aggregator.ProveCompleteOn checks) :
    ∀ {datas : List AttestationData} {attestations : List (Attestation preset fork)}
      {proofs : List (List (AttestationProof preset))},
      (∀ data ∈ datas, ∀ committeeIndex committee, committeeIndex <
          getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) →
        getBeaconCommittee config state data.slot committeeIndex = .ok committee →
        ∀ index ∈ committee, index ∈ honest → ∃ validator,
          getValidator state index = .ok validator ∧ ∀ root, checks.verify validator.xmssPubkey root
            (prover.sign (xmssKey index pq) (xmssLeaf index data.target.epoch pq) root) = true) →
      List.Forall₂ (fun data attestation => honestSlotAggregate electra config state honest key
        prover xmssKey xmssLeaf data = .ok attestation) datas attestations →
      List.Forall₂ (fun data slotProofs => honestSlotProofs pq config state honest key prover
        xmssKey xmssLeaf aggregator data = .ok slotProofs) datas proofs →
      ∃ groups : List (List (Array XMSSAggregateStatement × AttestationProof preset)),
        List.Forall₂ (fun attestation group =>
          getAttestationStatements config state pq attestation =
            .ok (group.flatMap (·.1.toList)).toArray) attestations groups ∧
        (∀ group ∈ groups, ∀ part ∈ group,
          checks.verifyAggregates part.1 ⟨part.2.data⟩ = true) ∧
        (∀ group ∈ groups, group ≠ []) ∧
        (groups.map (·.map (·.2))).flatten = proofs.flatten
  | [], _, _, _, built, proven => by
    rw [List.forall₂_nil_left_iff.mp built, List.forall₂_nil_left_iff.mp proven]
    exact ⟨[], .nil, nofun, nofun, rfl⟩
  | data :: datas, _, _, keyPairs, .cons made built, .cons proofsMade proven => by
    rename_i attestation attestations slotProofs proofs
    obtain ⟨groups, stated, verified, filled, proved⟩ := groups_of_honestSlotAggregates electra pq
      proves (fun other listed => keyPairs other (List.mem_cons_of_mem _ listed)) built proven
    obtain ⟨parts, statementsOf, verifies, partsProofs⟩ :=
      honestSlotProofs_spec pq (keyPairs data List.mem_cons_self) proves made proofsMade
    refine ⟨parts :: groups, .cons statementsOf stated, fun group member => ?_,
      fun group member => ?_, by simp [proved, partsProofs]⟩
    · rcases List.mem_cons.mp member with rfl | member
      · exact verifies
      · exact verified group member
    · rcases List.mem_cons.mp member with rfl | member
      -- The aggregate covers a committee, and each committee it covers has a proof.
      · rintro rfl
        exact honestSlotProofs_ne_nil electra pq made proofsMade (by simpa using partsProofs.symm)
      · exact filled group member

/-- From PQ, a block of honest aggregates of slots passes the check of its proof.

The proof of the block merges the proofs of the committees of each slot, in turn.

The checks must accept what each honest member of a committee of the slot of each aggregate signs.

It signs at its leaf for the target epoch, under its key in the registry.

The aggregator must prove its signatures, and the merge must keep the proofs valid.

The check runs on a state that reads the statements of the block as the state of the aggregates. -/
theorem processStark_of_honestSlotAggregates (electra : .pectra ≤ fork) (pq : .pq ≤ fork)
    {checks : SignatureChecks} {state other : BeaconState preset fork}
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover aggregator merger : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {body : BeaconBlockBody preset fork} {datas : List AttestationData}
    {proofs : List (List (AttestationProof preset))}
    (proves : aggregator.ProveCompleteOn checks.xmss) (merges : merger.MergeSoundOn checks.xmss)
    (keyPairs : ∀ data ∈ datas, ∀ committeeIndex committee, committeeIndex <
        getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) →
      getBeaconCommittee config state data.slot committeeIndex = .ok committee →
      ∀ index ∈ committee, index ∈ honest → ∃ validator,
        getValidator state index = .ok validator ∧ ∀ root,
          checks.xmss.verify validator.xmssPubkey root
            (prover.sign (xmssKey index pq) (xmssLeaf index data.target.epoch pq) root) = true)
    (built : List.Forall₂ (fun data attestation => honestSlotAggregate electra config state honest
      key prover xmssKey xmssLeaf data = .ok attestation) datas body.attestations.data.toList)
    (aggregated : List.Forall₂ (fun data slotProofs => honestSlotProofs pq config state honest key
      prover xmssKey xmssLeaf aggregator data = .ok slotProofs) datas proofs)
    (same : getBlockStatements config other body pq = getBlockStatements config state body pq)
    (merged : getBlockProof merger proofs.flatten.toArray = .ok (body.proof pq)) :
    processStark config checks other body pq = .ok () := by
  obtain ⟨groups, stated, proved, filled, proofsOf⟩ :=
    groups_of_honestSlotAggregates electra pq proves keyPairs built aggregated
  refine processStark_of_groups pq merges stated proved filled same ?_
  rw [proofsOf]
  exact merged

/-! ## The operations of an honest block -/

/-- From Altair, an attestation step changes only balances, flags and pending payments. -/
private theorem processAttestation_shape {checks : SignatureChecks} {parentSlot : Slot}
    {state after : BeaconState preset fork} {attestation : Attestation preset fork}
    (altair : .altair ≤ fork)
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    ∃ balances previous current payments, after = { state with
      balances := balances, previousEpochParticipation := previous,
      currentEpochParticipation := current, builderPendingPayments := payments } := by
  rw [processAttestation_of_altair altair] at computed
  -- The step ends with the proposer reward, and from Gloas then writes the payments.
  obtain ⟨run, rfl⟩ := processAttestationAltair_steps computed
  obtain ⟨inside, -, raised⟩ := increaseBalance_eq_ok_iff.mp run.raisedOk
  -- The state after the proposer reward is the state with the new flags and one balance set.
  rw [run.result_writes, raised]
  simp only [setEpochParticipation_eq]
  exact ⟨_, _, _, _, rfl⟩

/-- From Altair, the attestation steps change only balances, flags and pending payments. -/
private theorem foldlM_processAttestation_shape {checks : SignatureChecks} {parentSlot : Slot}
    -- The state `state`, state `after` and attestations `attestations`.
    {state after : BeaconState preset fork} {attestations : List (Attestation preset fork)}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The attestation steps of the list take the state to `after`.
    (computed : attestations.foldlM (processAttestation config checks · parentSlot ·) state =
      .ok after) :
    -- The state after is the state before with new balances, flags and pending payments.
    ∃ balances previous current payments, after = { state with
      balances := balances, previousEpochParticipation := previous,
      currentEpochParticipation := current, builderPendingPayments := payments } := by
  refine foldlM_ok_invariant (fun now : BeaconState preset fork =>
    ∃ balances previous current payments, now = { state with
      balances := balances, previousEpochParticipation := previous,
      currentEpochParticipation := current, builderPendingPayments := payments }) ?_
    ⟨state.balances, state.previousEpochParticipation, state.currentEpochParticipation,
      state.builderPendingPayments, rfl⟩
    computed
  rintro _ _ _ ⟨_, _, _, _, rfl⟩ ok
  obtain ⟨balances, previous, current, payments, rfl⟩ := processAttestation_shape altair ok
  exact ⟨balances, previous, current, payments, rfl⟩

/-- From Gloas only the attestations and, from PQ, their proof remain to check. -/
private theorem processOperationsGloas_honest {checks : SignatureChecks}
    -- The proposer state, the input to the operations and the state after the attestations.
    {state input attested : BeaconState preset fork} {parentSlot : Slot}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {block : BeaconBlock preset fork}
    -- The fork is Gloas or later and the other operations are empty.
    (gloas : .glamsterdam ≤ fork)
    (honestBlock : HonestBlockWithRequests config state key vrfSeed block)
    -- The attestations pass.
    (attestedOk : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · parentSlot ·) input = .ok attested)
    -- From PQ the proof passes on the state after them.
    (stark : ∀ pq : .pq ≤ fork, processStark config checks attested block.body pq = .ok ()) :
    -- The operations end at that state.
    processOperations config checks input block.body parentSlot = .ok attested := by
  -- The block carries no change of credentials and no payload vote.
  have changesEmpty := BeaconBlockBody.credentialChanges_eq_empty honestBlock.changes
  have votesEmpty : block.body.payloadVotes = #[] := by
    unfold BeaconBlockBody.payloadVotes
    split
    · next during => exact honestBlock.payloadAttestations during
    · rfl
  let run : OperationsGloasRun config checks input block.body gloas parentSlot :=
    { proposerSlashed := input, attesterSlashed := input, attested := attested,
      exited := attested, changed := attested, payloadAttested := attested,
      proposerSlashedOk := by rw [honestBlock.proposerSlashings]; rfl
      attesterSlashedOk := by rw [honestBlock.attesterSlashings]; rfl
      attestedOk := attestedOk
      starkOk := stark
      exitedOk := by rw [honestBlock.voluntaryExits]; rfl
      changedOk := by rw [changesEmpty]; rfl
      payloadAttestedOk := by rw [votesEmpty]; rfl }
  simp only [processOperations, gloas, ↓reduceDIte]
  exact processOperationsGloas_eq_result run

/-- The operations of an honest block are its attestation and deposit steps. -/
theorem processOperations_honestBlock {checks : SignatureChecks}
    -- The proposer state `state`, and the states `input`, `attested` and `deposited`.
    {state input attested deposited : BeaconState preset fork}
    -- The secret key `key`, seed `vrfSeed`, block `block` and parent slot `parentSlot`.
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {block : BeaconBlock preset fork}
    {parentSlot : Slot}
    -- The block is honest, with its lists other than attestations and deposits empty.
    (honestBlock : HonestBlock config state key vrfSeed block)
    -- Before Heze, the block carries as many deposits as the state before the operations expects.
    (counted : ∀ before : fork < .hegota,
      expectedDepositCount input before = .ok (block.body.deposits before).data.size)
    -- The attestation steps take the state before the operations to `attested`.
    (attestedOk : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · parentSlot ·) input = .ok attested)
    -- From PQ, the proof check of the block passes on `attested`.
    (stark : ∀ pq : .pq ≤ fork, processStark config checks attested block.body pq = .ok ())
    -- Before Heze, the deposit steps then take `attested` to `deposited`.
    (depositedOk : ∀ before : fork < .hegota, (block.body.deposits before).data.toList.foldlM
      (processDeposit config checks before) attested = .ok deposited)
    -- From Gloas the state `deposited` is the state `attested`.
    (sameAtGloas : .glamsterdam ≤ fork → deposited = attested) :
    -- The operations of the block take the state before them to `deposited`.
    processOperations config checks input block.body parentSlot = .ok deposited := by
  by_cases gloas : .glamsterdam ≤ fork
  · rw [sameAtGloas gloas]
    exact processOperationsGloas_honest gloas honestBlock.toHonestBlockWithRequests attestedOk
      stark
  have beforeGloas : fork < .glamsterdam := Nat.lt_of_not_le gloas
  have attestedArray : block.body.attestations.data.foldlM
      (processAttestation config checks · parentSlot ·) input = .ok attested := by
    rw [← Array.foldlM_toList]
    exact attestedOk
  have depositedArray : ∀ before : fork < .hegota, (block.body.deposits before).data.foldlM
      (processDeposit config checks before) attested = .ok deposited := fun before => by
    rw [← Array.foldlM_toList]
    exact depositedOk before
  unfold processOperations
  simp only [gloas, ↓reduceDIte, counted, honestBlock.proposerSlashings,
    honestBlock.attesterSlashings, honestBlock.voluntaryExits, Array.foldlM_empty, ensure,
    ↓reduceIte, bind, Except.bind, pure, Except.pure, attestedArray, depositedArray]
  -- From Capella the block carries no change of credentials.
  have changed : processBlsToExecutionChanges config checks deposited block.body =
      .ok deposited := by
    rw [processBlsToExecutionChanges,
      BeaconBlockBody.credentialChanges_eq_empty honestBlock.changes]
    rfl
  rw [changed]
  dsimp only
  split
  -- From Electra the block carries no request of the execution layer.
  · rename_i electra
    obtain ⟨deposits, withdrawals, consolidations⟩ :=
      honestBlock.requests ⟨electra, beforeGloas⟩
    unfold processExecutionRequests
    simp only [deposits, withdrawals, consolidations, Array.foldlM_empty, bind, Except.bind, pure,
      Except.pure]
  · rfl

/-- From Altair, the steps of an honest block pass when its attestation steps pass. -/
private theorem processBlock_honestBlock_of_attested [LawfulSszType (BeaconBlockBody preset fork)]
    -- The sync committee is not empty, and `budget` and `scoreBound` are two bounds.
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] {budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {checks : SignatureChecks}
    (blsChecked : fork < .pq → checks.verify = Signatures.verify ∧
      checks.fastAggregateVerify = Signatures.fastAggregateVerify)
    -- The state `state` and proposer secret key `proposerKey`.
    {state : BeaconState preset fork} {proposerKey : Signatures.SecretKey} {vrfSeed : Bytes32}
    -- The block `block` and engine `engine`.
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork}
    -- The block is that of the proposer of the slot, built with its secret key on the state.
    (honestBlock : HonestBlock config state proposerKey vrfSeed block)
    -- The registry holds the proposer as a validator `validator`.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      -- The public key of `validator` is that of the secret key of the proposer.
      (fork < .pq → validator.pubkey = Signatures.skToPk proposerKey) ∧ validator.slashed = false)
    (committed : ∀ _ : .pq ≤ fork, ∀ validator,
      getValidator state block.proposerIndex = .ok validator →
        validator.vrfRoot = computeVrfRoot vrfSeed)
    (inTree : ∀ _ : .pq ≤ fork, state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- Before Heze the votes on the deposit contract leave room for one more in the period.
    (votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The voting period on the deposit contract fits in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Before Heze each deposit has a Merkle proof, an input, to the deposit root at its index.
    (proven : ∀ (before : fork < .hegota) (position : Nat)
      (inside : position < (block.body.deposits before).data.size), ∃ leaf,
        hashTreeRoot (block.body.deposits before).data[position].data = .ok leaf ∧
        isValidMerkleBranch leaf (block.body.deposits before).data[position].proof.toList
          (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
          ((state.eth1DepositIndex before).toNat + position)
          (state.eth1Data before).depositRoot = true)
    -- Before Heze the registry has room for each deposit.
    (registryRoom : ∀ before : fork < .hegota, state.validators.data.size +
      (block.body.deposits before).data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- From Electra and before Heze, the pending deposits have room for each deposit.
    (pendingRoom : ∀ (electra : .pectra ≤ fork) (before : fork < .hegota),
      (state.pendingDeposits electra).data.size + (block.body.deposits before).data.size ≤
        preset.PENDING_DEPOSITS_LIMIT.toNat)
    -- From Altair the inactivity scores hold one entry for each validator.
    (scores : InactivityScoresMatch state)
    -- From Gloas each count of the body fits the 256-bit word mixed into its root.
    (sized : .glamsterdam ≤ fork → SszType.Sized block.body)
    -- Before Gloas the execution part of the block passes after its header, an assumption.
    (executes : fork < .glamsterdam → ∀ headed, processBlockHeader state block = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config checks engine headed block.body bellatrix = .ok executed)
    -- From Gloas the withdrawals pass after the parent payload and the header, an assumption.
    (withdraws : ∀ (gloas : .glamsterdam ≤ fork) (parented headed : BeaconState preset fork),
      processParentExecutionPayload config checks state gloas block.body = .ok parented →
      processBlockHeader parented block = .ok headed → ∃ withdrawn,
        processWithdrawals headed (Nat.le_trans (by decide) gloas)
          (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    (noParentRequests : ∀ gloas : .glamsterdam ≤ fork, .pq ≤ fork →
      (block.body.parentExecutionRequests gloas).isEmpty gloas = true)
    -- Each key of the current sync committee is the key of a validator of the registry.
    (syncKeys : ∀ during : .altair ≤ fork ∧ fork < .pq,
      ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- The buffer of block roots reaches the first slot of the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- The slot of the state plus the length of the buffer fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- One increment is at most the largest effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- The state is within the budget and the bound on inactivity scores.
    (holds : WithinBudget budget scoreBound state)
    -- Its lists of flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- The budget, a reward share per attestation and 64 reward bounds per validator fit 64 bits.
    (room : budget + block.body.attestations.data.toList.length * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- Before Electra the budget, the shares and the deposit amounts fit in 64 bits.
    (depositRoom : fork < .pectra → ∀ before : fork < .hegota,
      budget + block.body.attestations.data.toList.length * (state.validators.data.size *
        (64 * preset.baseRewardCeiling) / 448) +
          ((block.body.deposits before).data.toList.map (·.data.amount.toNat)).sum < 2 ^ 64)
    (stark : ∀ (pq : .pq ≤ fork) (other : BeaconState preset fork),
      other.validators = state.validators → other.slot = state.slot →
      other.forkVersions = state.forkVersions →
      other.genesisValidatorsRoot = state.genesisValidatorsRoot →
      MixesKeptBut (getCurrentEpoch state) state other →
      processStark config checks other block.body pq = .ok ())
    -- A property of the state after the attestation steps.
    (marks : BeaconState preset fork → Prop)
    -- On each state that keeps what they read and names the proposer, the attestation steps pass.
    (attests : ∀ input, AttestationReadsKept config state input →
      getBeaconProposerIndex input = .ok block.proposerIndex →
      -- They leave a state with the property, such as flags of honest members.
      ∃ attested, block.body.attestations.data.toList.foldlM
        (processAttestation config .bls · state.latestBlockHeader.slot ·) input = .ok attested ∧
        marks attested) :
    -- The block steps pass with the BLS checks.
    ∃ after attested, marks attested ∧ processBlock config checks engine state block = .ok after ∧
      -- Each target flag of `attested` is also a target flag of the state after the block.
      ∀ current position, TargetFlagAt (recentParticipation attested altair current) position →
        TargetFlagAt (recentParticipation after altair current) position := by
  -- From Gloas the block carries no deposit, and at most the largest number of attestations.
  obtain ⟨proposer, found, pubkey, notSlashed⟩ := owned
  -- The steps before the operations pass, and keep what the attestations and deposits read.
  obtain ⟨input, computed, proposerI, kept, indexI, eth1I, pendingI, scoresI, mixesI⟩ :=
    stateBeforeOperations_honestBlock_deposits apart (fun before => (blsChecked before).1)
      honestBlock ⟨proposer, found, pubkey, notSlashed⟩ committed inTree fresh votesRoom
      periodFits sized executes withdraws noParentRequests
  have holdsI := kept.budget _ _ holds
  have slotI := kept.slot
  have validatorsI := kept.validators
  -- The registry holds the proposer, so it is not empty.
  have proposerInside : block.proposerIndex.toNat < state.validators.data.size := by
    unfold getValidator at found
    split at found
    · rename_i located
      exact (Array.getElem?_eq_some_iff.mp located).1
    · cases found
  have participationI : ParticipationMatches input := fun altair => by
    rw [kept.previousParticipation, kept.currentParticipation, validatorsI]
    exact participation altair
  -- The attestation steps pass on the state before the operations, with these checks too.
  obtain ⟨attested, attestedBls, marked⟩ := attests input kept proposerI
  have attestedOk := foldlM_processAttestation_checks (checks := .bls) (other := checks) altair
    (fun before => (blsChecked before).2.symm) attestedBls
  -- The attestation steps keep the budget, raised by one reward share for each attestation.
  obtain ⟨-, holdsA, participationA⟩ := foldlM_processAttestation_withinBudget
    (state := state) altair increment scaled (by omega) (spent := 0) validatorsI
    (by simpa using holdsI) participationI (by simpa using room) attestedOk
  rw [Nat.zero_add] at holdsA
  have matchedA : BalancesMatch attested := holdsA.matched
  obtain ⟨balances, previous, current, payments, shaped⟩ :=
    foldlM_processAttestation_shape altair attestedOk
  -- The attestation steps keep the registry, the slot and the roots.
  have slotA : attested.slot = state.slot := by rw [shaped]; exact slotI
  have validatorsA : attested.validators = state.validators := by rw [shaped]; exact validatorsI
  have rootsA : attested.blockRoots = state.blockRoots := by rw [shaped]; exact kept.blockRoots
  -- From PQ the check of the proof passes, since the attestation steps keep what it reads.
  have starkA : ∀ pq : .pq ≤ fork, processStark config checks attested block.body pq = .ok () := by
    intro pq
    refine stark pq attested validatorsA slotA (by rw [shaped]; exact kept.forkVersions)
      (by rw [shaped]; exact kept.genesisValidatorsRoot) fun epoch far => ?_
    rw [shaped]
    exact mixesI epoch far
  -- The deposit steps, which Gloas drops, pass and keep what the sync aggregate reads.
  obtain ⟨deposited, operated, frameD, belowD, totalD, withinD⟩ : ∃ deposited,
      processOperations config checks input block.body state.latestBlockHeader.slot =
        .ok deposited ∧ BlockFrame attested deposited ∧
      ParticipationKeptBelow attested deposited ∧
      getTotalActiveBalance deposited = getTotalActiveBalance attested ∧
      deposited.RegistryWithinLimit := by
    have counted : ∀ before : fork < .hegota,
        expectedDepositCount input before = .ok (block.body.deposits before).data.size :=
      fun before => (kept.deposits before).trans (honestBlock.deposits before)
    by_cases gloas : .glamsterdam ≤ fork
    · -- From Gloas the block carries no deposit, so the operations end with the attestations.
      refine ⟨attested, processOperations_honestBlock honestBlock counted attestedOk starkA
        (fun before => ?_) (fun _ => rfl), BlockFrame.refl attested,
        ParticipationKeptBelow.refl attested, rfl, ?_⟩
      · rw [honestBlock.deposits_eq_empty_of_fusaka (Nat.le_trans (by decide) gloas) before]
        rfl
      · unfold BeaconState.RegistryWithinLimit
        rw [validatorsA]
        exact holds.within
    have beforeGloas : fork < .glamsterdam := Nat.lt_of_not_le gloas
    -- The attestation steps keep what the deposits read.
    have indexA : attested.eth1DepositIndex = state.eth1DepositIndex := by
      rw [shaped]
      exact indexI
    have eth1A : ∀ before : fork < .hegota, attested.eth1Data before = state.eth1Data before := by
      rw [shaped]
      exact eth1I
    have pendingA : attested.pendingDeposits = state.pendingDeposits := by
      rw [shaped]
      exact pendingI
    have scoresA : InactivityScoresMatch attested := fun altair => by
      rw [shaped]
      show (input.inactivityScores altair).data.size = input.validators.data.size
      rw [scoresI, validatorsI]
      exact scores altair
    -- The deposit steps accept the deposits that are due, each with its proof.
    have before : fork < .hegota := Nat.lt_trans beforeGloas (by decide)
    have indexRoom := expectedDepositCount_index_lt (counted before)
    rw [indexI] at indexRoom
    obtain ⟨deposited, depositedOk, grownD⟩ := foldlM_processDeposit_exists_ok
      (config := config) (checks := checks) before increment
      (deposits := (block.body.deposits before).data.toList) (state := attested)
      (fun position inside => by
        rw [indexA, eth1A before]
        simpa using proven before position (by simpa using inside))
      (by rw [indexA]; simpa using indexRoom)
      (by rw [validatorsA]; simpa using registryRoom before)
      (fun electra => by rw [pendingA]; simpa using pendingRoom electra before)
      (fun preElectra => by
        have := balanceSum_le_stakeSum matchedA
        have := holdsA.funded
        have := depositRoom preElectra before
        omega)
      matchedA participationA scoresA
    -- The other operations are empty, so the operations are the attestation and deposit steps.
    have operated := processOperations_honestBlock (parentSlot := state.latestBlockHeader.slot)
      honestBlock counted attestedOk
      (fun pq => absurd (Nat.le_trans (by decide) pq) gloas) (fun _ => depositedOk)
      (fun later => absurd later gloas)
    obtain ⟨frameD, belowD⟩ := foldlM_processDeposit_kept depositedOk
    refine ⟨deposited, operated, frameD, belowD,
      foldlM_processDeposit_getTotalActiveBalance depositedOk, ?_⟩
    unfold BeaconState.RegistryWithinLimit
    have := registryRoom before
    rw [validatorsA] at grownD
    simp only [Array.length_toList] at grownD
    omega
  -- The deposits keep the flags of the registry before them.
  have keptFlags : ∀ current position,
      TargetFlagAt (recentParticipation attested altair current) position →
        TargetFlagAt (recentParticipation deposited altair current) position := by
    intro current position flag
    obtain ⟨flags, found, set⟩ := flag
    have sized := participationA altair
    have below : position < attested.validators.data.size := by
      have := (Array.getElem?_eq_some_iff.mp found).1
      unfold recentParticipation at this
      split at this <;> omega
    have same := belowD altair position below
    refine ⟨flags, ?_, set⟩
    unfold recentParticipation at found ⊢
    by_cases currentEpoch : current = true
    · rw [ite_eq_left currentEpoch] at found ⊢
      rw [same.2]
      exact found
    · rw [ite_eq_right currentEpoch] at found ⊢
      rw [same.1]
      exact found
  -- From PQ no sync aggregate follows the operations.
  by_cases during : .altair ≤ fork ∧ fork < .pq
  swap
  · refine ⟨deposited, attested, marked, ?_, keptFlags⟩
    simp only [processBlock, during, ↓reduceDIte, computed, operated, bind, Except.bind]
  -- The deposits keep the slot, the roots and the sync committee.
  have slotD : deposited.slot = state.slot := frameD.slot.trans slotA
  have rootsD : deposited.blockRoots = state.blockRoots := frameD.blockRoots.trans rootsA
  have syncD : deposited.currentSyncCommittee during = state.currentSyncCommittee during :=
    (processOperations_currentSyncCommittee during operated).trans
      (congrFun kept.syncCommittee during)
  -- The state is past its latest block, so the root of the slot before has a value.
  have rootedD : ∃ root,
      getBlockRootAtSlot deposited (Uint64.saturatingSub deposited.slot 1) = .ok root := by
    rw [getBlockRootAtSlot_congr slotD rootsD, slotD]
    have later := UInt64.lt_iff_toNat_lt.mp fresh
    have reach := roots.reach
    have two := roots.twoSlots
    have previousSlot := Uint64.toNat_saturatingSub state.slot 1
    rw [show (1 : UInt64).toNat = 1 from rfl] at previousSlot
    exact getBlockRootAtSlot_exists (by omega) (by omega) (by omega) (by omega)
  -- The reward reads the total active balance, which the deposits and attestations keep.
  have rewardedD : ∃ reward, syncParticipantReward deposited = .ok reward := by
    rw [BlockLedger.syncParticipantReward_congr (a := attested) totalD,
      BlockLedger.syncParticipantReward_congr (a := state) (by
        unfold getTotalActiveBalance getActiveValidatorIndicesChecked getTotalBalance
          getCurrentEpoch
        rw [validatorsA, slotA])]
    have slots : preset.SLOTS_PER_EPOCH ≠ 0 := fun zero => by
      have := roots.twoSlots
      rw [zero] at this
      simp at this
    exact syncParticipantReward_exists holds increment scaled incrementLe slots
      Uint64.ne_zero_of_neZero_toNat (by omega) (by omega)
  -- Each key of the sync committee stays the key of a validator, since the registry only grows.
  have keysD : ∀ pubkey ∈ (deposited.currentSyncCommittee during).value.pubkeys.toList,
      ∃ validator ∈ deposited.validators.data.toList, validator.pubkey = pubkey := by
    intro pubkey member
    rw [syncD] at member
    obtain ⟨validator, inside, keyed⟩ := syncKeys during pubkey member
    have listed : pubkey ∈ validatorKeys attested := by
      unfold validatorKeys
      rw [validatorsA]
      exact List.mem_map.mpr ⟨validator, inside, keyed⟩
    exact List.mem_map.mp (frameD.pubkeysPrefix.subset listed)
  obtain ⟨after, synced⟩ := processSyncAggregate_exists_of_empty (config := config)
    (checks := checks) during
    (honestBlock.syncBits during) (honestBlock.syncSignature during) rootedD rewardedD keysD
    withinD (frameD.balancesMatch matchedA)
  -- Some state `attested` has the property.
  refine ⟨after, attested, marked, ?_, ?_⟩
  · simp only [processBlock, during, and_self, ↓reduceDIte, processBlockAltair, computed, operated,
      synced, bind, Except.bind]
  -- The deposits keep the flags of the registry before them, and the sync aggregate every flag.
  · intro current position flag
    obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
    exact keptFlags current position flag

/-- The payments of a later state meet each bound that those of the first meet.

No pending payment of the later state weighs more than the one at its position in the first. -/
private theorem paymentRoom_of_le {state input : BeaconState preset fork} {budget : Nat}
    (lower : ∀ (gloas : .glamsterdam ≤ fork) (position : Nat)
      (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat),
      (input.builderPendingPayments gloas)[position].weight.toNat ≤
        (state.builderPendingPayments gloas)[position].weight.toNat)
    (paymentRoom : ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64) :
    ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (input.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64 := by
  intro gloas payment member
  obtain ⟨position, inside, rfl⟩ := List.getElem_of_mem member
  simp only [Vector.length_toList] at inside
  have bound := paymentRoom gloas (state.builderPendingPayments gloas).elements[position]
    (by simp)
  simp only [Vector.getElem_toList]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (lower gloas position inside) _) bound

/-- From Altair, the steps of an honest block with honest attestations pass. -/
theorem processBlock_honestBlock [LawfulSszType (BeaconBlockBody preset fork)]
    -- The sync committee is not empty, and `budget` and `scoreBound` are two bounds.
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] {budget scoreBound : Nat}
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {checks : SignatureChecks}
    (blsChecked : fork < .pq → checks.verify = Signatures.verify ∧
      checks.fastAggregateVerify = Signatures.fastAggregateVerify)
    -- The state at the slot, an honest set, a secret key per validator index and the block.
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    -- The encoding of a block body is lawful.
    {block : BeaconBlock preset fork}
    -- The engine `engine`.
    {engine : ExecutionEngine preset fork} {vrfSeed : Bytes32}
    -- The block is that of the proposer of the slot, built with its secret key on the state.
    (honestBlock : HonestBlock config state (key block.proposerIndex) vrfSeed block)
    -- The proposer and each honest validator hold the public keys of their secret keys.
    (registered : ∀ index ∈ insert block.proposerIndex honest, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- The public key of `validator` is that of the secret key of that index.
        (fork < .pq → validator.pubkey = Signatures.skToPk (key index)))
    -- The proposer is not slashed.
    (unslashed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.slashed = false)
    (committed : ∀ _ : .pq ≤ fork, ∀ validator,
      getValidator state block.proposerIndex = .ok validator →
        validator.vrfRoot = computeVrfRoot vrfSeed)
    (inTree : ∀ _ : .pq ≤ fork, state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- Before Heze the votes on the deposit contract leave room for one more in the period.
    (votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The voting period on the deposit contract fits in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Before Heze each deposit has a Merkle proof, an input, to the deposit root at its index.
    (proven : ∀ (before : fork < .hegota) (position : Nat)
      (inside : position < (block.body.deposits before).data.size), ∃ leaf,
        hashTreeRoot (block.body.deposits before).data[position].data = .ok leaf ∧
        isValidMerkleBranch leaf (block.body.deposits before).data[position].proof.toList
          (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
          ((state.eth1DepositIndex before).toNat + position)
          (state.eth1Data before).depositRoot = true)
    -- Before Heze the registry has room for each deposit.
    (registryRoom : ∀ before : fork < .hegota, state.validators.data.size +
      (block.body.deposits before).data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- From Electra and before Heze, the pending deposits have room for each deposit.
    (pendingRoom : ∀ (electra : .pectra ≤ fork) (before : fork < .hegota),
      (state.pendingDeposits electra).data.size + (block.body.deposits before).data.size ≤
        preset.PENDING_DEPOSITS_LIMIT.toNat)
    -- From Altair the inactivity scores hold one entry for each validator.
    (scores : InactivityScoresMatch state)
    -- From Gloas each count of the body fits the 256-bit word mixed into its root.
    (sized : .glamsterdam ≤ fork → SszType.Sized block.body)
    -- Before Gloas the execution part of the block passes after its header, an assumption.
    (executes : fork < .glamsterdam → ∀ headed, processBlockHeader state block = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config checks engine headed block.body bellatrix = .ok executed)
    -- From Gloas the withdrawals pass after the parent payload and the header, an assumption.
    (withdraws : ∀ (gloas : .glamsterdam ≤ fork) (parented headed : BeaconState preset fork),
      processParentExecutionPayload config checks state gloas block.body = .ok parented →
      processBlockHeader parented block = .ok headed → ∃ withdrawn,
        processWithdrawals headed (Nat.le_trans (by decide) gloas)
          (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    (noParentRequests : ∀ gloas : .glamsterdam ≤ fork, .pq ≤ fork →
      (block.body.parentExecutionRequests gloas).isEmpty gloas = true)
    -- Each key of the current sync committee is the key of a validator of the registry.
    (syncKeys : ∀ during : .altair ≤ fork ∧ fork < .pq,
      ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- The buffer of block roots reaches the first slot of the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas the buffer of block roots holds two epochs.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of the state plus the length of the buffer fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- One increment is at most the largest effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- The state is within the budget and the bound on inactivity scores.
    (holds : WithinBudget budget scoreBound state)
    -- Its lists of flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- From Gloas each pending payment of the builders plus the budget fits in 64 bits.
    (paymentRoom : ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64)
    -- The votes `votes`, each data with a committee index.
    {votes : List (AttestationData × CommitteeIndex)}
    -- The budget, a reward share per vote and 64 reward bounds per validator fit in 64 bits.
    (room : budget + votes.length * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- Before Electra the budget, the shares and the deposit amounts fit in 64 bits.
    (depositRoom : fork < .pectra → ∀ before : fork < .hegota, budget + votes.length *
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
        ((block.body.deposits before).data.toList.map (·.data.amount.toNat)).sum < 2 ^ 64)
    -- The target epoch of each vote is the previous or the current epoch.
    (recent : ∀ vote ∈ votes, vote.1.target.epoch = getPreviousEpoch state ∨
      vote.1.target.epoch = getCurrentEpoch state)
    -- The target epoch of each vote is the epoch of its slot.
    (slotEpoch : ∀ vote ∈ votes, vote.1.target.epoch = computeEpochAtSlot preset vote.1.slot)
    -- Each vote is of a slot before the slot of the state.
    (past : ∀ vote ∈ votes, vote.1.slot.toNat < state.slot.toNat)
    -- The least inclusion delay has passed since the slot of each vote.
    (early : ∀ vote ∈ votes, fork < .pq →
      vote.1.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    (earlyPq : ∀ vote ∈ votes, .pq ≤ fork →
      vote.1.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ state.slot.toNat)
    -- Before Deneb, the slot of the state is at most one epoch after the slot of each vote.
    (deadline : ∀ vote ∈ votes, fork < .dencun →
      state.slot.toNat ≤ vote.1.slot.toNat + preset.SLOTS_PER_EPOCH.toNat)
    -- The index of each vote follows the rule of its fork.
    (indexed : ∀ vote ∈ votes, if .glamsterdam ≤ fork then
        -- From Gloas a vote at its own slot has index 0.
        vote.1.index < 2 ∧ (isAttestationSameSlot state vote.1 = .ok true → vote.1.index = 0)
      -- Before Gloas the index is 0 from Electra, and the committee index before Electra.
      else vote.1.index = if .pectra ≤ fork then 0 else vote.2)
    -- The committee index of each vote is below the count of committees of a slot.
    (below : ∀ vote ∈ votes, vote.2 < getCommitteeCountPerSlot config state vote.1.target.epoch)
    -- The source of each vote is the justified checkpoint of the epoch of its target.
    (source : ∀ vote ∈ votes, vote.1.source =
      if vote.1.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The secret keys of the honest members of each committee do not sum to zero.
    (sum : ∀ vote ∈ votes, ∀ committee,
      getBeaconCommittee config state vote.1.slot vote.2 = .ok committee → fork < .pq →
        (((honestSigners honest committee).map key).map (·.val)).sum ≠ 0)
    -- The attestations of the block are, in order, the honest attestations of the votes.
    (built : List.Forall₂ (fun vote attestation =>
      honestAttestation config state honest key prover xmssKey xmssLeaf vote.1 vote.2
        = .ok attestation)
        votes block.body.attestations.data.toList)
    {aggregator merger : XMSSProver}
    (keyPairs : ∀ pq : .pq ≤ fork, ∀ vote ∈ votes, ∀ committee,
      getBeaconCommittee config state vote.1.slot vote.2 = .ok committee →
      ∀ index ∈ committee, index ∈ honest → ∃ validator,
        getValidator state index = .ok validator ∧ ∀ root,
          checks.xmss.verify validator.xmssPubkey root
            (prover.sign (xmssKey index pq) (xmssLeaf index vote.1.target.epoch pq) root) = true)
    (proves : .pq ≤ fork → aggregator.ProveCompleteOn checks.xmss)
    (merges : .pq ≤ fork → merger.MergeSoundOn checks.xmss)
    {proofs : List (AttestationProof preset)}
    (aggregated : ∀ pq : .pq ≤ fork, List.Forall₂ (fun vote proof =>
      honestAttestationProof pq config state honest key prover xmssKey xmssLeaf aggregator vote.1
        vote.2 = .ok proof) votes proofs)
    (merged : ∀ pq : .pq ≤ fork,
      getBlockProof merger proofs.toArray = .ok (block.body.proof pq)) :
    -- The block steps pass with the BLS checks.
    ∃ after, processBlock config checks engine state block = .ok after ∧
      -- If the state holds the target root of a vote for its first slot, the flags below hold.
      ∀ vote ∈ votes, getBlockRoot state vote.1.target.epoch = .ok vote.1.target.root →
        -- Each honest member of the committee of the vote holds the target flag of that epoch.
        ∀ committee, getBeaconCommittee config state vote.1.slot vote.2 = .ok committee →
          ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after altair
            (vote.1.target.epoch == getCurrentEpoch state)) index.toNat := by
  -- From Gloas the proposer builds its own payload, and the block carries no parent request.
  --
  -- Only a full parent can fail the withdrawals, since an empty one skips them.
  --
  -- A proved lemma gives the withdrawals under conditions on the state, some of them assumptions.
  --
  -- A vote at its own slot cannot see its payload, which is why its index is 0.
  --
  -- Attesters with no earlier flag in the epoch add their effective balances to a payment.
  --
  -- The payload vote reads the root of the slot before the vote, hence two epochs of roots.
  --
  -- The body needs a lawful encoding and its counts sized to have a root.
  --
  -- One increment at most the largest effective balance keeps the sync reward in 64 bits.
  obtain ⟨proposer, found, pubkey⟩ := registered block.proposerIndex (Finset.mem_insert_self _ _)
  have lengths : block.body.attestations.data.toList.length = votes.length :=
    built.length_eq.symm
  -- From PQ each attestation of the block is for a slot of the previous or the current epoch.
  have recentB : .pq ≤ fork → ∀ attestation ∈ block.body.attestations.data.toList,
      getPreviousEpoch state ≤ computeEpochAtSlot preset attestation.data.slot ∧
        computeEpochAtSlot preset attestation.data.slot ≤ getCurrentEpoch state := by
    intro pq attestation member
    obtain ⟨vote, voteMember, made⟩ := exists_mem_of_forall₂ built.flip member
    obtain ⟨-, -, -, sameData, -⟩ := honestAttestation_spec (Nat.le_trans (by decide) pq) made
    rw [sameData, ← slotEpoch vote voteMember]
    have := getPreviousEpoch_le state
    rcases recent vote voteMember with same | same <;> rw [same]
    · exact ⟨UInt64.le_refl _, this⟩
    · exact ⟨this, UInt64.le_refl _⟩
  obtain ⟨after, attested, marked, processed, carried⟩ := processBlock_honestBlock_of_attested
    altair apart blsChecked honestBlock ⟨proposer, found, pubkey, unslashed _ found⟩ committed
    inTree fresh votesRoom periodFits proven registryRoom pendingRoom scores sized executes
    withdraws noParentRequests syncKeys roots slotRoom increment scaled incrementLe holds
    participation (by rw [lengths]; exact room)
    (fun preElectra before => by rw [lengths]; exact depositRoom preElectra before)
    -- From PQ the proof merges the proofs of the parts, whose statements are those of the block.
    (fun pq other validatorsO slotO versionsO genesisO mixesO => by
      obtain ⟨groups, stated, proved, filled, proofsOf⟩ :=
        groups_of_honestAttestations pq (proves pq) (keyPairs pq) built (aggregated pq)
      refine processStark_of_groups pq (merges pq) stated proved filled
        (getBlockStatements_eq_of_kept apart pq validatorsO slotO versionsO genesisO mixesO
          (recentB pq)) ?_
      rw [proofsOf]
      exact merged pq)
    (fun attested => ∀ vote ∈ votes,
      getBlockRoot state vote.1.target.epoch = .ok vote.1.target.root →
        ∀ committee, getBeaconCommittee config state vote.1.slot vote.2 = .ok committee →
          ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation attested altair
            (vote.1.target.epoch == getCurrentEpoch state)) index.toNat)
    -- The steps before the operations keep every value that the attestations read.
    fun input kept proposerI => by
      have holdsI := kept.budget _ _ holds
      have slotI := kept.slot
      have validatorsI := kept.validators
      have currentI : getCurrentEpoch input = getCurrentEpoch state := by
        unfold getCurrentEpoch
        rw [slotI]
      have previousI : getPreviousEpoch input = getPreviousEpoch state := by
        unfold getPreviousEpoch
        rw [currentI]
      -- The registry holds the proposer, so it is not empty.
      have proposerInside : block.proposerIndex.toNat < state.validators.data.size := by
        unfold getValidator at found
        split at found
        · rename_i located
          exact (Array.getElem?_eq_some_iff.mp located).1
        · cases found
      -- Each vote is for a slot of the previous or the current epoch.
      have bounds : ∀ vote ∈ votes,
          getPreviousEpoch state ≤ computeEpochAtSlot preset vote.1.slot ∧
            computeEpochAtSlot preset vote.1.slot ≤ getCurrentEpoch state := by
        intro vote member
        rw [← slotEpoch vote member]
        have := getPreviousEpoch_le state
        rcases recent vote member with same | same <;> rw [same]
        · exact ⟨UInt64.le_refl _, this⟩
        · exact ⟨this, UInt64.le_refl _⟩
      -- The committees of each vote are the same on both states.
      have committeesI : ∀ vote ∈ votes, ∀ index,
          getBeaconCommittee config input vote.1.slot index =
            getBeaconCommittee config state vote.1.slot index :=
        fun vote member index =>
          kept.committees _ (bounds vote member).1 (bounds vote member).2 _ index rfl
      -- The honest attestations built on the state are those built on the input state.
      have builtI : List.Forall₂ (fun vote attestation =>
          honestAttestation config input honest key prover xmssKey xmssLeaf vote.1 vote.2
            = .ok attestation)
            votes block.body.attestations.data.toList :=
        forall₂_imp_of_mem built fun vote _ member made => by
          rw [honestAttestation_eq_of_kept kept (bounds vote member).1 (bounds vote member).2]
          exact made
      have participationI : ParticipationMatches input := fun altair => by
        rw [kept.previousParticipation, kept.currentParticipation, validatorsI]
        exact participation altair
      -- The attestation steps accept them on the input state, which reads the same values.
      obtain ⟨attested, attestedOk, flagged⟩ := foldlM_processAttestation_honestAttestation
        (state := input) altair (honest := honest) (key := key)
        state.latestBlockHeader.slot roots gloasRoots (by rw [slotI]; exact slotRoom) increment
        scaled holdsI participationI (paymentRoom_of_le kept.payments paymentRoom)
        (by rw [validatorsI]; exact room)
        (fun vote member => by rw [previousI, currentI]; exact recent vote member) slotEpoch
        (fun vote member => by rw [slotI]; exact past vote member)
        (fun vote member before => by rw [slotI]; exact early vote member before)
        (fun vote member pq => by rw [slotI]; exact earlyPq vote member pq)
        (fun vote member => by rw [slotI]; exact deadline vote member)
        (fun vote member => by
          rw [isAttestationSameSlot_congr kept.slot kept.blockRoots]
          exact indexed vote member)
        (fun vote member => by
          unfold getCommitteeCountPerSlot getActiveValidatorIndices
          rw [validatorsI]
          exact below vote member)
        (fun vote member => by
          rw [currentI, kept.currentJustified, kept.previousJustified]
          exact source vote member)
        (fun index member => by
          unfold getValidator
          rw [validatorsI]
          exact registered index (Finset.mem_insert_of_mem member))
        (fun vote member committee => by
          rw [committeesI vote member]
          exact sum vote member committee)
        ⟨block.proposerIndex, proposerI, by rw [validatorsI]; exact proposerInside⟩ builtI
      refine ⟨attested, attestedOk, fun vote member rooted committee committeeOk index inside
        honestIndex => ?_⟩
      have flag := flagged vote member
        (by simp only [getBlockRoot, getBlockRootAtSlot_congr slotI kept.blockRoots]; exact rooted)
        committee (by rw [committeesI vote member]; exact committeeOk) index inside honestIndex
      rw [currentI] at flag
      exact flag
  -- The deposit steps accept the deposits, and keep the flags that the attestations set.
  exact ⟨after, processed, fun vote member rooted committee committeeOk index inside honestIndex =>
    carried _ _ (marked vote member rooted committee committeeOk index inside honestIndex)⟩

/-- From Electra, the steps of an honest block with honest slot aggregates pass. -/
theorem processBlock_honestBlock_honestSlotAggregate [LawfulSszType (BeaconBlockBody preset fork)]
    -- The sync committee is not empty, and `budget` and `scoreBound` are two bounds.
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] {budget scoreBound : Nat}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {checks : SignatureChecks}
    (blsChecked : fork < .pq → checks.verify = Signatures.verify ∧
      checks.fastAggregateVerify = Signatures.fastAggregateVerify)
    -- The state at the slot, an honest set, a secret key per validator index and the block.
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex}
    {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    -- The encoding of a block body is lawful.
    {block : BeaconBlock preset fork}
    -- The engine `engine`.
    {engine : ExecutionEngine preset fork} {vrfSeed : Bytes32}
    -- The block is that of the proposer of the slot, built with its secret key on the state.
    (honestBlock : HonestBlock config state (key block.proposerIndex) vrfSeed block)
    -- The proposer and each honest validator hold the public keys of their secret keys.
    (registered : ∀ index ∈ insert block.proposerIndex honest, ∃ validator,
      -- The registry holds a validator `validator` at that index.
      getValidator state index = .ok validator ∧
        -- The public key of `validator` is that of the secret key of that index.
        (fork < .pq → validator.pubkey = Signatures.skToPk (key index)))
    -- The proposer is not slashed.
    (unslashed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.slashed = false)
    (committed : ∀ _ : .pq ≤ fork, ∀ validator,
      getValidator state block.proposerIndex = .ok validator →
        validator.vrfRoot = computeVrfRoot vrfSeed)
    (inTree : ∀ _ : .pq ≤ fork, state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- Before Heze the votes on the deposit contract leave room for one more in the period.
    (votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The voting period on the deposit contract fits in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Before Heze each deposit has a Merkle proof, an input, to the deposit root at its index.
    (proven : ∀ (before : fork < .hegota) (position : Nat)
      (inside : position < (block.body.deposits before).data.size), ∃ leaf,
        hashTreeRoot (block.body.deposits before).data[position].data = .ok leaf ∧
        isValidMerkleBranch leaf (block.body.deposits before).data[position].proof.toList
          (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
          ((state.eth1DepositIndex before).toNat + position)
          (state.eth1Data before).depositRoot = true)
    -- Before Heze the registry has room for each deposit.
    (registryRoom : ∀ before : fork < .hegota, state.validators.data.size +
      (block.body.deposits before).data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- Before Heze the pending deposits have room for each deposit.
    (pendingRoom : ∀ before : fork < .hegota,
      (state.pendingDeposits electra).data.size + (block.body.deposits before).data.size ≤
        preset.PENDING_DEPOSITS_LIMIT.toNat)
    -- From Altair the inactivity scores hold one entry for each validator.
    (scores : InactivityScoresMatch state)
    -- From Gloas each count of the body fits the 256-bit word mixed into its root.
    (sized : .glamsterdam ≤ fork → SszType.Sized block.body)
    -- Before Gloas the execution part of the block passes after its header, an assumption.
    (executes : fork < .glamsterdam → ∀ headed, processBlockHeader state block = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config checks engine headed block.body bellatrix = .ok executed)
    -- From Gloas the withdrawals pass after the parent payload and the header, an assumption.
    (withdraws : ∀ (gloas : .glamsterdam ≤ fork) (parented headed : BeaconState preset fork),
      processParentExecutionPayload config checks state gloas block.body = .ok parented →
      processBlockHeader parented block = .ok headed → ∃ withdrawn,
        processWithdrawals headed (Nat.le_trans (by decide) gloas)
          (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    (noParentRequests : ∀ gloas : .glamsterdam ≤ fork, .pq ≤ fork →
      (block.body.parentExecutionRequests gloas).isEmpty gloas = true)
    -- Each key of the current sync committee is the key of a validator of the registry.
    (syncKeys : ∀ during : .altair ≤ fork ∧ fork < .pq,
      ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- The buffer of block roots reaches the first slot of the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas the buffer of block roots holds two epochs.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of the state plus the length of the buffer fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- One increment is at most the largest effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- The state is within the budget and the bound on inactivity scores.
    (holds : WithinBudget budget scoreBound state)
    -- Its lists of flags have one entry for each validator.
    (participation : ParticipationMatches state)
    -- From Gloas each pending payment of the builders plus the budget fits in 64 bits.
    (paymentRoom : ∀ gloas : .glamsterdam ≤ fork,
      ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
        payment.weight.toNat + budget < 2 ^ 64)
    -- The data list `datas`.
    {datas : List AttestationData}
    -- The budget, a share per aggregate and 64 reward bounds per validator fit in 64 bits.
    (room : budget + datas.length * (state.validators.data.size *
      (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The target epoch of each data is the previous or the current epoch.
    (recent : ∀ data ∈ datas, data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    -- The target epoch of each data is the epoch of its slot.
    (slotEpoch : ∀ data ∈ datas, data.target.epoch = computeEpochAtSlot preset data.slot)
    -- Each data is of a slot before the slot of the state.
    (past : ∀ data ∈ datas, data.slot.toNat < state.slot.toNat)
    -- The least inclusion delay has passed since the slot of each data.
    (early : ∀ data ∈ datas, fork < .pq →
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    (earlyPq : ∀ data ∈ datas, .pq ≤ fork →
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ state.slot.toNat)
    -- The index of each data follows the rule of its fork.
    (indexed : ∀ data ∈ datas, if .glamsterdam ≤ fork then
        -- From Gloas the index is below 2.
        data.index < 2 ∧
          -- From Gloas a vote at its own slot has index 0.
          (isAttestationSameSlot state data = .ok true → data.index = 0)
        -- Before Gloas the index is 0.
      else data.index = 0)
    -- The active validators times the committees of each epoch fit in 64 bits.
    (shuffleRoom : ∀ data ∈ datas, (getActiveValidatorIndices state data.target.epoch).length *
      ((getCommitteeCountPerSlot config state data.target.epoch).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The source of each data is the justified checkpoint of the epoch of its target.
    (source : ∀ data ∈ datas, data.source =
      if data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The secret keys of the honest members of the committees of each slot do not sum to zero.
    (sum : ∀ data ∈ datas, ∀ committees, (List.range
        (getCommitteeCountPerSlot config state data.target.epoch).toNat).mapM
      (fun position => getBeaconCommittee config state data.slot position.toUInt64) =
        .ok committees → fork < .pq →
        (((committees.flatMap (honestSigners honest)).map key).map (·.val)).sum ≠ 0)
    -- The attestations of the block are, in order, the honest aggregates of the data.
    (built : List.Forall₂ (fun data attestation =>
      honestSlotAggregate electra config state honest key prover xmssKey xmssLeaf data
        = .ok attestation)
        datas block.body.attestations.data.toList)
    {aggregator merger : XMSSProver}
    (keyPairs : ∀ pq : .pq ≤ fork, ∀ data ∈ datas, ∀ committeeIndex committee,
      committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) →
      getBeaconCommittee config state data.slot committeeIndex = .ok committee →
      ∀ index ∈ committee, index ∈ honest → ∃ validator,
        getValidator state index = .ok validator ∧ ∀ root,
          checks.xmss.verify validator.xmssPubkey root
            (prover.sign (xmssKey index pq) (xmssLeaf index data.target.epoch pq) root) = true)
    (proves : .pq ≤ fork → aggregator.ProveCompleteOn checks.xmss)
    (merges : .pq ≤ fork → merger.MergeSoundOn checks.xmss)
    {proofs : List (List (AttestationProof preset))}
    (aggregated : ∀ pq : .pq ≤ fork, List.Forall₂ (fun data slotProofs =>
      honestSlotProofs pq config state honest key prover xmssKey xmssLeaf aggregator data =
        .ok slotProofs) datas proofs)
    (merged : ∀ pq : .pq ≤ fork,
      getBlockProof merger proofs.flatten.toArray = .ok (block.body.proof pq)) :
    -- The block steps pass with the BLS checks.
    ∃ after, processBlock config checks engine state block = .ok after ∧
      -- If the state holds the target root of a data for its first slot, the flags below hold.
      ∀ data ∈ datas, getBlockRoot state data.target.epoch = .ok data.target.root →
        -- Take a committee of the slot of the data, at an index below the count per slot.
        ∀ committeeIndex committee,
          committeeIndex < getCommitteeCountPerSlot config state data.target.epoch →
          getBeaconCommittee config state data.slot committeeIndex = .ok committee →
            -- Each honest member of that committee then holds the timely target flag.
            ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after
              (Nat.le_trans (by decide) electra) (data.target.epoch == getCurrentEpoch state))
                index.toNat := by
  -- From Gloas the proposer builds its own payload, and the block carries no parent request.
  --
  -- Only a full parent can fail the withdrawals, since an empty one skips them.
  --
  -- A proved lemma gives the withdrawals under conditions on the state, some of them assumptions.
  --
  -- A vote at its own slot cannot see its payload, which is why its index is 0.
  --
  -- Attesters with no earlier flag in the epoch add their effective balances to a payment.
  --
  -- The payload vote reads the root of the slot before the vote, hence two epochs of roots.
  --
  -- The body needs a lawful encoding and its counts sized to have a root.
  --
  -- One increment at most the largest effective balance keeps the sync reward in 64 bits.
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  obtain ⟨proposer, found, pubkey⟩ := registered block.proposerIndex (Finset.mem_insert_self _ _)
  have lengths : block.body.attestations.data.toList.length = datas.length :=
    built.length_eq.symm
  -- From PQ each aggregate of the block is for a slot of the previous or the current epoch.
  have recentB : .pq ≤ fork → ∀ attestation ∈ block.body.attestations.data.toList,
      getPreviousEpoch state ≤ computeEpochAtSlot preset attestation.data.slot ∧
        computeEpochAtSlot preset attestation.data.slot ≤ getCurrentEpoch state := by
    intro _ attestation member
    obtain ⟨data, dataMember, made⟩ := exists_mem_of_forall₂ built.flip member
    rw [(honestSlotAggregate_signers electra made).1, ← slotEpoch data dataMember]
    have := getPreviousEpoch_le state
    rcases recent data dataMember with same | same <;> rw [same]
    · exact ⟨UInt64.le_refl _, this⟩
    · exact ⟨this, UInt64.le_refl _⟩
  obtain ⟨after, attested, marked, processed, carried⟩ := processBlock_honestBlock_of_attested
    altair apart blsChecked honestBlock ⟨proposer, found, pubkey, unslashed _ found⟩ committed
    inTree fresh votesRoom periodFits proven registryRoom (fun _ before => pendingRoom before)
    scores sized executes withdraws noParentRequests syncKeys roots slotRoom increment scaled
    incrementLe holds participation (by rw [lengths]; exact room)
    (fun preElectra => absurd electra (Nat.not_le_of_lt preElectra))
    -- From PQ the proof merges the proofs of the parts, whose statements are those of the block.
    (fun pq other validatorsO slotO versionsO genesisO mixesO => by
      exact processStark_of_honestSlotAggregates electra pq (proves pq) (merges pq) (keyPairs pq)
        built (aggregated pq)
        (getBlockStatements_eq_of_kept apart pq validatorsO slotO versionsO genesisO mixesO
          (recentB pq)) (merged pq))
    (fun attested => ∀ data ∈ datas,
      getBlockRoot state data.target.epoch = .ok data.target.root →
        ∀ committeeIndex committee,
          committeeIndex < getCommitteeCountPerSlot config state data.target.epoch →
          getBeaconCommittee config state data.slot committeeIndex = .ok committee →
            ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation attested
              altair (data.target.epoch == getCurrentEpoch state)) index.toNat)
    fun input kept proposerI => by
      have holdsI := kept.budget _ _ holds
      have slotI := kept.slot
      have validatorsI := kept.validators
      have currentI : getCurrentEpoch input = getCurrentEpoch state := by
        unfold getCurrentEpoch
        rw [slotI]
      have previousI : getPreviousEpoch input = getPreviousEpoch state := by
        unfold getPreviousEpoch
        rw [currentI]
      -- The registry holds the proposer, so it is not empty.
      have proposerInside : block.proposerIndex.toNat < state.validators.data.size := by
        unfold getValidator at found
        split at found
        · rename_i located
          exact (Array.getElem?_eq_some_iff.mp located).1
        · cases found
      -- Each aggregate is for a slot of the previous or the current epoch.
      have bounds : ∀ data ∈ datas,
          getPreviousEpoch state ≤ computeEpochAtSlot preset data.slot ∧
            computeEpochAtSlot preset data.slot ≤ getCurrentEpoch state := by
        intro data member
        rw [← slotEpoch data member]
        have := getPreviousEpoch_le state
        rcases recent data member with same | same <;> rw [same]
        · exact ⟨UInt64.le_refl _, this⟩
        · exact ⟨this, UInt64.le_refl _⟩
      -- The committees of each slot, and their count, are the same on both states.
      have committeesI : ∀ data ∈ datas, ∀ index,
          getBeaconCommittee config input data.slot index =
            getBeaconCommittee config state data.slot index :=
        fun data member index =>
          kept.committees _ (bounds data member).1 (bounds data member).2 _ index rfl
      have activeI : ∀ epoch,
          getActiveValidatorIndices input epoch = getActiveValidatorIndices state epoch := by
        intro epoch
        unfold getActiveValidatorIndices
        rw [validatorsI]
      have countI : ∀ epoch,
          getCommitteeCountPerSlot config input epoch =
            getCommitteeCountPerSlot config state epoch := by
        intro epoch
        unfold getCommitteeCountPerSlot
        rw [activeI]
      -- The honest aggregates built on the state are those built on the input state.
      have builtI : List.Forall₂ (fun data attestation =>
          honestSlotAggregate electra config input honest key prover xmssKey xmssLeaf data
            = .ok attestation)
            datas block.body.attestations.data.toList :=
        forall₂_imp_of_mem built fun data _ member made => by
          rw [honestSlotAggregate_eq_of_kept electra kept (bounds data member).1
            (bounds data member).2]
          exact made
      have participationI : ParticipationMatches input := fun altair => by
        rw [kept.previousParticipation, kept.currentParticipation, validatorsI]
        exact participation altair
      -- The attestation steps accept them on the input state, which reads the same values.
      obtain ⟨attested, attestedOk, flagged⟩ := foldlM_processAttestation_honestSlotAggregate
        (state := input) electra (honest := honest) (key := key)
        state.latestBlockHeader.slot roots gloasRoots (by rw [slotI]; exact slotRoom) increment
        scaled holdsI participationI (paymentRoom_of_le kept.payments paymentRoom)
        (by rw [validatorsI]; exact room)
        (fun data member => by rw [previousI, currentI]; exact recent data member) slotEpoch
        (fun data member => by rw [slotI]; exact past data member)
        (fun data member before => by rw [slotI]; exact early data member before)
        (fun data member pq => by rw [slotI]; exact earlyPq data member pq)
        (fun data member => by
          rw [isAttestationSameSlot_congr kept.slot kept.blockRoots]
          exact indexed data member)
        (fun data member => by rw [activeI, countI]; exact shuffleRoom data member)
        (fun data member => by
          rw [currentI, kept.currentJustified, kept.previousJustified]
          exact source data member)
        (fun index member => by
          unfold getValidator
          rw [validatorsI]
          exact registered index (Finset.mem_insert_of_mem member))
        (fun data member committees committeesOk => by
          rw [countI] at committeesOk
          simp only [committeesI data member] at committeesOk
          exact sum data member committees committeesOk)
        ⟨block.proposerIndex, proposerI, by rw [validatorsI]; exact proposerInside⟩ builtI
      refine ⟨attested, attestedOk, fun data member rooted committeeIndex committee below
        committeeOk index inside honestIndex => ?_⟩
      have flag := flagged data member
        (by simp only [getBlockRoot, getBlockRootAtSlot_congr slotI kept.blockRoots]; exact rooted)
        committeeIndex committee (by rw [countI]; exact below)
        (by rw [committeesI data member]; exact committeeOk) index inside honestIndex
      rw [currentI] at flag
      exact flag
  exact ⟨after, processed, fun data member rooted committeeIndex committee below committeeOk index
    inside honestIndex => carried _ _
      (marked data member rooted committeeIndex committee below committeeOk index inside
        honestIndex)⟩

/-- From Heze the steps of a self-built block before its operations pass after a parent payload.

Their state reads the recent committees and the proof statements of the state before the block.

The budget rises by the deposits of the block, and no pending payment gains weight. -/
private theorem operationsInput_of_parentRequests [LawfulSszType (BeaconBlockBody preset fork)]
    -- The fork is Heze or later.
    {budget scoreBound : Nat} (heze : .hegota ≤ fork)
    -- The reveal leaves the seed mixes of the current and previous epochs unchanged.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The checks, the states before and after the parent step, and the block inputs.
    {checks : SignatureChecks} {state parented : BeaconState preset fork}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork}
    -- The fork has the parent payload step.
    {gloas : .glamsterdam ≤ fork}
    -- The proposer builds its own payload and carries the requests of the chosen parent.
    (honestBlock : HonestBlockWithRequests config state key vrfSeed block)
    -- Before PQ the reveal check uses BLS.
    (blsChecked : fork < .pq → checks.verify = Signatures.verify)
    -- The proposer is unslashed and owns the signing key or the committed VRF tree.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.slashed = false ∧
      (fork < .pq → validator.pubkey = Signatures.skToPk key) ∧
      (.pq ≤ fork → validator.vrfRoot = computeVrfRoot vrfSeed))
    -- From PQ the slot lies in the VRF tree.
    (inTree : .pq ≤ fork → state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The state holds no block at its slot yet, and the body has a root.
    (fresh : state.latestBlockHeader.slot < state.slot) (sized : SszType.Sized block.body)
    -- The parent payload passes on the state before the block, an assumption.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The withdrawals pass after it and after the header, an assumption too.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
      processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    -- A switch to compounding credentials needs the activation balance within the largest one.
    (caps : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The budget raised by the deposits of the block fits in 64 bits.
    (fits : budget + blockDepositAmount block.body < 2 ^ 64)
    -- The budget covers the least exit churn.
    (minChurn : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    -- The budget covers one increment.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget)
    -- The state meets the budget and score bounds, and its flags match the registry.
    (holds : WithinBudget budget scoreBound state) (participation : ParticipationMatches state)
    -- Each pending weight plus the raised budget fits in 64 bits.
    (paymentRoom : ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
      payment.weight.toNat + (budget + blockDepositAmount block.body) < 2 ^ 64) :
    -- The steps before the operations pass, with a state `input` that names the proposer.
    ∃ input, stateBeforeOperations config checks engine state block = .ok input ∧
      getBeaconProposerIndex input = .ok block.proposerIndex ∧
      -- It reads what the attestations read as the state after the parent payload does.
      AttestationReadsKept config parented input ∧
      -- It has the slot, the roots, the fork data and the checkpoints of the state.
      input.slot = state.slot ∧ input.blockRoots = state.blockRoots ∧
      input.forkVersions = state.forkVersions ∧
      input.genesisValidatorsRoot = state.genesisValidatorsRoot ∧
      input.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint ∧
      input.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint ∧
      -- The registry keeps its size and each validator keeps its BLS key at its index.
      input.validators.data.size = state.validators.data.size ∧
      (∀ index validator, getValidator state index = .ok validator →
        ∃ new, getValidator input index = .ok new ∧ new.pubkey = validator.pubkey) ∧
      -- It meets the raised budget, its flags match, and its payments have room.
      WithinBudget (budget + blockDepositAmount block.body) scoreBound input ∧
      ParticipationMatches input ∧
      (∀ gloas' : .glamsterdam ≤ fork,
        ∀ payment ∈ (input.builderPendingPayments gloas').elements.toList,
          payment.weight.toNat + (budget + blockDepositAmount block.body) < 2 ^ 64) ∧
      -- It has the active validators and the committees of the recent epochs of the state.
      (∀ epoch, getPreviousEpoch state ≤ epoch → epoch ≤ getCurrentEpoch state →
        getActiveValidatorIndices input epoch = getActiveValidatorIndices state epoch ∧
          getActiveValidatorIndicesChecked input epoch =
            getActiveValidatorIndicesChecked state epoch ∧
          CommitteesKept config epoch state input) ∧
      -- From PQ, a state that agrees with it gives the statements of the state before the block.
      (∀ (pq : .pq ≤ fork) (other : BeaconState preset fork), other.slot = input.slot →
        other.forkVersions = input.forkVersions →
        other.genesisValidatorsRoot = input.genesisValidatorsRoot →
        other.randaoMixes = input.randaoMixes → other.validators = input.validators →
        (∀ attestation ∈ block.body.attestations.data.toList,
          getPreviousEpoch state ≤ computeEpochAtSlot preset attestation.data.slot ∧
            computeEpochAtSlot preset attestation.data.slot ≤ getCurrentEpoch state) →
        getBlockStatements config other block.body pq =
          getBlockStatements config state block.body pq) := by
  obtain ⟨input, computed, proposerI, kept, mixesI⟩ :=
    stateBeforeOperations_honestBlockWithRequests (engine := engine) heze apart honestBlock
      blsChecked owned inTree fresh sized paid withdraws
  -- The parent payload keeps the budget, raised by the deposits, and the activity.
  obtain ⟨holdsP, participationP, sizeP, paymentsP⟩ :=
    processParentExecutionPayload_withinBudget caps fits minChurn incrementLe holds participation
      paid
  have activeP := (stepKeeps_processParentExecutionPayload paid).2.2
  have inputsP := payloadInputs_processParentExecutionPayload paid
  have frameP := frame_processParentExecutionPayload paid
  have recordsP := signingRecordsKept_processParentExecutionPayload paid
  have slotP : parented.slot = state.slot := inputsP.slot
  have currentP : getCurrentEpoch parented = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slotP]
  have previousP : getPreviousEpoch parented = getPreviousEpoch state := by
    unfold getPreviousEpoch
    rw [currentP]
  have sizeI : input.validators.data.size = state.validators.data.size := by
    rw [kept.validators]
    exact sizeP
  -- The payload keeps the activity up to the fixed epoch, and the later steps keep the registry.
  --
  -- So the active indices of the recent epochs are kept.
  have activeI : ∀ epoch, getPreviousEpoch state ≤ epoch → epoch ≤ getCurrentEpoch state →
      getActiveValidatorIndices input epoch = getActiveValidatorIndices state epoch ∧
        getActiveValidatorIndicesChecked input epoch =
          getActiveValidatorIndicesChecked state epoch := by
    intro epoch _ high
    have le : epoch ≤ activityFixedEpoch state :=
      UInt64.le_trans high (getCurrentEpoch_le_activityFixedEpoch state)
    refine ⟨?_, ?_⟩
    · rw [← activeP.getActiveValidatorIndices_eq le]
      unfold getActiveValidatorIndices
      rw [kept.validators]
    · rw [← activeP.getActiveValidatorIndicesChecked_eq le]
      unfold getActiveValidatorIndicesChecked
      rw [kept.validators]
  -- The requests keep each signing record, and the later steps keep the registry.
  have recordsI : SigningRecordsKept state input := fun position old atState => by
    rw [kept.validators]
    exact recordsP position old atState
  refine ⟨input, computed, proposerI, kept, kept.slot.trans slotP,
    kept.blockRoots.trans frameP.blockRoots, kept.forkVersions.trans frameP.forkVersions,
    kept.genesisValidatorsRoot.trans frameP.genesisValidatorsRoot,
    kept.currentJustified.trans frameP.currentJustified,
    kept.previousJustified.trans frameP.previousJustified, sizeI, ?_,
    kept.budget _ _ holdsP, ?_, ?_, fun epoch low high => ⟨(activeI epoch low high).1,
      (activeI epoch low high).2, ?_⟩, ?_⟩
  · -- An exit or a switch of credentials may change the record but keeps the BLS key.
    intro index validator found
    obtain ⟨new, newOk, sameKey⟩ := validators_getElem?_of_validatorKeys_prefix
      frameP.pubkeysPrefix (getValidator_eq_ok_iff.mp found)
    rw [getValidator_of_validators_eq kept.validators]
    exact ⟨new, getValidator_eq_ok_iff.mpr newOk, sameKey⟩
  · intro altair
    rw [kept.previousParticipation, kept.currentParticipation, kept.validators]
    exact participationP altair
  -- No pending payment gains weight from the state before the block.
  · exact paymentRoom_of_le
      (fun gloas' position inside => Nat.le_trans (kept.payments gloas' position inside)
        (paymentsP position inside))
      (fun _ => paymentRoom)
  -- The committees of the recent epochs are kept too, with the seeds that the payload keeps.
  · have le : epoch ≤ activityFixedEpoch state :=
      UInt64.le_trans high (getCurrentEpoch_le_activityFixedEpoch state)
    have paidCommittees : CommitteesKept config epoch state parented :=
      CommitteesKept.of_seed Iff.rfl (activeP.getActiveValidatorIndicesChecked_eq le)
        (by unfold getSeed getRandaoMix; rw [inputsP.randaoMixes])
    exact paidCommittees.trans
      (kept.committees epoch (by rw [previousP]; exact low) (by rw [currentP]; exact high))
  -- From PQ the proof reads the same shuffles and leanXMSS keys.
  · intro pq other slotO versionsO genesisO mixesO validatorsO recent
    refine getBlockStatements_eq_of_xmssPubkeys apart pq
      (slotO.trans (kept.slot.trans slotP))
      (versionsO.trans (kept.forkVersions.trans frameP.forkVersions))
      (genesisO.trans (kept.genesisValidatorsRoot.trans frameP.genesisValidatorsRoot))
      (fun mix far => ?_) (fun epoch low high => ?_) (fun position => ?_) recent
    · show readCircular other.randaoMixes.elements mix = _
      rw [mixesO, mixesI mix (by rw [currentP]; exact far), inputsP.randaoMixes]
    · have unchecked : getActiveValidatorIndices other epoch =
          getActiveValidatorIndices input epoch := by
        unfold getActiveValidatorIndices
        rw [validatorsO]
      have checked : getActiveValidatorIndicesChecked other epoch =
          getActiveValidatorIndicesChecked input epoch := by
        unfold getActiveValidatorIndicesChecked
        rw [validatorsO]
      rw [unchecked, checked]
      exact activeI epoch low high
    · rw [validatorsO]
      cases atState : state.validators.data[position]? with
      | none =>
        rw [Array.getElem?_eq_none_iff.mpr
          (by rw [sizeI]; exact Array.getElem?_eq_none_iff.mp atState)]
      | some old =>
        obtain ⟨new, newOk, -, -, keyEq⟩ := recordsI position old atState
        rw [newOk]
        exact congrArg some keyEq

/-- A self-built block passes after its attestations, and its last step keeps their flags. -/
private theorem processBlock_of_parentAttestations [LawfulSszType (BeaconBlockBody preset fork)]
    -- The states before and after the parent step, before operations and after attestations.
    {state parented input attested : BeaconState preset fork} {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {key : Signatures.SecretKey} {vrfSeed : Bytes32} {budget scoreBound : Nat}
    -- The fork has the parent payload step.
    {gloas : .glamsterdam ≤ fork}
    -- The proposer builds its own payload.
    (honestBlock : HonestBlockWithRequests config state key vrfSeed block)
    -- The parent payload passes with the requests in the body.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The previous slot exists and an epoch has at least two slots.
    (fresh : state.latestBlockHeader.slot < state.slot) (roots : preset.RootsReachPreviousEpoch)
    -- The effective balance increment is positive.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The product with the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The steps before the operations pass.
    (computed : stateBeforeOperations config checks engine state block = .ok input)
    -- Those steps keep every value that the attestations and the sync step read.
    (kept : AttestationReadsKept config parented input)
    -- The state meets the budget and the registry is nonempty.
    (holds : WithinBudget budget scoreBound input) (positive : 0 < input.validators.data.size)
    -- The raised budget leaves room for the sync reward.
    (room : budget + input.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- Before PQ the sync committee is nonempty and its keys belong to the registry.
    (sync : ∀ during : .altair ≤ fork ∧ fork < .pq,
      NeZero preset.SYNC_COMMITTEE_SIZE.toNat ∧
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance ∧
      ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- The attestations pass with the checks of the run.
    (attestedOk : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · state.latestBlockHeader.slot ·) input = .ok attested)
    -- From PQ the block proof passes on the state after them.
    (stark : ∀ pq : .pq ≤ fork, processStark config checks attested block.body pq = .ok ()) :
    -- The block passes and both sets of flags remain unchanged.
    ∃ after, processBlock config checks engine state block = .ok after ∧
      ∀ current, recentParticipation after (Nat.le_trans (by decide) gloas) current =
        recentParticipation attested (Nat.le_trans (by decide) gloas) current := by
  have operated := processOperationsGloas_honest gloas honestBlock attestedOk stark
  by_cases during : .altair ≤ fork ∧ fork < .pq
  swap
  · refine ⟨attested, ?_, fun _ => rfl⟩
    simp only [processBlock, during, ↓reduceDIte, computed, operated, bind, Except.bind]
  -- At Heze the empty sync aggregate still reads the previous root and the validator keys.
  obtain ⟨members, cap, keys⟩ := sync during
  obtain ⟨_, _, _, _, attestedEq⟩ := foldlM_processAttestation_shape during.1 attestedOk
  have frameP := frame_processParentExecutionPayload paid
  have slotP := (payloadInputs_processParentExecutionPayload paid).slot
  have slotA : attested.slot = state.slot := by rw [attestedEq]; exact kept.slot.trans slotP
  have rootsA : attested.blockRoots = state.blockRoots := by
    rw [attestedEq]
    exact kept.blockRoots.trans frameP.blockRoots
  have validatorsA : attested.validators = input.validators := by rw [attestedEq]
  have rooted : ∃ root,
      getBlockRootAtSlot attested (Uint64.saturatingSub attested.slot 1) = .ok root := by
    rw [getBlockRootAtSlot_congr slotA rootsA, slotA]
    have prev : Uint64.saturatingSub state.slot 1 = state.slot - 1 := by
      have one : 1 ≤ state.slot :=
        UInt64.le_iff_toNat_le.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _)
          (UInt64.lt_iff_toNat_lt.mp fresh))
      exact UInt64.toNat_inj.mp ((Uint64.toNat_saturatingSub _ _).trans
        (UInt64.toNat_sub_of_le _ _ one).symm)
    rw [prev]
    exact ⟨_, honestBlock.bidParentRoot gloas⟩
  have keysA : ∀ k ∈ (attested.currentSyncCommittee during).value.pubkeys.toList,
      ∃ validator ∈ attested.validators.data.toList, validator.pubkey = k := by
    intro k member
    rw [processOperations_currentSyncCommittee during operated, kept.syncCommittee,
      processParentExecutionPayload_currentSyncCommittee during paid] at member
    rw [validatorsA, kept.validators]
    exact List.mem_map.mp (frameP.pubkeysPrefix.subset (List.mem_map.mpr (keys k member)))
  -- The reward reads the active balance at the start of the operations.
  have rewarded : ∃ reward, syncParticipantReward attested = .ok reward := by
    rw [BlockLedger.syncParticipantReward_congr (a := input) (by
      unfold getTotalActiveBalance getActiveValidatorIndicesChecked getTotalBalance getCurrentEpoch
      rw [attestedEq])]
    have slots : preset.SLOTS_PER_EPOCH ≠ 0 := fun zero => by
      have := roots.twoSlots
      rw [zero] at this
      simp at this
    exact syncParticipantReward_exists holds increment scaled cap slots
      Uint64.ne_zero_of_neZero_toNat positive room
  have frameA := Frame.foldlM (fun _ _ _ ok => frame_processAttestation ok) attestedOk
  obtain ⟨after, synced⟩ := processSyncAggregate_exists_of_empty (config := config)
    (checks := checks) during (honestBlock.syncBits during) (honestBlock.syncSignature during)
    rooted rewarded keysA
    (by unfold BeaconState.RegistryWithinLimit; rw [validatorsA]; exact holds.within)
    (frameA.balancesMatch holds.matched)
  refine ⟨after, ?_, ?_⟩
  · simp only [processBlock, during, and_self, ↓reduceDIte, processBlockAltair, computed, operated,
      synced, bind, Except.bind]
  -- The final step writes only balances.
  · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
    exact fun _ => rfl

/-- From Heze the block passes after the parent step under the signature rules of its fork. -/
private theorem processBlock_honestBlockWithRequests [LawfulSszType (BeaconBlockBody preset fork)]
    -- The fork is Heze or later, so it also has participation flags.
    {budget scoreBound : Nat} (altair : .altair ≤ fork) (heze : .hegota ≤ fork)
    -- The reveal leaves the seed mixes of the current and previous epochs unchanged.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The checks, the states before and after the parent step, and the block inputs.
    {checks : SignatureChecks} {state parented : BeaconState preset fork}
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork} {vrfSeed : Bytes32}
    -- The fork has the parent payload step.
    {gloas : .glamsterdam ≤ fork}
    -- The proposer builds its own payload and carries the requests of the chosen parent.
    (honestBlock : HonestBlockWithRequests config state (key block.proposerIndex) vrfSeed block)
    -- The reveal and aggregate checks use BLS before PQ.
    (blsChecked : fork < .pq → checks.verify = Signatures.verify ∧
      checks.fastAggregateVerify = Signatures.fastAggregateVerify)
    -- The registry holds the proposer and all honest signers with their BLS keys before PQ.
    (registered : ∀ index ∈ insert block.proposerIndex honest, ∃ validator,
      getValidator state index = .ok validator ∧
        (fork < .pq → validator.pubkey = Signatures.skToPk (key index)))
    -- The proposer is not slashed.
    (unslashed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.slashed = false)
    -- From PQ the proposer holds the root of the VRF tree for the seed.
    (committed : .pq ≤ fork → ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.vrfRoot = computeVrfRoot vrfSeed)
    -- From PQ the slot lies inside the VRF tree.
    (inTree : .pq ≤ fork → state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The slot comes after that of the latest header.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The block body has a root.
    (sized : SszType.Sized block.body)
    -- The parent payload passes on the state before the block, an assumption.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The withdrawals pass after it and after the header, an assumption too.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
      processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- The buffer holds at least two epochs of roots.
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot plus the buffer length fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- An effective balance increment is positive.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- A switch to compounding credentials needs the activation balance within the largest one.
    (caps : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The budget covers the least exit churn.
    (minChurn : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    -- The budget covers one increment.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget)
    -- The initial state meets the budget and score bounds.
    (holds : WithinBudget budget scoreBound state)
    -- Each list of participation flags has one entry per validator.
    (participation : ParticipationMatches state)
    -- Each pending weight plus the budget raised by parent deposits fits in 64 bits.
    (paymentRoom : ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
      payment.weight.toNat + (budget + blockDepositAmount block.body) < 2 ^ 64)
    -- Each vote gives the attestation data and committee index.
    {votes : List (AttestationData × CommitteeIndex)}
    -- The raised budget, proposer shares and reward bounds fit in 64 bits.
    (room : budget + blockDepositAmount block.body + votes.length *
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- Each vote targets the current or previous epoch.
    (recent : ∀ vote ∈ votes, vote.1.target.epoch = getPreviousEpoch state ∨
      vote.1.target.epoch = getCurrentEpoch state)
    -- The slot of each vote lies in its target epoch.
    (slotEpoch : ∀ vote ∈ votes, vote.1.target.epoch = computeEpochAtSlot preset vote.1.slot)
    -- Each vote precedes the block slot.
    (past : ∀ vote ∈ votes, vote.1.slot.toNat < state.slot.toNat)
    -- Before PQ each vote meets the minimum inclusion delay.
    (early : ∀ vote ∈ votes, fork < .pq →
      vote.1.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    -- From PQ each vote meets the PQ inclusion delay.
    (earlyPq : ∀ vote ∈ votes, .pq ≤ fork →
      vote.1.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ state.slot.toNat)
    -- Each attestation has index zero or one, and zero for a same-slot vote.
    (indexed : ∀ vote ∈ votes,
      vote.1.index < 2 ∧ (isAttestationSameSlot state vote.1 = .ok true → vote.1.index = 0))
    -- The committee index is in range for the target epoch.
    (below : ∀ vote ∈ votes, vote.2 < getCommitteeCountPerSlot config state vote.1.target.epoch)
    -- Each vote names the justified checkpoint for its target epoch.
    (source : ∀ vote ∈ votes, vote.1.source =
      if vote.1.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- Before PQ the secret keys of the honest signers of each vote have nonzero sum.
    (sum : ∀ vote ∈ votes, ∀ committee,
      getBeaconCommittee config state vote.1.slot vote.2 = .ok committee → fork < .pq →
        (((honestSigners honest committee).map key).map (·.val)).sum ≠ 0)
    -- The block carries the honest attestations built on the proposal state in vote order.
    (built : List.Forall₂ (fun vote attestation =>
      honestAttestation config state honest key prover xmssKey xmssLeaf vote.1 vote.2
        = .ok attestation)
        votes block.body.attestations.data.toList)
    -- Before PQ the sync committee is nonempty and its keys belong to the registry.
    (sync : ∀ during : .altair ≤ fork ∧ fork < .pq,
      NeZero preset.SYNC_COMMITTEE_SIZE.toNat ∧
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance ∧
      ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- From PQ the merged proof verifies on any state that reads the same statements.
    (proofOk : ∀ (pq : .pq ≤ fork) other,
      getBlockStatements config other block.body pq =
        getBlockStatements config state block.body pq →
      processStark config checks other block.body pq = .ok ()) :
    -- The block succeeds.
    ∃ after, processBlock config checks engine state block = .ok after ∧
      -- Consider a vote whose target root matches the root in the proposal state.
      ∀ vote ∈ votes, getBlockRoot state vote.1.target.epoch = .ok vote.1.target.root →
        -- Take the committee assigned to that vote.
        ∀ committee, getBeaconCommittee config state vote.1.slot vote.2 = .ok committee →
          -- Each honest member has the timely target flag after the block.
          ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after altair
            (vote.1.target.epoch == getCurrentEpoch state)) index.toNat := by
  obtain ⟨proposer, found, pubkey⟩ := registered block.proposerIndex (Finset.mem_insert_self _ _)
  have fits : budget + blockDepositAmount block.body < 2 ^ 64 := by omega
  -- The registry used by the operations is the one after the requests.
  obtain ⟨input, computed, proposerI, kept, slotI, rootsI, versionsI, genesisI, currentJ,
    previousJ, sizeI, keysI, holdsI, participationI, paymentRoomI, recentI, statements⟩ :=
    operationsInput_of_parentRequests (engine := engine) heze apart honestBlock
      (fun before => (blsChecked before).1)
      ⟨proposer, found, unslashed _ found, pubkey, fun pq => committed pq _ found⟩
      inTree fresh sized paid withdraws caps fits minChurn incrementLe holds participation
      paymentRoom
  have currentI : getCurrentEpoch input = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slotI]
  have previousI : getPreviousEpoch input = getPreviousEpoch state := by
    unfold getPreviousEpoch
    rw [currentI]
  -- Each vote is for a slot of the previous or the current epoch.
  have bounds : ∀ vote ∈ votes,
      getPreviousEpoch state ≤ computeEpochAtSlot preset vote.1.slot ∧
        computeEpochAtSlot preset vote.1.slot ≤ getCurrentEpoch state := by
    intro vote member
    rw [← slotEpoch vote member]
    have := getPreviousEpoch_le state
    rcases recent vote member with same | same <;> rw [same]
    · exact ⟨UInt64.le_refl _, this⟩
    · exact ⟨this, UInt64.le_refl _⟩
  have committeesV : ∀ vote ∈ votes, ∀ index,
      getBeaconCommittee config input vote.1.slot index =
        getBeaconCommittee config state vote.1.slot index :=
    fun vote member index =>
      (recentI _ (bounds vote member).1 (bounds vote member).2).2.2 _ index rfl
  have countI : ∀ vote ∈ votes, getCommitteeCountPerSlot config input vote.1.target.epoch =
      getCommitteeCountPerSlot config state vote.1.target.epoch := by
    intro vote member
    have low : getPreviousEpoch state ≤ vote.1.target.epoch := by
      rw [slotEpoch vote member]
      exact (bounds vote member).1
    have high : vote.1.target.epoch ≤ getCurrentEpoch state := by
      rw [slotEpoch vote member]
      exact (bounds vote member).2
    unfold getCommitteeCountPerSlot
    rw [(recentI _ low high).1]
  -- The honest attestations built on the state are those built on the state before the operations.
  have builtI : List.Forall₂ (fun vote attestation =>
      honestAttestation config input honest key prover xmssKey xmssLeaf vote.1 vote.2
        = .ok attestation) votes block.body.attestations.data.toList :=
    forall₂_imp_of_mem built fun vote _ member made => by
      rw [honestAttestation_eq_of_committees slotI versionsI genesisI (committeesV vote member)]
      exact made
  -- The attestation steps accept them on the state before the operations.
  obtain ⟨attested, attestedOk, flagged⟩ := foldlM_processAttestation_honestAttestation
    (state := input) altair (honest := honest) (key := key) state.latestBlockHeader.slot roots
    (fun _ => gloasRoots) (by rw [slotI]; exact slotRoom) increment scaled holdsI participationI
    paymentRoomI (by rw [sizeI]; exact room)
    (fun vote member => by rw [previousI, currentI]; exact recent vote member) slotEpoch
    (fun vote member => by rw [slotI]; exact past vote member)
    (fun vote member before => by rw [slotI]; exact early vote member before)
    (fun vote member pq => by rw [slotI]; exact earlyPq vote member pq)
    (fun _ _ deneb => absurd (Nat.lt_trans deneb (by decide)) (Nat.not_lt.mpr heze))
    (fun vote member => by
      rw [ite_eq_left gloas, isAttestationSameSlot_congr slotI rootsI]
      exact indexed vote member)
    (fun vote member => by rw [countI vote member]; exact below vote member)
    (fun vote member => by
      rw [currentI, currentJ, previousJ]
      exact source vote member)
    (fun index member => by
      obtain ⟨validator, validatorOk, owned⟩ := registered index (Finset.mem_insert_of_mem member)
      obtain ⟨new, newOk, sameKey⟩ := keysI index validator validatorOk
      exact ⟨new, newOk, fun before => sameKey.trans (owned before)⟩)
    (fun vote member committee read =>
      sum vote member committee (by rw [← committeesV vote member]; exact read))
    ⟨block.proposerIndex, proposerI, by
      rw [sizeI]
      exact (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1⟩ builtI
  -- The attestations write only balances, flags and pending payments.
  obtain ⟨balances, previous, current, payments, attestedEq⟩ :=
    foldlM_processAttestation_shape altair attestedOk
  -- Every attestation is for a slot of the previous or current epoch.
  have recentB : ∀ attestation ∈ block.body.attestations.data.toList,
      getPreviousEpoch state ≤ computeEpochAtSlot preset attestation.data.slot ∧
        computeEpochAtSlot preset attestation.data.slot ≤ getCurrentEpoch state := by
    intro attestation member
    obtain ⟨vote, voteMember, made⟩ := exists_mem_of_forall₂ built.flip member
    obtain ⟨-, -, -, sameData, -⟩ := honestAttestation_spec (Nat.le_trans (by decide) heze) made
    rw [sameData]
    exact bounds vote voteMember
  -- From PQ the proof reads the same statements after the attestations.
  have stark : ∀ pq : .pq ≤ fork, processStark config checks attested block.body pq = .ok () :=
    fun pq => proofOk pq attested (statements pq attested (by rw [attestedEq])
      (by rw [attestedEq]) (by rw [attestedEq]) (by rw [attestedEq]) (by rw [attestedEq]) recentB)
  -- The operations use the same BLS check as the fold, and the sync step keeps its flags.
  have checked := foldlM_processAttestation_checks (other := checks) altair
    (fun before => (blsChecked before).2.symm) attestedOk
  have inside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
  obtain ⟨after, processed, flags⟩ := processBlock_of_parentAttestations honestBlock paid fresh
    roots increment scaled computed kept holdsI (by rw [sizeI]; omega) (by rw [sizeI]; omega)
    sync checked stark
  refine ⟨after, processed, ?_⟩
  intro vote member rooted committee committeeOk index inside honestIndex
  have flag := flagged vote member
    (by simp only [getBlockRoot, getBlockRootAtSlot_congr slotI rootsI]; exact rooted)
    committee (by rw [committeesV vote member]; exact committeeOk) index inside honestIndex
  rw [currentI] at flag
  rw [flags]
  exact flag

/-- At Heze a self-built block with honest attestations passes after a full or empty parent.

The parent payload and the withdrawals after it must pass, among other assumptions.

Each honest member of the committee of a vote then holds its timely target flag.

That needs the state to hold the target root of the vote. -/
theorem processBlock_honestBlock_of_heze [LawfulSszType (BeaconBlockBody preset fork)]
    -- The sync committee has at least one member.
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] {budget scoreBound : Nat}
    -- The fork is Heze, before the switch to PQ signatures.
    (heze : .hegota ≤ fork ∧ fork < .pq)
    -- The reveal leaves the seed mixes of the current and previous epochs unchanged.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The checks, the states before and after the parent step, and the block inputs.
    {checks : SignatureChecks} {state parented : BeaconState preset fork}
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork} {vrfSeed : Bytes32}
    -- The fork has the parent payload step.
    {gloas : .glamsterdam ≤ fork}
    -- The proposer builds its own payload and carries the requests of the chosen parent.
    (honestBlock : HonestBlockWithRequests config state (key block.proposerIndex) vrfSeed block)
    -- The reveal and aggregate checks use BLS.
    (blsChecked : checks.verify = Signatures.verify ∧
      checks.fastAggregateVerify = Signatures.fastAggregateVerify)
    -- The registry holds the proposer and all honest signers with their BLS keys.
    (registered : ∀ index ∈ insert block.proposerIndex honest, ∃ validator,
      getValidator state index = .ok validator ∧ validator.pubkey = Signatures.skToPk (key index))
    -- The proposer is not slashed.
    (unslashed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.slashed = false)
    -- Each key of the current sync committee belongs to a registered validator.
    (syncKeys : ∀ pubkey ∈ (state.currentSyncCommittee
        ⟨Nat.le_trans (by decide) heze.1, heze.2⟩).value.pubkeys.toList,
      ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- The slot comes after that of the latest header.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The block body has a root.
    (sized : SszType.Sized block.body)
    -- The parent payload passes on the state before the block, an assumption.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The withdrawals pass after it and after the header, an assumption too.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
      processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- The buffer holds at least two epochs of roots.
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot plus the buffer length fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- An effective balance increment is positive.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- A switch to compounding credentials needs the activation balance within the largest one.
    (caps : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The budget covers the least exit churn.
    (minChurn : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    -- The budget covers one increment.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget)
    -- The largest balance cap covers one increment for the sync reward.
    (cap : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- The initial state meets the budget and score bounds.
    (holds : WithinBudget budget scoreBound state)
    -- Each list of participation flags has one entry per validator.
    (participation : ParticipationMatches state)
    -- Each pending weight plus the budget raised by parent deposits fits in 64 bits.
    (paymentRoom : ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
      payment.weight.toNat + (budget + blockDepositAmount block.body) < 2 ^ 64)
    -- Each vote gives the attestation data and committee index.
    {votes : List (AttestationData × CommitteeIndex)}
    -- The raised budget, proposer shares and reward bounds fit in 64 bits.
    (room : budget + blockDepositAmount block.body + votes.length *
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- Each vote targets the current or previous epoch.
    (recent : ∀ vote ∈ votes, vote.1.target.epoch = getPreviousEpoch state ∨
      vote.1.target.epoch = getCurrentEpoch state)
    -- The slot of each vote lies in its target epoch.
    (slotEpoch : ∀ vote ∈ votes, vote.1.target.epoch = computeEpochAtSlot preset vote.1.slot)
    -- Each vote precedes the block slot.
    (past : ∀ vote ∈ votes, vote.1.slot.toNat < state.slot.toNat)
    -- At Heze each vote meets the minimum inclusion delay.
    (early : ∀ vote ∈ votes,
      vote.1.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    -- Each attestation has index zero or one, and zero for a same-slot vote.
    (indexed : ∀ vote ∈ votes,
      vote.1.index < 2 ∧ (isAttestationSameSlot state vote.1 = .ok true → vote.1.index = 0))
    -- The committee index is in range for the target epoch.
    (below : ∀ vote ∈ votes, vote.2 < getCommitteeCountPerSlot config state vote.1.target.epoch)
    -- Each vote names the justified checkpoint for its target epoch.
    (source : ∀ vote ∈ votes, vote.1.source =
      if vote.1.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The secret keys of the honest signers of each vote have nonzero sum.
    (sum : ∀ vote ∈ votes, ∀ committee,
      getBeaconCommittee config state vote.1.slot vote.2 = .ok committee →
        (((honestSigners honest committee).map key).map (·.val)).sum ≠ 0)
    -- The block carries the honest attestations built on the proposal state in vote order.
    (built : List.Forall₂ (fun vote attestation =>
      honestAttestation config state honest key prover xmssKey xmssLeaf vote.1 vote.2
        = .ok attestation)
        votes block.body.attestations.data.toList) :
    -- The block succeeds.
    ∃ after, processBlock config checks engine state block = .ok after ∧
      -- Consider a vote whose target root matches the root in the proposal state.
      ∀ vote ∈ votes, getBlockRoot state vote.1.target.epoch = .ok vote.1.target.root →
        -- Take the committee assigned to that vote.
        ∀ committee, getBeaconCommittee config state vote.1.slot vote.2 = .ok committee →
          -- Each honest member has the timely target flag after the block.
          ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after
            (Nat.le_trans (by decide) heze.1)
            (vote.1.target.epoch == getCurrentEpoch state)) index.toNat := by
  have late : ¬ .pq ≤ fork := Nat.not_le_of_lt heze.2
  refine processBlock_honestBlockWithRequests (Nat.le_trans (by decide) heze.1) heze.1 apart
    honestBlock (fun _ => blsChecked) (fun index member => ?_) unslashed
    (fun pq => absurd pq late) (fun pq => absurd pq late) fresh sized paid withdraws roots
    gloasRoots slotRoom increment scaled caps minChurn incrementLe holds participation
    paymentRoom room recent slotEpoch past (fun vote member _ => early vote member)
    (fun _ _ pq => absurd pq late) indexed below source
    (fun vote member committee read _ => sum vote member committee read) built
    (fun _ => ⟨inferInstance, cap, syncKeys⟩) (fun pq => absurd pq late)
  obtain ⟨validator, found, owned⟩ := registered index member
  exact ⟨validator, found, fun _ => owned⟩

/-- From PQ, an honest block with honest attestations passes after any parent payload that passes.

Each honest member of each committee then holds the timely target flag of its target epoch.

That needs the state to hold the target root for the first slot of that epoch.

The parent payload and the withdrawals after it must pass, two assumptions.

It needs the facts of the theorem on honest attestations from PQ, the budget raised by deposits. -/
theorem processBlock_honestBlock_of_pq_le [LawfulSszType (BeaconBlockBody preset fork)]
    -- The fork is PQ or later, so it also has participation flags.
    {budget scoreBound : Nat} (altair : .altair ≤ fork) (pq : .pq ≤ fork)
    -- The reveal leaves the seed mixes of the current and previous epochs unchanged.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The checks, the states before and after the parent step, and the block inputs.
    {checks : SignatureChecks} {state parented : BeaconState preset fork}
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork} {vrfSeed : Bytes32}
    -- The fork has the parent payload step.
    {gloas : .glamsterdam ≤ fork}
    -- The proposer builds its own payload and carries the requests of the chosen parent.
    (honestBlock : HonestBlock config state (key block.proposerIndex) vrfSeed block)
    -- The registry holds the proposer and every honest signer.
    (registered : ∀ index ∈ insert block.proposerIndex honest, ∃ validator,
      getValidator state index = .ok validator)
    -- The proposer is not slashed.
    (unslashed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.slashed = false)
    -- From PQ the proposer holds the root of the VRF tree for the seed.
    (committed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.vrfRoot = computeVrfRoot vrfSeed)
    -- From PQ the slot lies inside the VRF tree.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The slot comes after that of the latest header.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The block body has a root.
    (sized : SszType.Sized block.body)
    -- The parent payload passes on the state before the block, an assumption.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The withdrawals pass after it and after the header, an assumption too.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
      processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- The buffer holds at least two epochs of roots.
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot plus the buffer length fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- An effective balance increment is positive.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- A switch to compounding credentials needs the activation balance within the largest one.
    (caps : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The budget covers the least exit churn.
    (minChurn : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    -- The budget covers one increment.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget)
    -- The initial state meets the budget and score bounds.
    (holds : WithinBudget budget scoreBound state)
    -- Each list of participation flags has one entry per validator.
    (participation : ParticipationMatches state)
    -- Each pending weight plus the budget raised by parent deposits fits in 64 bits.
    (paymentRoom : ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
      payment.weight.toNat + (budget + blockDepositAmount block.body) < 2 ^ 64)
    -- Each vote gives the attestation data and committee index.
    {votes : List (AttestationData × CommitteeIndex)}
    -- The raised budget, proposer shares and reward bounds fit in 64 bits.
    (room : budget + blockDepositAmount block.body + votes.length *
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- Each vote targets the current or previous epoch.
    (recent : ∀ vote ∈ votes, vote.1.target.epoch = getPreviousEpoch state ∨
      vote.1.target.epoch = getCurrentEpoch state)
    -- The slot of each vote lies in its target epoch.
    (slotEpoch : ∀ vote ∈ votes, vote.1.target.epoch = computeEpochAtSlot preset vote.1.slot)
    -- Each vote precedes the block slot.
    (past : ∀ vote ∈ votes, vote.1.slot.toNat < state.slot.toNat)
    -- From PQ each vote meets the PQ inclusion delay.
    (earlyPq : ∀ vote ∈ votes,
      vote.1.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ state.slot.toNat)
    -- Each attestation has index zero or one, and zero for a same-slot vote.
    (indexed : ∀ vote ∈ votes,
      vote.1.index < 2 ∧ (isAttestationSameSlot state vote.1 = .ok true → vote.1.index = 0))
    -- The committee index is in range for the target epoch.
    (below : ∀ vote ∈ votes, vote.2 < getCommitteeCountPerSlot config state vote.1.target.epoch)
    -- Each vote names the justified checkpoint for its target epoch.
    (source : ∀ vote ∈ votes, vote.1.source =
      if vote.1.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The block carries the honest attestations built on the proposal state in vote order.
    (built : List.Forall₂ (fun vote attestation =>
      honestAttestation config state honest key prover xmssKey xmssLeaf vote.1 vote.2
        = .ok attestation)
        votes block.body.attestations.data.toList)
    -- The provers for the individual attestations and the whole block.
    {aggregator merger : XMSSProver}
    -- Each honest signer uses a key and leaf that verify for every signing root.
    (keyPairs : ∀ vote ∈ votes, ∀ committee,
      getBeaconCommittee config state vote.1.slot vote.2 = .ok committee →
      ∀ index ∈ committee, index ∈ honest → ∃ validator,
        getValidator state index = .ok validator ∧ ∀ root,
          checks.xmss.verify validator.xmssPubkey root
            (prover.sign (xmssKey index pq) (xmssLeaf index vote.1.target.epoch pq) root) = true)
    -- The aggregator proves valid signatures.
    (proves : aggregator.ProveCompleteOn checks.xmss)
    -- The merger preserves verification.
    (merges : merger.MergeSoundOn checks.xmss)
    -- The proofs of the individual attestations.
    {proofs : List (AttestationProof preset)}
    -- Each proof aggregates the signatures of the corresponding vote.
    (aggregated : List.Forall₂ (fun vote proof =>
      honestAttestationProof pq config state honest key prover xmssKey xmssLeaf aggregator vote.1
        vote.2 = .ok proof) votes proofs)
    -- The block holds the merge of those proofs.
    (merged : getBlockProof merger proofs.toArray = .ok (block.body.proof pq)) :
    -- The block succeeds.
    ∃ after, processBlock config checks engine state block = .ok after ∧
      -- Consider a vote whose target root matches the root in the proposal state.
      ∀ vote ∈ votes, getBlockRoot state vote.1.target.epoch = .ok vote.1.target.root →
        -- Take the committee assigned to that vote.
        ∀ committee, getBeaconCommittee config state vote.1.slot vote.2 = .ok committee →
          -- Each honest member has the timely target flag after the block.
          ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after altair
            (vote.1.target.epoch == getCurrentEpoch state)) index.toNat := by
  have late : ¬ fork < .pq := Nat.not_lt.mpr pq
  refine processBlock_honestBlockWithRequests altair (Nat.le_trans (by decide) pq) apart
    honestBlock.toHonestBlockWithRequests (fun before => absurd before late)
    (fun index member => ?_)
    unslashed (fun _ => committed) (fun _ => inTree) fresh sized paid withdraws roots gloasRoots
    slotRoom increment scaled caps minChurn incrementLe holds participation paymentRoom room
    recent slotEpoch past (fun _ _ before => absurd before late) (fun vote member _ =>
      earlyPq vote member) indexed below source (fun _ _ _ _ before => absurd before late) built
    (fun during => absurd during.2 late) ?_
  · obtain ⟨validator, found⟩ := registered index member
    exact ⟨validator, found, fun before => absurd before late⟩
  · intro _ other same
    obtain ⟨groups, stated, proved, filled, proofsOf⟩ :=
      groups_of_honestAttestations pq proves keyPairs built aggregated
    exact processStark_of_groups pq merges stated proved filled same
      (by rw [proofsOf]; exact merged)

/-- From Heze a block of honest slot aggregates passes after the parent step and sets the flags. -/
private theorem processBlock_of_parentSlotAggregates [LawfulSszType (BeaconBlockBody preset fork)]
    -- The fork is Heze or later, so it also has participation flags.
    {budget scoreBound : Nat} (heze : .hegota ≤ fork)
    -- The reveal leaves the seed mixes of the current and previous epochs unchanged.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The checks, the states before and after the parent step, and the block inputs.
    {checks : SignatureChecks} {state parented : BeaconState preset fork}
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork} {vrfSeed : Bytes32}
    -- The fork has the parent payload step.
    {gloas : .glamsterdam ≤ fork}
    -- The proposer builds its own payload and carries the requests of the chosen parent.
    (honestBlock : HonestBlockWithRequests config state (key block.proposerIndex) vrfSeed block)
    -- The reveal and aggregate checks use BLS before PQ.
    (blsChecked : fork < .pq → checks.verify = Signatures.verify ∧
      checks.fastAggregateVerify = Signatures.fastAggregateVerify)
    -- The registry holds the proposer and all honest signers with their BLS keys before PQ.
    (registered : ∀ index ∈ insert block.proposerIndex honest, ∃ validator,
      getValidator state index = .ok validator ∧
        (fork < .pq → validator.pubkey = Signatures.skToPk (key index)))
    -- The proposer is not slashed.
    (unslashed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.slashed = false)
    -- From PQ the proposer holds the root of the VRF tree for the seed.
    (committed : .pq ≤ fork → ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.vrfRoot = computeVrfRoot vrfSeed)
    -- From PQ the slot lies inside the VRF tree.
    (inTree : .pq ≤ fork → state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The slot comes after that of the latest header.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The block body has a root.
    (sized : SszType.Sized block.body)
    -- The parent payload passes on the state before the block, an assumption.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The withdrawals pass after it and after the header, an assumption too.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
      processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- The buffer holds at least two epochs of roots.
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot plus the buffer length fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- An effective balance increment is positive.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- A switch to compounding credentials needs the activation balance within the largest one.
    (caps : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The budget covers the least exit churn.
    (minChurn : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    -- The budget covers one increment.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget)
    -- The initial state meets the budget and score bounds.
    (holds : WithinBudget budget scoreBound state)
    -- Each list of participation flags has one entry per validator.
    (participation : ParticipationMatches state)
    -- Each pending weight plus the budget raised by parent deposits fits in 64 bits.
    (paymentRoom : ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
      payment.weight.toNat + (budget + blockDepositAmount block.body) < 2 ^ 64)
    -- The data of the aggregates.
    {datas : List AttestationData}
    -- The raised budget, a share per aggregate and 64 reward bounds per validator fit in 64 bits.
    (room : budget + blockDepositAmount block.body + datas.length *
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The target epoch of each data is the previous or the current epoch.
    (recent : ∀ data ∈ datas, data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    -- The target epoch of each data is the epoch of its slot.
    (slotEpoch : ∀ data ∈ datas, data.target.epoch = computeEpochAtSlot preset data.slot)
    -- Each data is of a slot before the slot of the state.
    (past : ∀ data ∈ datas, data.slot.toNat < state.slot.toNat)
    -- At Heze each slot meets the minimum inclusion delay.
    (early : ∀ data ∈ datas, fork < .pq →
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    -- From PQ each slot meets the PQ inclusion delay.
    (earlyPq : ∀ data ∈ datas, .pq ≤ fork →
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ state.slot.toNat)
    -- Each index is zero or one, and zero for a vote at its own slot.
    (indexed : ∀ data ∈ datas,
      data.index < 2 ∧ (isAttestationSameSlot state data = .ok true → data.index = 0))
    -- The active validators times the committees of each target epoch fit in 64 bits.
    (shuffleRoom : ∀ data ∈ datas, (getActiveValidatorIndices state data.target.epoch).length *
      ((getCommitteeCountPerSlot config state data.target.epoch).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The source of each data is the justified checkpoint of the epoch of its target.
    (source : ∀ data ∈ datas, data.source =
      if data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- Before PQ the secret keys of the honest members of each slot's committees do not sum to zero.
    (sum : ∀ data ∈ datas, ∀ committees, (List.range
        (getCommitteeCountPerSlot config state data.target.epoch).toNat).mapM
      (fun position => getBeaconCommittee config state data.slot position.toUInt64) =
        .ok committees → fork < .pq →
        (((committees.flatMap (honestSigners honest)).map key).map (·.val)).sum ≠ 0)
    -- The attestations of the block are, in order, the honest aggregates of the data.
    (built : List.Forall₂ (fun data attestation =>
      honestSlotAggregate (Nat.le_trans (by decide) heze) config state honest key prover xmssKey
        xmssLeaf data = .ok attestation)
      datas block.body.attestations.data.toList)
    -- Before PQ the sync committee is nonempty and its keys belong to the registry.
    (sync : ∀ during : .altair ≤ fork ∧ fork < .pq,
      NeZero preset.SYNC_COMMITTEE_SIZE.toNat ∧
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance ∧
      ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- From PQ the merged proof verifies on any state that reads the same statements.
    (proofOk : ∀ (pq : .pq ≤ fork) other,
      getBlockStatements config other block.body pq =
        getBlockStatements config state block.body pq →
      processStark config checks other block.body pq = .ok ()) :
    -- The block succeeds.
    ∃ after, processBlock config checks engine state block = .ok after ∧
      -- If the state holds the target root of a data for its first slot, the flags below hold.
      ∀ data ∈ datas, getBlockRoot state data.target.epoch = .ok data.target.root →
        -- Take a committee of the slot of the data, at an index below the count per slot.
        ∀ committeeIndex committee,
          committeeIndex < getCommitteeCountPerSlot config state data.target.epoch →
          getBeaconCommittee config state data.slot committeeIndex = .ok committee →
            -- Each honest member of that committee then holds the timely target flag.
            ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after
              (Nat.le_trans (by decide) heze) (data.target.epoch == getCurrentEpoch state))
                index.toNat := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) heze
  obtain ⟨proposer, found, pubkey⟩ := registered block.proposerIndex (Finset.mem_insert_self _ _)
  have fits : budget + blockDepositAmount block.body < 2 ^ 64 := by omega
  -- The registry used by the operations is the one after the requests.
  obtain ⟨input, computed, proposerI, kept, slotI, rootsI, versionsI, genesisI, currentJ,
    previousJ, sizeI, keysI, holdsI, participationI, paymentRoomI, recentI, statements⟩ :=
    operationsInput_of_parentRequests (engine := engine) heze apart honestBlock
      (fun before => (blsChecked before).1)
      ⟨proposer, found, unslashed _ found, pubkey, fun pq => committed pq _ found⟩
      inTree fresh sized paid withdraws caps fits minChurn incrementLe holds participation
      paymentRoom
  have currentI : getCurrentEpoch input = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slotI]
  have previousI : getPreviousEpoch input = getPreviousEpoch state := by
    unfold getPreviousEpoch
    rw [currentI]
  -- Each aggregate is for a slot of the previous or the current epoch.
  have bounds : ∀ data ∈ datas,
      getPreviousEpoch state ≤ computeEpochAtSlot preset data.slot ∧
        computeEpochAtSlot preset data.slot ≤ getCurrentEpoch state := by
    intro data member
    rw [← slotEpoch data member]
    have := getPreviousEpoch_le state
    rcases recent data member with same | same <;> rw [same]
    · exact ⟨UInt64.le_refl _, this⟩
    · exact ⟨this, UInt64.le_refl _⟩
  -- The committees of each slot, and their count, are kept.
  have committeesI : ∀ data ∈ datas, ∀ index,
      getBeaconCommittee config input data.slot index =
        getBeaconCommittee config state data.slot index :=
    fun data member index =>
      (recentI _ (bounds data member).1 (bounds data member).2).2.2 _ index rfl
  have activeI : ∀ data ∈ datas,
      getActiveValidatorIndices input data.target.epoch =
        getActiveValidatorIndices state data.target.epoch := by
    intro data member
    rw [slotEpoch data member]
    exact (recentI _ (bounds data member).1 (bounds data member).2).1
  have countI : ∀ data ∈ datas, getCommitteeCountPerSlot config input data.target.epoch =
      getCommitteeCountPerSlot config state data.target.epoch := by
    intro data member
    unfold getCommitteeCountPerSlot
    rw [activeI data member]
  -- The honest aggregates built on the state are those built on the state before the operations.
  have builtI : List.Forall₂ (fun data attestation =>
      honestSlotAggregate electra config input honest key prover xmssKey xmssLeaf data
        = .ok attestation) datas block.body.attestations.data.toList :=
    forall₂_imp_of_mem built fun data _ member made => by
      rw [honestSlotAggregate_eq_of_committees electra slotI versionsI genesisI
        (by rw [← slotEpoch data member]; exact countI data member) (committeesI data member)]
      exact made
  -- The attestation steps accept them on the state before the operations.
  obtain ⟨attested, attestedOk, flagged⟩ := foldlM_processAttestation_honestSlotAggregate
    (state := input) electra (honest := honest) (key := key) state.latestBlockHeader.slot roots
    (fun _ => gloasRoots) (by rw [slotI]; exact slotRoom) increment scaled holdsI participationI
    paymentRoomI (by rw [sizeI]; exact room)
    (fun data member => by rw [previousI, currentI]; exact recent data member) slotEpoch
    (fun data member => by rw [slotI]; exact past data member)
    (fun data member before => by rw [slotI]; exact early data member before)
    (fun data member pq => by rw [slotI]; exact earlyPq data member pq)
    (fun data member => by
      rw [ite_eq_left gloas, isAttestationSameSlot_congr slotI rootsI]
      exact indexed data member)
    (fun data member => by
      rw [countI data member, activeI data member]
      exact shuffleRoom data member)
    (fun data member => by
      rw [currentI, currentJ, previousJ]
      exact source data member)
    (fun index member => by
      obtain ⟨validator, validatorOk, owned⟩ := registered index (Finset.mem_insert_of_mem member)
      obtain ⟨new, newOk, sameKey⟩ := keysI index validator validatorOk
      exact ⟨new, newOk, fun before => sameKey.trans (owned before)⟩)
    (fun data member committees listed => by
      rw [countI data member] at listed
      simp only [committeesI data member] at listed
      exact sum data member committees listed)
    ⟨block.proposerIndex, proposerI, by
      rw [sizeI]
      exact (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1⟩ builtI
  -- The attestations write only balances, flags and pending payments.
  obtain ⟨balances, previous, current, payments, attestedEq⟩ :=
    foldlM_processAttestation_shape altair attestedOk
  -- From PQ the proof reads the same statements after the attestations.
  have stark : ∀ pq : .pq ≤ fork, processStark config checks attested block.body pq = .ok () := by
    intro pq
    refine proofOk pq attested (statements pq attested (by rw [attestedEq]) (by rw [attestedEq])
      (by rw [attestedEq]) (by rw [attestedEq]) (by rw [attestedEq]) ?_)
    intro attestation member
    obtain ⟨data, dataMember, made⟩ := exists_mem_of_forall₂ built.flip member
    rw [(honestSlotAggregate_signers electra made).1]
    exact bounds data dataMember
  -- The operations use the same BLS check as the fold, and the sync step keeps its flags.
  have checked := foldlM_processAttestation_checks (other := checks) altair
    (fun before => (blsChecked before).2.symm) attestedOk
  have inside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
  obtain ⟨after, processed, flags⟩ := processBlock_of_parentAttestations honestBlock paid fresh
    roots increment scaled computed kept holdsI (by rw [sizeI]; omega) (by rw [sizeI]; omega)
    sync checked stark
  refine ⟨after, processed, ?_⟩
  intro data member rooted committeeIndex committee below committeeOk index inside honestIndex
  have flag := flagged data member
    (by simp only [getBlockRoot, getBlockRootAtSlot_congr slotI rootsI]; exact rooted)
    committeeIndex committee (by rw [countI data member]; exact below)
    (by rw [committeesI data member]; exact committeeOk) index inside honestIndex
  rw [currentI] at flag
  rw [flags]
  exact flag

/-- At Heze a self-built block of honest slot aggregates passes after a full or empty parent.

Each honest committee member then holds the timely target flag, if the state holds the target root.

The parent payload and the withdrawals must pass, two assumptions. -/
theorem processBlock_honestBlock_honestSlotAggregate_of_heze
    [LawfulSszType (BeaconBlockBody preset fork)]
    -- The sync committee has at least one member.
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] {budget scoreBound : Nat}
    -- The fork is Heze, before the switch to PQ signatures.
    (heze : .hegota ≤ fork ∧ fork < .pq)
    -- The reveal leaves the seed mixes of the current and previous epochs unchanged.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The checks, the states before and after the parent step, and the block inputs.
    {checks : SignatureChecks} {state parented : BeaconState preset fork}
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork} {vrfSeed : Bytes32}
    -- The fork has the parent payload step.
    {gloas : .glamsterdam ≤ fork}
    -- The proposer builds its own payload and carries the requests of the chosen parent.
    (honestBlock : HonestBlockWithRequests config state (key block.proposerIndex) vrfSeed block)
    -- The reveal and aggregate checks use BLS.
    (blsChecked : checks.verify = Signatures.verify ∧
      checks.fastAggregateVerify = Signatures.fastAggregateVerify)
    -- The registry holds the proposer and all honest signers with their BLS keys.
    (registered : ∀ index ∈ insert block.proposerIndex honest, ∃ validator,
      getValidator state index = .ok validator ∧ validator.pubkey = Signatures.skToPk (key index))
    -- The proposer is not slashed.
    (unslashed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.slashed = false)
    -- Each key of the current sync committee belongs to a registered validator.
    (syncKeys : ∀ pubkey ∈ (state.currentSyncCommittee
        ⟨Nat.le_trans (by decide) heze.1, heze.2⟩).value.pubkeys.toList,
      ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- The slot comes after that of the latest header.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The block body has a root.
    (sized : SszType.Sized block.body)
    -- The parent payload passes on the state before the block, an assumption.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The withdrawals pass after it and after the header, an assumption too.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
      processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- The buffer holds at least two epochs of roots.
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot plus the buffer length fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- An effective balance increment is positive.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- A switch to compounding credentials needs the activation balance within the largest one.
    (caps : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The budget covers the least exit churn.
    (minChurn : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    -- The budget covers one increment.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget)
    -- The largest balance cap covers one increment for the sync reward.
    (cap : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- The initial state meets the budget and score bounds.
    (holds : WithinBudget budget scoreBound state)
    -- Each list of participation flags has one entry per validator.
    (participation : ParticipationMatches state)
    -- Each pending weight plus the budget raised by parent deposits fits in 64 bits.
    (paymentRoom : ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
      payment.weight.toNat + (budget + blockDepositAmount block.body) < 2 ^ 64)
    -- The data of the aggregates.
    {datas : List AttestationData}
    -- The raised budget, a share per aggregate and 64 reward bounds per validator fit in 64 bits.
    (room : budget + blockDepositAmount block.body + datas.length *
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The target epoch of each data is the previous or the current epoch.
    (recent : ∀ data ∈ datas, data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    -- The target epoch of each data is the epoch of its slot.
    (slotEpoch : ∀ data ∈ datas, data.target.epoch = computeEpochAtSlot preset data.slot)
    -- Each data is of a slot before the slot of the state.
    (past : ∀ data ∈ datas, data.slot.toNat < state.slot.toNat)
    -- Each slot meets the minimum inclusion delay.
    (early : ∀ data ∈ datas,
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat)
    -- Each index is zero or one, and zero for a vote at its own slot.
    (indexed : ∀ data ∈ datas,
      data.index < 2 ∧ (isAttestationSameSlot state data = .ok true → data.index = 0))
    -- The active validators times the committees of each target epoch fit in 64 bits.
    (shuffleRoom : ∀ data ∈ datas, (getActiveValidatorIndices state data.target.epoch).length *
      ((getCommitteeCountPerSlot config state data.target.epoch).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The source of each data is the justified checkpoint of the epoch of its target.
    (source : ∀ data ∈ datas, data.source =
      if data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The secret keys of the honest members of the committees of each slot do not sum to zero.
    (sum : ∀ data ∈ datas, ∀ committees, (List.range
        (getCommitteeCountPerSlot config state data.target.epoch).toNat).mapM
      (fun position => getBeaconCommittee config state data.slot position.toUInt64) =
        .ok committees →
        (((committees.flatMap (honestSigners honest)).map key).map (·.val)).sum ≠ 0)
    -- The attestations of the block are, in order, the honest aggregates of the data.
    (built : List.Forall₂ (fun data attestation =>
      honestSlotAggregate (Nat.le_trans (by decide) heze.1) config state honest key prover xmssKey
        xmssLeaf data = .ok attestation)
      datas block.body.attestations.data.toList) :
    -- The block succeeds.
    ∃ after, processBlock config checks engine state block = .ok after ∧
      -- If the state holds the target root of a data for its first slot, the flags below hold.
      ∀ data ∈ datas, getBlockRoot state data.target.epoch = .ok data.target.root →
        -- Take a committee of the slot of the data, at an index below the count per slot.
        ∀ committeeIndex committee,
          committeeIndex < getCommitteeCountPerSlot config state data.target.epoch →
          getBeaconCommittee config state data.slot committeeIndex = .ok committee →
            -- Each honest member of that committee then holds the timely target flag.
            ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after
              (Nat.le_trans (by decide) heze.1) (data.target.epoch == getCurrentEpoch state))
                index.toNat := by
  have late : ¬ .pq ≤ fork := Nat.not_le_of_lt heze.2
  refine processBlock_of_parentSlotAggregates heze.1 apart
    honestBlock (fun _ => blsChecked) (fun index member => ?_) unslashed
    (fun pq => absurd pq late) (fun pq => absurd pq late) fresh sized paid withdraws roots
    gloasRoots slotRoom increment scaled caps minChurn incrementLe holds participation
    paymentRoom room recent slotEpoch past (fun data member _ => early data member)
    (fun _ _ pq => absurd pq late) indexed shuffleRoom source
    (fun data member committees read _ => sum data member committees read) built
    (fun _ => ⟨inferInstance, cap, syncKeys⟩) (fun pq => absurd pq late)
  obtain ⟨validator, found, owned⟩ := registered index member
  exact ⟨validator, found, fun _ => owned⟩

/-- From PQ, a block of honest slot aggregates passes after any parent payload that passes.

Each honest committee member then holds the timely target flag, if the state holds the target root.

The parent payload and the withdrawals must pass, two assumptions. -/
theorem processBlock_honestBlock_honestSlotAggregate_of_pq_le
    [LawfulSszType (BeaconBlockBody preset fork)] {budget scoreBound : Nat} (pq : .pq ≤ fork)
    -- The reveal leaves the seed mixes of the current and previous epochs unchanged.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The checks, the states before and after the parent step, and the block inputs.
    {checks : SignatureChecks} {state parented : BeaconState preset fork}
    {honest : Finset ValidatorIndex} {key : ValidatorIndex → Signatures.SecretKey}
    {prover : XMSSProver}
    {xmssKey : ValidatorIndex → Since .pq fork Bytes32}
    {xmssLeaf : ValidatorIndex → Epoch → Since .pq fork UInt64}
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork} {vrfSeed : Bytes32}
    -- The fork has the parent payload step.
    {gloas : .glamsterdam ≤ fork}
    -- The proposer builds its own payload and carries the requests of the chosen parent.
    (honestBlock : HonestBlockWithRequests config state (key block.proposerIndex) vrfSeed block)
    -- The registry holds the proposer and every honest signer.
    (registered : ∀ index ∈ insert block.proposerIndex honest, ∃ validator,
      getValidator state index = .ok validator)
    -- The proposer is not slashed.
    (unslashed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.slashed = false)
    -- The proposer holds the root of the VRF tree for the seed.
    (committed : ∀ validator, getValidator state block.proposerIndex = .ok validator →
      validator.vrfRoot = computeVrfRoot vrfSeed)
    -- The slot lies inside the VRF tree.
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    -- The slot comes after that of the latest header.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- The block body has a root.
    (sized : SszType.Sized block.body)
    -- The parent payload passes on the state before the block, an assumption.
    (paid : processParentExecutionPayload config checks state gloas block.body = .ok parented)
    -- The withdrawals pass after it and after the header, an assumption too.
    (withdraws : ∀ headed, processBlockHeader parented block = .ok headed → ∃ withdrawn,
      processWithdrawals headed (Nat.le_trans (by decide) gloas)
        (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- The buffer holds at least two epochs of roots.
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot plus the buffer length fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- An effective balance increment is positive.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- A switch to compounding credentials needs the activation balance within the largest one.
    (caps : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA)
    -- The budget covers the least exit churn.
    (minChurn : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    -- The budget covers one increment.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget)
    -- The initial state meets the budget and score bounds.
    (holds : WithinBudget budget scoreBound state)
    -- Each list of participation flags has one entry per validator.
    (participation : ParticipationMatches state)
    -- Each pending weight plus the budget raised by parent deposits fits in 64 bits.
    (paymentRoom : ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
      payment.weight.toNat + (budget + blockDepositAmount block.body) < 2 ^ 64)
    -- The data of the aggregates.
    {datas : List AttestationData}
    -- The raised budget, a share per aggregate and 64 reward bounds per validator fit in 64 bits.
    (room : budget + blockDepositAmount block.body + datas.length *
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
        state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The target epoch of each data is the previous or the current epoch.
    (recent : ∀ data ∈ datas, data.target.epoch = getPreviousEpoch state ∨
      data.target.epoch = getCurrentEpoch state)
    -- The target epoch of each data is the epoch of its slot.
    (slotEpoch : ∀ data ∈ datas, data.target.epoch = computeEpochAtSlot preset data.slot)
    -- Each data is of a slot before the slot of the state.
    (past : ∀ data ∈ datas, data.slot.toNat < state.slot.toNat)
    -- Each data meets the PQ inclusion delay.
    (earlyPq : ∀ data ∈ datas,
      data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY_PQ.toNat ≤ state.slot.toNat)
    -- Each index is zero or one, and zero for a vote at its own slot.
    (indexed : ∀ data ∈ datas,
      data.index < 2 ∧ (isAttestationSameSlot state data = .ok true → data.index = 0))
    -- The active validators times the committees of each target epoch fit in 64 bits.
    (shuffleRoom : ∀ data ∈ datas, (getActiveValidatorIndices state data.target.epoch).length *
      ((getCommitteeCountPerSlot config state data.target.epoch).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    -- The source of each data is the justified checkpoint of the epoch of its target.
    (source : ∀ data ∈ datas, data.source =
      if data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- The attestations of the block are, in order, the honest aggregates of the data.
    (built : List.Forall₂ (fun data attestation =>
      honestSlotAggregate (Nat.le_trans (by decide) pq) config state honest key prover xmssKey
        xmssLeaf data = .ok attestation)
      datas block.body.attestations.data.toList)
    -- The provers for the parts and for the whole block.
    {aggregator merger : XMSSProver}
    -- Each honest signer uses a key and leaf that verify for every signing root.
    (keyPairs : ∀ data ∈ datas, ∀ committeeIndex committee,
      committeeIndex < getCommitteeCountPerSlot config state (computeEpochAtSlot preset data.slot) →
      getBeaconCommittee config state data.slot committeeIndex = .ok committee →
      ∀ index ∈ committee, index ∈ honest → ∃ validator,
        getValidator state index = .ok validator ∧ ∀ root,
          checks.xmss.verify validator.xmssPubkey root
            (prover.sign (xmssKey index pq) (xmssLeaf index data.target.epoch pq) root) = true)
    -- The aggregator proves valid signatures.
    (proves : aggregator.ProveCompleteOn checks.xmss)
    -- The merger preserves verification.
    (merges : merger.MergeSoundOn checks.xmss)
    -- The proofs of the parts of each aggregate.
    {proofs : List (List (AttestationProof preset))}
    -- The aggregator builds them for the data, in order.
    (aggregated : List.Forall₂ (fun data slotProofs =>
      honestSlotProofs pq config state honest key prover xmssKey xmssLeaf aggregator data =
        .ok slotProofs) datas proofs)
    -- The block holds the merge of those proofs.
    (merged : getBlockProof merger proofs.flatten.toArray = .ok (block.body.proof pq)) :
    -- The block succeeds.
    ∃ after, processBlock config checks engine state block = .ok after ∧
      -- If the state holds the target root of a data for its first slot, the flags below hold.
      ∀ data ∈ datas, getBlockRoot state data.target.epoch = .ok data.target.root →
        -- Take a committee of the slot of the data, at an index below the count per slot.
        ∀ committeeIndex committee,
          committeeIndex < getCommitteeCountPerSlot config state data.target.epoch →
          getBeaconCommittee config state data.slot committeeIndex = .ok committee →
            -- Each honest member of that committee then holds the timely target flag.
            ∀ index ∈ committee, index ∈ honest → TargetFlagAt (recentParticipation after
              (Nat.le_trans (by decide) pq) (data.target.epoch == getCurrentEpoch state))
                index.toNat := by
  have late : ¬ fork < .pq := Nat.not_lt.mpr pq
  refine processBlock_of_parentSlotAggregates (Nat.le_trans (by decide) pq) apart
    honestBlock (fun before => absurd before late)
    (fun index member => ?_) unslashed (fun _ => committed) (fun _ => inTree)
    fresh sized paid withdraws roots gloasRoots slotRoom increment scaled caps minChurn incrementLe
    holds participation paymentRoom room recent slotEpoch past
    (fun _ _ before => absurd before late) (fun data member _ => earlyPq data member) indexed
    shuffleRoom source
    (fun _ _ _ _ before => absurd before late) built (fun during => absurd during.2 late) ?_
  · obtain ⟨validator, found⟩ := registered index member
    exact ⟨validator, found, fun before => absurd before late⟩
  · intro _ other same
    exact processStark_of_honestSlotAggregates (Nat.le_trans (by decide) pq) pq
      proves merges keyPairs built aggregated same merged

/-- A block that passes its steps has a signing root once its state root is that of the state after.

The state after it must be sized, so that it has a root. -/
private theorem exists_signingRoot_of_processBlock
    [LawfulSszProjection (BeaconState preset fork)]
    {checks : SignatureChecks}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork}
    (processed : processBlock config checks engine state block = .ok after)
    (sized : Sized after) :
    ∃ root domain signingRoot, hashTreeRoot after = .ok root ∧
      getDomain config state DOMAIN_BEACON_PROPOSER
        (some (computeEpochAtSlot preset block.slot)) = .ok domain ∧
      computeSigningRoot { block with stateRoot := root } domain = .ok signingRoot := by
  -- The header step computes the root of the body of the block.
  obtain ⟨run, -⟩ := processBlock_ok processed
  obtain ⟨bodyRoot, bodied, -⟩ := processBlockHeader_eq run.input.headedOk
  obtain ⟨root, rooted⟩ := hashTreeRoot_total sized
  -- The block has the root of its header, so its signing root has a value.
  obtain ⟨headerRoot, headerRooted⟩ := hashTreeRoot_total (AlwaysSized.sized
    (BeaconBlockHeader.mk block.slot block.proposerIndex block.parentRoot root bodyRoot))
  obtain ⟨domain, domained⟩ := getDomain_total config state DOMAIN_BEACON_PROPOSER
    (some (computeEpochAtSlot preset block.slot))
  obtain ⟨signingRoot, signingRooted⟩ :=
    hashTreeRoot_total (sized_of_countsBounded (by decide) (SigningData.mk headerRoot domain))
  refine ⟨root, domain, signingRoot, rooted, domained, ?_⟩
  unfold computeSigningRoot
  rw [← BeaconBlock.hashTreeRoot_header (block := { block with stateRoot := root }) bodied,
    headerRooted]
  exact signingRooted

/-- Before PQ, a block at the slot of a state that passes its steps passes them with both checks.

The proposer sets its state root to the root of the state after it, then signs it with BLS.

The block then passes the step of a run, which checks the signature and the state root.

The signature check of the run must be BLS verification.

The proposer must hold the public key of the secret key that signs.

The encoding of a beacon state must be a lawful projection.

So the state after it has a root.

From Gloas that state must also be sized. -/
theorem applySignedBlock_of_processBlock [LawfulSszProjection (BeaconState preset fork)]
    {checks : SignatureChecks} (blsChecked : fork < .pq → checks.verify = Signatures.verify)
    {state after : BeaconState preset fork} {key : Signatures.SecretKey}
    -- The block `block` and engine `engine`.
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork}
    -- The block is at the slot of the state.
    (before : fork < .pq) (slot : block.slot = state.slot)
    -- The registry holds the proposer as a validator `validator`.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      -- The public key of `validator` is that of the secret key `key`.
      validator.pubkey = Signatures.skToPk key)
    -- The block steps with the BLS checks take the state to `after`.
    (processed : processBlock config checks engine state block = .ok after)
    -- From Gloas each count of the state after fits the 256-bit word mixed into its root.
    (sized : .glamsterdam ≤ fork → Sized after) :
    -- The state after has a root.
    ∃ root signature, hashTreeRoot after = .ok root ∧
      -- The proposer signs the block with that state root.
      getBlockSignature config state { block with stateRoot := root } key = .ok signature ∧
      -- The signed block passes the step of a run with its signature and state root checked.
      applySignedBlock config checks engine state
        -- The block has the BLS signature; before PQ its leanXMSS field is never read.
        ⟨{ block with stateRoot := root }, fun _ => signature, fun _ => Vector.replicate _ 0⟩
          true = .ok after := by
  obtain ⟨validator, found, pubkey⟩ := owned
  -- Before Gloas the preset bounds every count of the state.
  have afterSized : Sized after :=
    if before : fork < .glamsterdam then BeaconState.sized_of_lt before after
    else sized (Nat.le_of_not_lt before)
  obtain ⟨root, domain, signingRoot, rooted, domained, signingOk⟩ :=
    exists_signingRoot_of_processBlock processed afterSized
  obtain ⟨signature, made⟩ := Signatures.sign_ok key (bytesOfVector signingRoot)
  have signatureOk : getBlockSignature config state { block with stateRoot := root } key =
      .ok signature := by
    rw [getBlockSignature, signAtEpoch, domained, mapError_ok_bind, signingOk, mapError_ok_bind,
      made]
    rfl
  -- The proposer verifies the signature, at the epoch of the state.
  have verified := verifyBlockSignature_of_getBlockSignature
    (signed := ⟨{ block with stateRoot := root }, fun _ => signature,
      fun _ => Vector.replicate _ 0⟩) before found pubkey
    (by rw [slot]; rfl) signatureOk
  -- The block steps never read the state root of the block.
  have same : processBlock config checks engine state { block with stateRoot := root } =
      processBlock config checks engine state block := rfl
  refine ⟨root, signature, rooted, signatureOk, ?_⟩
  -- The signature verifies, the block runs, and the state after it has the root of the block.
  refine applySignedBlock_eq_result
    { signatureOk := fun _ => ?_, processed := after, processedOk := same.trans processed,
      rootOk := fun _ => rooted }
  simpa only [verifyBlockSignature, SignatureChecks.verifyAt, dite_eq_left before,
    blsChecked before, SignatureChecks.bls] using verified

open Serialization.Ssz Serialization.Ssz.SszType Cryptography.Xmss Cryptography.Vrf in
/-- From PQ, a block at the slot of a state that passes its steps passes them with both checks.

The proposer sets its state root to the root of the state after it.

It then signs the block with leanXMSS at a leaf.

The proposer's leanXMSS key must accept the signatures of its secret key at that leaf.

The state after it must be sized, so that it has a root. -/
theorem applySignedBlock_of_processBlock_of_pq_le [LawfulSszProjection (BeaconState preset fork)]
    {checks : SignatureChecks} {prover : XMSSProver} {state after : BeaconState preset fork}
    {key : Bytes32} {leaf : UInt64} {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork}
    (pq : .pq ≤ fork) (slot : block.slot = state.slot)
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      ∀ root, checks.xmss.verify validator.xmssPubkey root (prover.sign key leaf root) = true)
    (processed : processBlock config checks engine state block = .ok after)
    (sized : Sized after) :
    ∃ root signature, hashTreeRoot after = .ok root ∧
      getBlockXmssSignature config state prover { block with stateRoot := root } key leaf =
        .ok signature ∧
      applySignedBlock config checks engine state
        ⟨{ block with stateRoot := root }, fun before => absurd pq (Nat.not_le_of_lt before),
          fun _ => signature⟩ true = .ok after := by
  obtain ⟨validator, found, keyPair⟩ := owned
  obtain ⟨root, domain, signingRoot, rooted, domained, signingOk⟩ :=
    exists_signingRoot_of_processBlock processed sized
  -- The proposer signs that root with leanXMSS at the leaf.
  have signatureOk : getBlockXmssSignature config state prover { block with stateRoot := root }
      key leaf = .ok (prover.sign key leaf (padToMessage signingRoot)) := by
    rw [getBlockXmssSignature, xmssSignAtEpoch, domained, mapError_ok_bind, signingOk,
      mapError_ok_bind]
    rfl
  -- The proposer's key accepts it, at the epoch of the state.
  have verified := verifyBlockSignature_of_getBlockXmssSignature
    (signed := ⟨{ block with stateRoot := root }, fun before => absurd pq (Nat.not_le_of_lt before),
      fun _ => prover.sign key leaf (padToMessage signingRoot)⟩) pq found keyPair
    (by rw [slot]; rfl) signatureOk
  -- The block steps never read the state root of the block.
  have same : processBlock config checks engine state { block with stateRoot := root } =
      processBlock config checks engine state block := rfl
  refine ⟨root, _, rooted, signatureOk, ?_⟩
  -- The signature verifies, the block runs, and the state after it has the root of the block.
  exact applySignedBlock_eq_result
    { signatureOk := fun _ => verified, processed := after, processedOk := same.trans processed,
      rootOk := fun _ => rooted }

end EthLib.Consensus
