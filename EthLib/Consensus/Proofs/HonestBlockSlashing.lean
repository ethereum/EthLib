module

public import EthLib.Consensus.Proofs.HonestBlock
public import EthLib.Consensus.Proofs.HonestBlockDeposits
public import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
public import EthLib.Consensus.Proofs.Transition.BlockLedger
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.SlashingAccepted
public import EthLib.Consensus.Proofs.Transition.SyncAggregate
public import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
public import EthLib.Consensus.Proofs.Transition.Totality.Consolidations
public import EthLib.Consensus.Proofs.Transition.Totality.EpochBeforeAltair
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
public import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Honest proposer slashing of a double voter

At Electra and Fulu, an honest proposer can include an attester slashing in a valid block.
-/

namespace EthLib.Consensus.PunishableOffence


open EthLib EthLib.Base EthLib.Consensus EthLib.Cryptography.Bls
open EthLib.Serialization.Ssz EthLib.Serialization.Ssz.SszType

variable {preset : Preset} {fork : EthLib.Base.Fork} {config : Config}

/-- A block that passes its steps has a signing root once its state root is that of the state after.

The state after it must be sized, so that it has a root. -/
private theorem exists_signingRoot_of_processBlock
    -- Premise of the slashing step.
    [LawfulSszProjection (BeaconState preset fork)]
    {checks : SignatureChecks}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork}
    -- Premise of the slashing step.
    (processed : processBlock config checks engine state block = .ok after)
    (sized : Sized after) :
    -- Resulting slashing invariant.
    ∃ root domain signingRoot, hashTreeRoot after = .ok root ∧
      -- Resulting slashing invariant.
      getDomain config state DOMAIN_BEACON_PROPOSER
        (some (computeEpochAtSlot preset block.slot)) = .ok domain ∧
      -- Resulting slashing invariant.
      computeSigningRoot { block with stateRoot := root } domain = .ok signingRoot := by
  obtain ⟨run, -⟩ := processBlock_ok processed
  obtain ⟨bodyRoot, bodied, -⟩ := processBlockHeader_eq run.input.headedOk
  obtain ⟨root, rooted⟩ := hashTreeRoot_total sized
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

/-- The header of a block passes, when it is at the slot and names the proposer and the parent. -/
private theorem processBlockHeader_honest
    -- Premise of the slashing step.
    [LawfulSszType (BeaconBlockBody preset fork)]
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- Premise of the slashing step.
    (slot : block.slot = state.slot)
    -- Premise of the slashing step.
    (proposer : getBeaconProposerIndex state = .ok block.proposerIndex)
    -- Premise of the slashing step.
    (parent : hashTreeRoot state.latestBlockHeader = .ok block.parentRoot)
    -- Premise of the slashing step.
    {validator : Validator} (found : getValidator state block.proposerIndex = .ok validator)
    -- Premise of the slashing step.
    (notSlashed : validator.slashed = false)
    -- Premise of the slashing step.
    (fresh : state.latestBlockHeader.slot < state.slot)
    (sized : SszType.Sized block.body) :
    -- Resulting slashing invariant.
    ∃ headed, processBlockHeader state block = .ok headed := by
  obtain ⟨bodyRoot, rooted⟩ := hashTreeRoot_total sized
  simp only [processBlockHeader, ensure, slot, fresh, proposer, parent,
    rooted, found, notSlashed, liftAccessor, liftSsz, Except.mapError, bind, Except.bind, pure,
    Except.pure, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- The vote on the deposit contract passes when the votes leave room for one more. -/
private theorem processEth1Data_room (before : fork < .hegota) {state : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    (room : (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (fits : preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    ∃ after, processEth1Data before state body = .ok after := by
  have product : Uint64.mulChecked preset.EPOCHS_PER_ETH1_VOTING_PERIOD preset.SLOTS_PER_EPOCH =
      .ok (preset.EPOCHS_PER_ETH1_VOTING_PERIOD * preset.SLOTS_PER_EPOCH) :=
    Uint64.mulChecked_ok_iff.mpr ⟨fits, by rw [UInt64.toNat_mul]; omega⟩
  have bound : ((state.eth1DataVotes before).data.push (body.eth1Data before)).size ≤
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    rw [Array.size_push]
    omega
  unfold processEth1Data
  simp only [bound, ↓reduceDIte, liftAccessor, liftArith, product, Except.mapError, bind,
    Except.bind, pure, Except.pure]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A step that keeps the registry and the number of balances, and raises no balance.

It does not raise the stake sum. -/
private theorem stakeSum_le {state after : BeaconState preset fork}
    (validators : after.validators = state.validators)
    (sizes : after.balances.data.size = state.balances.data.size)
    (down : ∀ index, BalanceDown index state after) : stakeSum after ≤ stakeSum state := by
  unfold stakeSum
  rw [validators]
  refine List.Forall₂.sum_le_sum
    (List.forall₂_iff_get.mpr ⟨by simp [sizes], fun i lt lt' => ?_⟩)
  simp only [List.length_zipWith, Array.length_toList, Nat.lt_min] at lt lt'
  simp only [List.get_eq_getElem, List.getElem_zipWith, Array.getElem_toList]
  refine max_le_max (Nat.le_refl _) (UInt64.le_iff_toNat_le.mp ?_)
  obtain ⟨later, found, le⟩ := down i _ (Array.getElem?_eq_getElem lt'.2)
  rw [Array.getElem?_eq_getElem lt.2, Option.some.injEq] at found
  rw [found]
  exact le

/-- A step that keeps the registry and raises no balance keeps every budget. -/
private theorem withinBudget_kept {state input : BeaconState preset fork} {budget scoreBound : Nat}
    -- Premise of the slashing step.
    (validators : input.validators = state.validators)
    (matching : BalancesMatch state → BalancesMatch input)
    (down : ∀ index, BalanceDown index state input)
    -- Premise of the slashing step.
    (pendingI : input.pendingDeposits = state.pendingDeposits)
    -- Premise of the slashing step.
    (slashingsI : input.slashings = state.slashings)
    -- Premise of the slashing step.
    (scoresI : input.inactivityScores = state.inactivityScores)
    -- Premise of the slashing step.
    (depositI : input.depositBalanceToConsume = state.depositBalanceToConsume)
    -- Premise of the slashing step.
    (exitI : input.exitBalanceToConsume = state.exitBalanceToConsume)
    (holds : WithinBudget budget scoreBound state) :
    -- Resulting slashing invariant.
    WithinBudget budget scoreBound input := by
  have matched := matching holds.matched
  have sizes : input.balances.data.size = state.balances.data.size := by
    have before := holds.matched
    unfold BalancesMatch at matched before
    rw [matched, before, validators]
  have pending : pendingDepositSum input = pendingDepositSum state := by
    unfold pendingDepositSum
    rw [pendingI]
  refine ⟨?_, matched, ?_, ?_, ?_, ?_, ?_⟩
  · unfold BeaconState.RegistryWithinLimit
    rw [validators]
    exact holds.within
  · rw [validators]
    exact holds.capped
  · have := stakeSum_le validators sizes down
    have := holds.funded
    omega
  · unfold slashedBalanceSum
    rw [slashingsI]
    exact holds.slashed
  · rw [scoresI]
    exact holds.scored
  · rw [depositI, exitI]
    exact holds.carried

/-- The sync reward of one member has a value, when the budget leaves room for it. -/
private theorem syncParticipantReward_exists {budget : Nat}
    -- Premise of the slashing step.
    {state : BeaconState preset fork} (within : state.RegistryWithinLimit)
    -- Premise of the slashing step.
    (sumLe : effectiveBalanceSum state ≤ budget)
    -- Premise of the slashing step.
    (summed : effectiveBalanceSum state ≤
      state.validators.data.size * preset.largestEffectiveBalance)
    -- Premise of the slashing step.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Premise of the slashing step.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- Premise of the slashing step.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- Premise of the slashing step.
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    -- Premise of the slashing step.
    (members : preset.SYNC_COMMITTEE_SIZE ≠ 0)
    -- Premise of the slashing step.
    (positive : 0 < state.validators.data.size)
    -- Premise of the slashing step.
    (fits : budget + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64) :
    -- Resulting slashing invariant.
    ∃ reward, syncParticipantReward state = .ok reward := by
  obtain ⟨total, totalOk, low, bounded⟩ := getTotalActiveBalance_exists_ok within
    (by omega)
  obtain ⟨per, perOk, perLe⟩ := getBaseRewardPerIncrement_le increment scaled low
  have positiveE : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => increment (UInt64.toNat_inj.mp (by simpa using zero))
  have ratio : 1 ≤ preset.largestEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    (Nat.one_le_div_iff positiveE).mpr incrementLe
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
  cases located : state.validators.data.findIdx? (·.pubkey == pubkey) with
  | some position =>
    have there := (Array.findIdx?_eq_some_iff_getElem.mp located).1
    have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
    unfold BeaconState.RegistryWithinLimit at within
    obtain ⟨index, named⟩ := Uint64.exists_toNat_eq (n := position) (by omega)
    refine ⟨index, ?_, by omega⟩
    simp only [validatorIndexOfPubkey, located, liftAccessor_ok, liftArith, mapError_ok_iff]
    exact Uint64.ofNatChecked_ok_iff.mpr ⟨by omega, named⟩
  | none =>
    have missing := located
    obtain ⟨validator, member, keyed⟩ := held
    have := Array.findIdx?_eq_none_iff.mp missing validator (by simpa using member)
    simp [keyed] at this

/-- From Altair, an empty sync aggregate with the signature of the point at infinity passes. -/
private theorem processSyncAggregate_none [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    -- Premise of the slashing step.
    {config : Config} {checks : SignatureChecks} {state : BeaconState preset fork}
    -- Premise of the slashing step.
    (altair : .altair ≤ fork ∧ fork < .pq)
    {aggregate : SyncAggregate preset}
    -- Premise of the slashing step.
    (none : ∀ bit ∈ aggregate.syncCommitteeBits.bits.toList, bit = false)
    -- Premise of the slashing step.
    (infinity : aggregate.syncCommitteeSignature = Signatures.G2_POINT_AT_INFINITY)
    -- Premise of the slashing step.
    (rooted : ∃ root, getBlockRootAtSlot state (Uint64.saturatingSub state.slot 1) = .ok root)
    -- Premise of the slashing step.
    (rewarded : ∃ reward, syncParticipantReward state = .ok reward)
    -- Premise of the slashing step.
    (keys : ∀ pubkey ∈ (state.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    (within : state.RegistryWithinLimit)
    (matched : BalancesMatch state) :
    -- Resulting slashing invariant.
    ∃ after, processSyncAggregate config checks state altair aggregate = .ok after := by
  obtain ⟨root, rootOk⟩ := rooted
  obtain ⟨reward, rewardOk⟩ := rewarded
  obtain ⟨share, shareOk, -⟩ :=
    BlockLedger.syncProposerReward_of_participant rewardOk
  obtain ⟨domain, domained⟩ := getDomain_total config state DOMAIN_SYNC_COMMITTEE
    (some (computeEpochAtSlot preset (Uint64.saturatingSub state.slot 1)))
  obtain ⟨signingRoot, signed⟩ := computeSigningRoot_total root (AlwaysSized.sized _) domain
  obtain ⟨members, membersOk, inside⟩ := mapM_exists_ok_forall
    (f := validatorIndexOfPubkey state)
    (holds := fun index : ValidatorIndex => index.toNat < state.validators.data.size)
    (state.currentSyncCommittee altair).value.pubkeys.toList
    fun pubkey member => validatorIndexOfPubkey_exists within (keys pubkey member)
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
  have verified : ∀ message, syncAggregateVerify checks #[] message
      aggregate.syncCommitteeSignature = true := fun message => by
    simp [syncAggregateVerify, infinity]
  refine ⟨after, processSyncAggregate_eq_result
    { pubkeys := #[], domain, root, signingRoot, reward, proposerReward := share,
      members := members.toArray, next := after,
      pubkeysOk := syncParticipantPubkeys_none _ none, domainOk := domained, rootOk,
      signingRootOk := signed, verified := verified _, rewardOk, proposerRewardOk := shareOk,
      membersOk := arrayMembers, nextOk := ?_ }⟩
  rw [← Array.foldlM_toList]
  exact folded

/-- The fields that the steps before the operations keep, besides those of a block frame. -/
private def kept (s : BeaconState preset fork) :=
  (s.slot, s.validators, s.blockRoots, s.forkVersions, s.genesisValidatorsRoot, s.randaoMixes,
    s.proposerLookahead, s.eth1DataVotes, s.eth1Data, s.eth1DepositIndex,
    s.depositRequestsStartIndex, s.pendingDeposits, s.slashings, s.inactivityScores,
    s.depositBalanceToConsume, s.exitBalanceToConsume, s.earliestExitEpoch)

private theorem kept_execution {checks : SignatureChecks}
    {engine : ExecutionEngine preset fork} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine s body bellatrix = .ok t) :
    kept t = kept s := by
  refine processBlockExecution_of_writes (fun s t => kept t = kept s) rfl
    (fun one two => two.trans one) (fun ok => ?_) (fun _ _ => rfl) ok
  refine processWithdrawals_of (fun s t => kept t = kept s) rfl (fun _ applied => ?_) ok
  refine applyExpectedWithdrawals_of_setters (fun s t => kept t = kept s) (fun _ => rfl)
    (fun one two => two.trans one) (fun withdrawn => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) applied
  rw [applyWithdrawal_eq withdrawn]
  rfl

/-- A signature of an object at an epoch verifies on the signing root, under the public key. -/
private theorem signed_verifies {α : Type} [SszType α] {checks : SignatureChecks}
    -- Premise of the slashing step.
    {state : BeaconState preset fork} {key : Signatures.SecretKey} {pubkey : BLSPubkey}
    -- Premise of the slashing step.
    (signs : ∀ message, ∃ signature, Signatures.sign key message = .ok signature ∧
      checks.verify pubkey message signature = true)
    {domainType : DomainType} {epoch : Epoch} {object : α} {signature : BLSSignature}
    -- Premise of the slashing step.
    (ok : signAtEpoch config state domainType epoch object key = .ok signature) :
    -- Resulting slashing invariant.
    ∃ domain root, getDomain config state domainType (some epoch) = .ok domain ∧
      -- Resulting slashing invariant.
      computeSigningRoot object domain = .ok root ∧
      -- Resulting slashing invariant.
      checks.verify pubkey (bytesOfVector root) signature = true := by
  simp only [signAtEpoch, bind_ok_iff, mapError_ok_iff] at ok
  obtain ⟨domain, domained, root, rooted, made⟩ := ok
  obtain ⟨other, same, verified⟩ := signs (bytesOfVector root)
  rw [made, Except.ok.injEq] at same
  exact ⟨domain, root, domained, rooted, same ▸ verified⟩

/-- The RANDAO step passes on the signature of the epoch by the proposer. -/
private theorem randao_ok {checks : SignatureChecks} (prePq : fork < .pq)
    -- Premise of the slashing step.
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    {key : Signatures.SecretKey} {index : ValidatorIndex} {proposer : Validator}
    -- Premise of the slashing step.
    (nonzero : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0)
    -- Premise of the slashing step.
    (proposes : getBeaconProposerIndex state = .ok index)
    -- Premise of the slashing step.
    (registered : getValidator state index = .ok proposer)
    -- Premise of the slashing step.
    (signs : ∀ message, ∃ signature, Signatures.sign key message = .ok signature ∧
      checks.verify proposer.pubkey message signature = true)
    -- Premise of the slashing step.
    (current : computeEpochAtSlot preset block.slot = getCurrentEpoch state)
    -- Premise of the slashing step.
    (made : getEpochSignature config state block key = .ok (block.body.randaoReveal prePq)) :
    -- Resulting slashing invariant.
    ∃ after, processRandao config checks state block.body = .ok after := by
  have valid : randaoRevealValid config checks state block.body proposer = .ok true := by
    unfold getEpochSignature at made
    simp only [current] at made
    obtain ⟨domain, root, domained, rooted, verifies⟩ := signed_verifies signs made
    have domainDefault : getDomain config state DOMAIN_RANDAO = .ok domain := domained
    rw [randaoRevealValid_of_lt_pq prePq]
    simp only [liftAccessor, liftSsz, domainDefault, rooted, Except.mapError, bind, Except.bind,
      pure, Except.pure, verifies]
  unfold processRandao getRandaoMix readCircular writeCircularRooted
  simp only [liftAccessor, proposes, registered, valid, Except.mapError, bind, Except.bind, pure,
    Except.pure, ensure, ↓reduceIte, nonzero, ↓reduceDIte]
  exact ⟨_, rfl⟩

/-- The steps before the operations pass for a block whose only operation is the evidence. -/
private theorem before_operations [LawfulSszType (BeaconBlockBody preset fork)]
    -- Premise of the slashing step.
    (electra : .pectra ≤ fork) (gloas : fork < .glamsterdam)
    -- Premise of the slashing step.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {checks : SignatureChecks}
    {state : BeaconState preset fork} {key : Signatures.SecretKey} {seed : Bytes32}
    {block carrying : BeaconBlock preset fork} {engine : ExecutionEngine preset fork}
    (honest : HonestBlock config state key seed block)
    -- Premise of the slashing step.
    (body : carrying = { block with
      body := { block.body with attesterSlashings := carrying.body.attesterSlashings } })
    -- Premise of the slashing step.
    {proposer : Validator} (found : getValidator state block.proposerIndex = .ok proposer)
    -- Premise of the slashing step.
    (signs : ∀ message, ∃ signature, Signatures.sign key message = .ok signature ∧
      checks.verify proposer.pubkey message signature = true)
    -- Premise of the slashing step.
    (unslashed : proposer.slashed = false)
    -- Premise of the slashing step.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- Premise of the slashing step.
    (votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Premise of the slashing step.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Premise of the slashing step.
    (executes : ∀ headed, processBlockHeader state carrying = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config checks engine headed block.body bellatrix = .ok executed) :
    -- Resulting slashing invariant.
    ∃ input, stateBeforeOperations config checks engine state carrying = .ok input ∧
      -- Resulting slashing invariant.
      OperationsInput config checks engine state carrying input ∧
      -- Resulting slashing invariant.
      getBeaconProposerIndex input = .ok block.proposerIndex ∧
      -- Resulting slashing invariant.
      input.currentSyncCommittee = state.currentSyncCommittee ∧
      -- Resulting slashing invariant.
      input.validators = state.validators ∧ input.slashings = state.slashings ∧
      -- Resulting slashing invariant.
      input.exitBalanceToConsume = state.exitBalanceToConsume ∧
      -- Resulting slashing invariant.
      input.earliestExitEpoch = state.earliestExitEpoch ∧
      -- Resulting slashing invariant.
      (∀ before : fork < .hegota,
        expectedDepositCount input before = expectedDepositCount state before) ∧
      -- Resulting slashing invariant.
      ∀ budget score, WithinBudget budget score state → WithinBudget budget score input := by
  have early : fork < .hegota := Nat.lt_trans gloas (by decide)
  have prePq : fork < .pq := Nat.lt_trans gloas (by decide)
  have noGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt gloas
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) electra
  have nonzero : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0 := by
    intro zero
    rw [zero] at apart
    simp at apart
  have slotC : carrying.slot = block.slot := by rw [body]
  have indexC : carrying.proposerIndex = block.proposerIndex := by rw [body]
  have parentC : carrying.parentRoot = block.parentRoot := by rw [body]
  have revealC : carrying.body.randaoReveal = block.body.randaoReveal := by rw [body]
  have voteC : carrying.body.eth1Data = block.body.eth1Data := by rw [body]
  obtain ⟨headed, headerOk⟩ := processBlockHeader_honest (slotC.trans honest.slot)
    (by rw [indexC]; exact honest.proposer) (by rw [parentC]; exact honest.parent)
    (by rw [indexC]; exact found) unslashed fresh (BeaconBlockBody.sized_of_lt gloas carrying.body)
  have headedKept : kept headed = kept state := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
    rfl
  obtain ⟨executed, executedOk⟩ := executes headed headerOk bellatrix
  have executedOk' :
      processBlockExecution config checks engine headed carrying.body bellatrix =
        .ok executed := by
    rw [body]
    exact executedOk
  have executedKept := (kept_execution executedOk).trans headedKept
  simp only [kept, Prod.mk.injEq] at executedKept
  obtain ⟨slotE, validatorsE, rootsE, versionsE, rootE, mixesE, lookE, votesE, eth1E, indexE,
    startE, pendingE, slashingsE, scoresE, depositE, exitE, earliestE⟩ := executedKept
  have epochE : getCurrentEpoch executed = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [slotE]
  have proposes : getBeaconProposerIndex executed = .ok carrying.proposerIndex := by
    rw [indexC, getBeaconProposerIndex_congr slotE mixesE (fun _ => by rw [lookE])
      (by unfold getActiveValidatorIndicesChecked; rw [validatorsE])
      (fun _ _ => by rw [validatorsE])]
    exact honest.proposer
  have registered : getValidator executed carrying.proposerIndex = .ok proposer := by
    unfold getValidator
    rw [validatorsE, indexC]
    exact found
  have current : computeEpochAtSlot preset carrying.slot = getCurrentEpoch executed := by
    rw [epochE, slotC, honest.slot]
    rfl
  have signed : ∀ before : fork < .pq, getEpochSignature config executed carrying key =
      .ok (carrying.body.randaoReveal before) := by
    intro before
    rw [revealC, ← honest.reveal before]
    unfold getEpochSignature signAtEpoch getDomain
    rw [versionsE, rootE, epochE, slotC]
  obtain ⟨revealed, randaoOk⟩ := randao_ok prePq nonzero proposes registered signs current
    (signed prePq)
  obtain ⟨_, revealedEq⟩ := processRandao_eq randaoOk
  obtain ⟨input, eth1Ok⟩ := processEth1Data_room early (state := revealed)
    (body := carrying.body) (by
      rw [revealedEq]
      show (executed.eth1DataVotes early).data.size < _
      rw [votesE]
      exact votesRoom early) periodFits
  have started : OperationsInput config checks engine state carrying input :=
    ⟨state, headed, executed, revealed, by simp only [noGloas, ↓reduceDIte]; rfl, headerOk,
      by simp only [bellatrix, ↓reduceDIte]; exact executedOk', randaoOk,
      by simp only [early, ↓reduceDIte]; exact eth1Ok⟩
  have computed : stateBeforeOperations config checks engine state carrying = .ok input := by
    simp only [stateBeforeOperations, bind_ok_iff]
    exact ⟨state, by simp only [noGloas, ↓reduceDIte]; rfl, headed, headerOk, executed,
      by simp only [bellatrix, ↓reduceDIte]; exact executedOk', revealed, randaoOk,
      by simp only [early, ↓reduceDIte]; exact eth1Ok⟩
  obtain ⟨proposerI, sync, down⟩ := operationsInput_proposer apart started
  have frame := frame_operationsInput started
  have rest := (processEth1Data_eq eth1Ok).2.2
  have eth1Same : input.eth1Data early = state.eth1Data early := by
    rw [(processEth1Data_eq eth1Ok).2.1, voteC, honest.eth1 early]
    have same : revealed.eth1Data early = state.eth1Data early := by
      rw [revealedEq]
      exact congrFun eth1E early
    rw [same]
    split <;> rfl
  subst revealedEq
  have validatorsI : input.validators = state.validators :=
    (congrArg BeaconState.validators rest).trans validatorsE
  have slashingsI : input.slashings = state.slashings :=
    (congrArg BeaconState.slashings rest).trans slashingsE
  have exitI : input.exitBalanceToConsume = state.exitBalanceToConsume :=
    (congrArg BeaconState.exitBalanceToConsume rest).trans exitE
  refine ⟨input, computed, started, indexC ▸ proposerI, sync, validatorsI, slashingsI, exitI,
    (congrArg BeaconState.earliestExitEpoch rest).trans earliestE, fun _ => ?_, fun _ _ =>
      withinBudget_kept validatorsI frame.balancesMatch down
        ((congrArg BeaconState.pendingDeposits rest).trans pendingE) slashingsI
        ((congrArg BeaconState.inactivityScores rest).trans scoresE)
        ((congrArg BeaconState.depositBalanceToConsume rest).trans depositE) exitI⟩
  unfold expectedDepositCount
  rw [eth1Same, (congrArg BeaconState.eth1DepositIndex rest).trans indexE,
    (congrArg BeaconState.depositRequestsStartIndex rest).trans startE]

/-- Slashing a validator has room for each of its sums on a state far from the end of 64 bits. -/
private theorem slash_ok [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    -- Premise of the slashing step.
    (electra : .pectra ≤ fork) (gloas : fork < .glamsterdam)
    -- The divisors of a slashing are positive, as in the mainnet preset.
    (divisors : preset.SlashingDivisorsPositive fork)
    {input : BeaconState preset fork} {offender payee : ValidatorIndex}
    -- Premise of the slashing step.
    {guilty proposer : Validator} (offenderI : getValidator input offender = .ok guilty)
    -- Premise of the slashing step.
    (proposerI : getBeaconProposerIndex input = .ok payee)
    -- Premise of the slashing step.
    (foundI : getValidator input payee = .ok proposer)
    -- Premise of the slashing step.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Premise of the slashing step.
    (quotient : config.CHURN_LIMIT_QUOTIENT ≠ 0)
    -- Premise of the slashing step.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- Premise of the slashing step.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    {budget scoreBound : Nat} (holdsI : WithinBudget budget scoreBound input)
    -- Premise of the slashing step.
    (room : 8 * budget + 3 * (config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat) < 2 ^ 64)
    -- Premise of the slashing step.
    (window : (getCurrentEpoch input).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat < 2 ^ 64)
    {bound : Nat}
    -- Premise of the slashing step.
    (firstExit : (getCurrentEpoch input).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ bound)
    -- Premise of the slashing step.
    (queue : (input.earliestExitEpoch electra).toNat ≤ bound) (exits : ExitsBelow input bound)
    -- Premise of the slashing step.
    (exitRoom : bound + exitCost preset input + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1) :
    -- Resulting slashing invariant.
    ∃ slashed, slashValidator config input offender = .ok slashed := by
  have noGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt gloas
  -- Slashing the offender has room for each of its sums.
  have read := getValidator_eq_ok_iff.mp offenderI
  have inside : offender.toNat < input.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp read).1
  have sumLe := holdsI.effectiveBalanceSum_le
  have guiltyLe : guilty.effectiveBalance.toNat ≤ budget :=
    (effectiveBalance_le_effectiveBalanceSum (Array.mem_of_getElem? read)).trans sumLe
  have matchedI : BalancesMatch input := holdsI.matched
  have sizesI : input.balances.data.size = input.validators.data.size := matchedI
  have proposerInside : payee.toNat < input.balances.data.size := by
    rw [sizesI]
    exact (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp foundI)).1
  have balanceLe := balance_le_balanceSum input proposerInside
  have stakeLe := balanceSum_le_stakeSum matchedI
  have funded := holdsI.funded
  have carriedI := (holdsI.carried electra).2
  have vector : preset.EPOCHS_PER_SLASHINGS_VECTOR ≠ 0 := Uint64.ne_zero_of_neZero_toNat
  exact slashValidator_total_of_room divisors offenderI
    { exit := initiateValidatorExit_total_of_electra electra
        (by rw [ite_eq_right noGloas]; exact quotient) holdsI.within (by omega)
        (UInt64.pos_iff_ne_zero.mpr increment) minimum maximum inside
        firstExit queue exits
        (by unfold exitChurnCeiling; omega) exitRoom
      window := window
      vector := vector
      slashed := by
        intro amount ok
        have entry : amount ∈ input.slashings.elements.toList := by
          unfold readCircular at ok
          rw [dite_eq_right vector, Except.ok.injEq] at ok
          rw [← ok]
          simp
        have amountLe : amount.toNat ≤ slashedBalanceSum input :=
          List.le_sum_of_mem (List.mem_map_of_mem entry)
        have := holdsI.slashed
        omega
      reward := by
        intro _
        have weight : PROPOSER_WEIGHT.toNat = 8 := rfl
        have less : (guilty.effectiveBalance /
            (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT).toNat ≤
              guilty.effectiveBalance.toNat := by
          rw [UInt64.toNat_div]
          exact Nat.div_le_self _ _
        rw [weight]
        omega
      proposer := ⟨_, _, proposerI, getBalance_eq_ok_iff.mpr
        (Array.getElem?_eq_getElem proposerInside), by omega⟩
      balance := ⟨_, getBalance_eq_ok_iff.mpr
        (Array.getElem?_eq_getElem (sizesI ▸ inside))⟩ }

/-- With the evidence as the one operation, the operations do what the slashing does. -/
private theorem operations_evidence {checks : SignatureChecks}
    -- Premise of the slashing step.
    (electra : .pectra ≤ fork) (gloas : fork < .glamsterdam)
    {state input slashed : BeaconState preset fork} {key : Signatures.SecretKey} {seed : Bytes32}
    {block carrying : BeaconBlock preset fork} {evidence : AttesterSlashing preset fork}
    {parentSlot : Slot} (honest : HonestBlock config state key seed block)
    -- Premise of the slashing step.
    (body : carrying.body =
      { block.body with attesterSlashings := carrying.body.attesterSlashings })
    -- Premise of the slashing step.
    (attesters : carrying.body.attesterSlashings.data = #[evidence])
    -- Premise of the slashing step.
    (noAttestations : block.body.attestations.data = #[])
    -- Premise of the slashing step.
    (noDeposits : ∀ before : fork < .hegota, (block.body.deposits before).data = #[])
    -- Premise of the slashing step.
    (counted : expectedDepositCount input (Nat.lt_trans gloas (by decide)) = .ok 0)
    -- Premise of the slashing step.
    (punished : processAttesterSlashing config checks input evidence = .ok slashed) :
    -- Resulting slashing invariant.
    processOperations config checks input carrying.body parentSlot = .ok slashed := by
  have early : fork < .hegota := Nat.lt_trans gloas (by decide)
  have noGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt gloas
  have changed : processBlsToExecutionChanges config checks slashed carrying.body =
      .ok slashed := by
    rw [processBlsToExecutionChanges,
      BeaconBlockBody.credentialChanges_eq_empty (body := carrying.body)
        (by rw [body]; exact honest.changes)]
    rfl
  have proposers : carrying.body.proposerSlashings.data = #[] := by
    rw [body]
    exact honest.proposerSlashings
  have votes : carrying.body.attestations.data = #[] := by rw [body]; exact noAttestations
  have deposits : (carrying.body.deposits early).data = #[] := by rw [body]; exact noDeposits early
  have leaving : carrying.body.exits = #[] := by
    rw [body]
    exact honest.voluntaryExits
  obtain ⟨none1, none2, none3⟩ :
      (carrying.body.executionRequests ⟨electra, gloas⟩).deposits.data = #[] ∧
      (carrying.body.executionRequests ⟨electra, gloas⟩).withdrawals.data = #[] ∧
      (carrying.body.executionRequests ⟨electra, gloas⟩).consolidations.data = #[] := by
    rw [body]
    exact honest.requests ⟨electra, gloas⟩
  have one : (#[evidence] : Array _).foldlM (processAttesterSlashing config checks) input =
      .ok slashed := by
    rw [← Array.foldlM_toList]
    simp only [List.foldlM_cons, List.foldlM_nil, punished, bind, Except.bind, pure,
      Except.pure]
  unfold processOperations
  simp only [noGloas, ↓reduceDIte, counted, proposers, attesters, votes, deposits, leaving, one,
    Array.foldlM_empty, Array.size_empty, ensure, ↓reduceIte, bind,
    Except.bind, pure, Except.pure, changed, electra]
  unfold processExecutionRequests
  simp only [none1, none2, none3, Array.foldlM_empty, bind, Except.bind, pure, Except.pure]

/-- The empty sync aggregate passes after the slashing. -/
private theorem sync_after_slash [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    -- Premise of the slashing step.
    {checks : SignatureChecks} (during : .altair ≤ fork ∧ fork < .pq)
    {state input slashed : BeaconState preset fork} {evidence : AttesterSlashing preset fork}
    {offender : ValidatorIndex} {aggregate : SyncAggregate preset}
    -- Premise of the slashing step.
    (punished : processAttesterSlashing config checks input evidence = .ok slashed)
    -- Premise of the slashing step.
    (slashedOk : slashValidator config input offender = .ok slashed)
    -- Premise of the slashing step.
    (slotI : input.slot = state.slot) (rootsI : input.blockRoots = state.blockRoots)
    -- Premise of the slashing step.
    (syncS : slashed.currentSyncCommittee during = state.currentSyncCommittee during)
    -- Premise of the slashing step.
    (validatorsI : input.validators = state.validators)
    {budget scoreBound : Nat} (holdsI : WithinBudget budget scoreBound input)
    -- Premise of the slashing step.
    (fresh : state.latestBlockHeader.slot < state.slot) (roots : preset.RootsReachPreviousEpoch)
    -- Premise of the slashing step.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- Premise of the slashing step.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Premise of the slashing step.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- Premise of the slashing step.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- Premise of the slashing step.
    (rewardRoom :
      budget + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- Premise of the slashing step.
    (syncKeys : ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
      ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- Premise of the slashing step.
    (inside : offender.toNat < input.validators.data.size)
    -- Premise of the slashing step.
    (none : ∀ bit ∈ aggregate.syncCommitteeBits.bits.toList, bit = false)
    -- Premise of the slashing step.
    (infinity : aggregate.syncCommitteeSignature = Signatures.G2_POINT_AT_INFINITY) :
    -- Resulting slashing invariant.
    ∃ after, processSyncAggregate config checks slashed during aggregate = .ok after := by
  have matchedI : BalancesMatch input := holdsI.matched
  have sumLe := holdsI.effectiveBalanceSum_le
  -- The slashing keeps what the sync aggregate reads.
  have frameS := frame_processAttesterSlashing punished
  have sizesS := sameSizes_slashValidator slashedOk
  have sumS := effectiveBalanceSum_eq_of_effectiveKept sizesS.1 (effectiveKept_slash slashedOk)
  have slotS : slashed.slot = state.slot := frameS.slot.trans slotI
  have rootsS : slashed.blockRoots = state.blockRoots :=
    frameS.blockRoots.trans rootsI
  have withinS : slashed.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [sizesS.1]
    exact holdsI.within
  have rootedS : ∃ root,
      getBlockRootAtSlot slashed (Uint64.saturatingSub slashed.slot 1) = .ok root := by
    rw [getBlockRootAtSlot_congr slotS rootsS, slotS]
    have later := UInt64.lt_iff_toNat_lt.mp fresh
    have reach := roots.reach
    have two := roots.twoSlots
    have previousSlot := Uint64.toNat_saturatingSub state.slot 1
    rw [show (1 : UInt64).toNat = 1 from rfl] at previousSlot
    exact getBlockRootAtSlot_exists (by omega) (by omega) (by omega) (by omega)
  have slots : preset.SLOTS_PER_EPOCH ≠ 0 := fun zero => by
    have := roots.twoSlots
    rw [zero] at this
    simp at this
  have summedS : effectiveBalanceSum slashed ≤
      slashed.validators.data.size * preset.largestEffectiveBalance := by
    rw [sumS, sizesS.1]
    simpa [effectiveBalanceSum] using Base.sum_map_le (xs := input.validators.data.toList)
      (f := (·.effectiveBalance.toNat)) fun validator inside =>
        (UInt64.le_iff_toNat_le.mp (holdsI.capped validator (by simpa using inside))).trans
          (maxEffectiveBalanceAtFork_le_largestEffectiveBalance preset fork validator)
  have rewardedS := syncParticipantReward_exists (budget := budget) withinS (by omega) summedS
    increment scaled incrementLe slots Uint64.ne_zero_of_neZero_toNat
    (by rw [sizesS.1]; omega) (by rw [sizesS.1, validatorsI]; exact rewardRoom)
  have keysS : ∀ pubkey ∈ (slashed.currentSyncCommittee during).value.pubkeys.toList,
      ∃ validator ∈ slashed.validators.data.toList, validator.pubkey = pubkey := by
    intro pubkey member
    rw [syncS] at member
    obtain ⟨validator, inside, keyed⟩ := syncKeys pubkey member
    have listed : pubkey ∈ validatorKeys input := by
      unfold validatorKeys
      rw [validatorsI]
      exact List.mem_map.mpr ⟨validator, inside, keyed⟩
    exact List.mem_map.mp (frameS.pubkeysPrefix.subset listed)
  exact processSyncAggregate_none (config := config) (checks := checks) during
    none infinity rootedS rewardedS keysS withinS
    (frameS.balancesMatch matchedI)

/-- The steps of the block that carries the evidence pass, and slash the offender alone. -/
private theorem core [LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    -- Premise of the slashing step.
    (electra : .pectra ≤ fork) (gloas : fork < .glamsterdam)
    -- The divisors of a slashing are positive, as in the mainnet preset.
    (divisors : preset.SlashingDivisorsPositive fork)
    {checks : SignatureChecks}
    -- The state at the slot of the block, and the block of an honest proposer with no operation.
    {state : BeaconState preset fork} {key : Signatures.SecretKey} {seed : Bytes32}
    {block carrying : BeaconBlock preset fork} {engine : ExecutionEngine preset fork}
    (honest : HonestBlock config state key seed block)
    -- Premise of the slashing step.
    (noAttestations : block.body.attestations.data = #[])
    -- Premise of the slashing step.
    (noDeposits : ∀ before : fork < .hegota, (block.body.deposits before).data = #[])
    -- The proposer is not slashed, and its secret key signs any message for its public key.
    --
    -- EthLib proves this of BLS: `Signatures.sign_ok` and `Signatures.verify_sign`.
    {proposer : Validator} (found : getValidator state block.proposerIndex = .ok proposer)
    -- Premise of the slashing step.
    (signs : ∀ message, ∃ signature, Signatures.sign key message = .ok signature ∧
      checks.verify proposer.pubkey message signature = true)
    -- Premise of the slashing step.
    (unslashed : proposer.slashed = false)
    -- The evidence: two conflicting votes, each valid at the state, by one slashable validator.
    {evidence : AttesterSlashing preset fork} {offender : ValidatorIndex} {guilty : Validator}
    -- Premise of the slashing step.
    (first : evidence.attestation1.attestingIndices.data.toList = [offender])
    -- Premise of the slashing step.
    (second : evidence.attestation2.attestingIndices.data.toList = [offender])
    -- Premise of the slashing step.
    (conflict :
      isSlashableAttestationData evidence.attestation1.data evidence.attestation2.data = true)
    -- Premise of the slashing step.
    (valid1 : isValidIndexedAttestation config checks state evidence.attestation1 = .ok true)
    -- Premise of the slashing step.
    (valid2 : isValidIndexedAttestation config checks state evidence.attestation2 = .ok true)
    -- Premise of the slashing step.
    (offenderFound : getValidator state offender = .ok guilty)
    -- Premise of the slashing step.
    (slashable : isSlashableValidator guilty (getCurrentEpoch state) = true)
    -- Premise of the slashing step.
    (body : carrying = { block with
      body := { block.body with attesterSlashings := carrying.body.attesterSlashings } })
    -- Premise of the slashing step.
    (attesters : carrying.body.attesterSlashings.data = #[evidence])
    -- The slot has no block yet, and the vote on the deposit contract has room.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- Premise of the slashing step.
    (votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Premise of the slashing step.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The payload of the block passes after its header, whatever operations the body carries.
    (executes : ∀ headed, processBlockHeader state carrying = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config checks engine headed block.body bellatrix = .ok executed)
    -- Each key of the sync committee is in the registry.
    (syncKeys : ∀ during : .altair ≤ fork ∧ fork < .pq,
      ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- Conditions on the preset and the configuration, which mainnet meets.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (roots : preset.RootsReachPreviousEpoch)
    -- Premise of the slashing step.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Premise of the slashing step.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- Premise of the slashing step.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- Premise of the slashing step.
    (quotient : config.CHURN_LIMIT_QUOTIENT ≠ 0)
    -- Premise of the slashing step.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- Premise of the slashing step.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The stake and the slashed stake are within a budget, far from the end of 64 bits.
    {budget scoreBound : Nat} (holds : WithinBudget budget scoreBound state)
    -- Premise of the slashing step.
    (room : 8 * budget + 3 * (config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat) < 2 ^ 64)
    -- Premise of the slashing step.
    (rewardRoom :
      budget + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The slot and the exit queue are far from the end of 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- Premise of the slashing step.
    (window : (getCurrentEpoch state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat < 2 ^ 64)
    {bound : Nat}
    -- Premise of the slashing step.
    (firstExit : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ bound)
    -- Premise of the slashing step.
    (queue : (state.earliestExitEpoch electra).toNat ≤ bound) (exits : ExitsBelow state bound)
    -- Premise of the slashing step.
    (exitRoom : bound + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1) :
    -- Resulting slashing invariant.
    ∃ after, processBlock config checks engine state carrying = .ok after ∧
      -- Resulting slashing invariant.
      slashedFlag after offender = .ok true ∧
      -- Resulting slashing invariant.
      ∀ position, position ≠ offender.toNat →
        slashedFlagAt after position = slashedFlagAt state position := by
  have early : fork < .hegota := Nat.lt_trans gloas (by decide)
  have prePq : fork < .pq := Nat.lt_trans gloas (by decide)
  have noGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt gloas
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  have during : .altair ≤ fork ∧ fork < .pq := ⟨altair, prePq⟩
  obtain ⟨input, computed, started, proposerI, sync, validatorsI, slashingsI, exitI, earliestI,
    countI, budgetI⟩ := before_operations electra gloas apart honest
      body found signs unslashed fresh votesRoom periodFits executes
  have holdsI := budgetI _ _ holds
  have frameI := frame_operationsInput started
  have epochI : getCurrentEpoch input = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [frameI.slot]
  have offenderI : getValidator input offender = .ok guilty := by
    unfold getValidator
    rw [validatorsI]
    exact offenderFound
  -- The evidence stays valid after the first steps of the block.
  have keysKept : ∀ index validator, getValidator state index = .ok validator →
      ∃ current, getValidator input index = .ok current ∧ current.pubkey = validator.pubkey := by
    intro index validator read
    refine ⟨validator, ?_, rfl⟩
    unfold getValidator
    rw [validatorsI]
    exact read
  have validI1 := isValidIndexedAttestation_of_signerKeys prePq valid1
    (fun index _ validator read => keysKept index validator read)
    (by rw [frameI.forkVersions]) frameI.genesisValidatorsRoot
  have validI2 := isValidIndexedAttestation_of_signerKeys prePq valid2
    (fun index _ validator read => keysKept index validator read)
    (by rw [frameI.forkVersions]) frameI.genesisValidatorsRoot
  obtain ⟨slashed, slashedOk⟩ := slash_ok electra gloas divisors offenderI proposerI
    (by unfold getValidator; rw [validatorsI]; exact found) increment quotient minimum maximum
    holdsI room (by rw [epochI]; exact window) (by rw [epochI]; exact firstExit)
    (by rw [earliestI]; exact queue)
    (fun validator member => exits validator (validatorsI ▸ member))
    (by unfold exitCost at exitRoom ⊢; rw [validatorsI]; exact exitRoom)
  have inside : offender.toNat < input.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp offenderI)).1
  have punished : processAttesterSlashing config checks input evidence = .ok slashed := by
    rw [processAttesterSlashing_eq_slashValidator_of_valid_single first second conflict validI1
      validI2 offenderI (epochI ▸ slashable), slashedOk]
    rfl
  -- The other operations are empty.
  have counted : expectedDepositCount input early = .ok 0 := by
    rw [countI early, honest.deposits early, noDeposits early]
    rfl
  have operated : processOperations config checks input carrying.body
      state.latestBlockHeader.slot = .ok slashed :=
    operations_evidence electra gloas honest
      (congrArg BeaconBlock.body body) attesters noAttestations noDeposits counted punished
  obtain ⟨after, synced⟩ := sync_after_slash during (checks := checks) (state := state)
    punished slashedOk frameI.slot frameI.blockRoots
    ((processOperations_currentSyncCommittee during operated).trans (congrFun sync during))
    validatorsI holdsI fresh roots slotRoom increment scaled incrementLe rewardRoom
    (syncKeys during) inside (honest.syncBits during) (honest.syncSignature during)
  have processed : processBlock config checks engine state carrying = .ok after := by
    have synced' : processSyncAggregate config checks slashed during
        (carrying.body.syncAggregate during) = .ok after := by
      rw [body]
      exact synced
    simp only [processBlock, during, and_self, ↓reduceDIte, processBlockAltair, computed, operated,
      synced', bind, Except.bind]
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
  obtain ⟨flag, others⟩ := slashValidator_slashedFlag slashedOk
  refine ⟨_, processed, flag, fun position distinct => ?_⟩
  refine (others position distinct).trans ?_
  unfold slashedFlagAt
  rw [validatorsI]

/-- The proposer signs a block that passes its steps, with the root of the state after it. -/
private theorem sign_block [LawfulSszProjection (BeaconState preset fork)]
    -- Premise of the slashing step.
    (gloas : fork < .glamsterdam) {checks : SignatureChecks}
    {state after : BeaconState preset fork}
    {key : Signatures.SecretKey} {carrying : BeaconBlock preset fork}
    -- Premise of the slashing step.
    {engine : ExecutionEngine preset fork} (slot : carrying.slot = state.slot)
    -- Premise of the slashing step.
    {proposer : Validator} (found : getValidator state carrying.proposerIndex = .ok proposer)
    -- Premise of the slashing step.
    (signs : ∀ message, ∃ signature, Signatures.sign key message = .ok signature ∧
      checks.verify proposer.pubkey message signature = true)
    -- Premise of the slashing step.
    (processed : processBlock config checks engine state carrying = .ok after) :
    -- Resulting slashing invariant.
    ∃ signed : SignedBeaconBlock preset fork,
      signed.message = { carrying with stateRoot := signed.message.stateRoot } ∧
      -- Resulting slashing invariant.
      getBlockSignature config state signed.message key =
        .ok (signed.signature (Nat.lt_trans gloas (by decide))) ∧
      -- Resulting slashing invariant.
      applySignedBlock config checks engine state signed true = .ok after := by
  have prePq : fork < .pq := Nat.lt_trans gloas (by decide)
  obtain ⟨root, domain, signingRoot, rooted, domained, signingOk⟩ :=
    exists_signingRoot_of_processBlock processed (BeaconState.sized_of_lt gloas after)
  obtain ⟨signature, made, verified⟩ := signs (bytesOfVector signingRoot)
  have signatureOk : getBlockSignature config state { carrying with stateRoot := root } key =
      .ok signature := by
    rw [getBlockSignature, signAtEpoch, domained, mapError_ok_bind, signingOk, mapError_ok_bind,
      made]
    rfl
  have same : processBlock config checks engine state { carrying with stateRoot := root } =
      processBlock config checks engine state carrying := rfl
  refine ⟨⟨{ carrying with stateRoot := root }, fun _ => signature,
    fun _ => Vector.replicate _ 0⟩, rfl, signatureOk, ?_⟩
  refine applySignedBlock_eq_result
    { signatureOk := fun _ => ?_, processed := after, processedOk := same.trans processed,
      rootOk := fun _ => rooted }
  have domainDefault : getDomain config state DOMAIN_BEACON_PROPOSER = .ok domain := by
    rw [slot] at domained
    exact domained
  unfold verifyBlockSignature
  simp only [liftAccessor, liftSsz, found, domainDefault, signingOk, Except.mapError, bind,
    Except.bind, pure, Except.pure]
  refine congrArg Except.ok ?_
  unfold SignatureChecks.verifyAt
  rw [dite_eq_left prePq]
  exact verified

/-- A block with other attester slashings in its body. -/
private theorem carrying_exists (block : BeaconBlock preset fork)
    (evidence : AttesterSlashing preset fork)
    (oneFits : 1 ≤ (parameters preset fork).MAX_ATTESTER_SLASHINGS.toNat) :
    ∃ carrying : BeaconBlock preset fork, carrying = { block with
        body := { block.body with attesterSlashings := carrying.body.attesterSlashings } } ∧
      carrying.body.attesterSlashings.data = #[evidence] :=
  ⟨{ block with body := { block.body with
    attesterSlashings := .ofSszList ⟨#[evidence], oneFits⟩ } }, rfl, rfl⟩

/-- At Electra and at Fulu, whoever proposes next can punish a double or surround vote.

The proposer holds the two conflicting votes of one validator, with their valid signatures.

Put them into the block that it would have built with no operation.

That block, signed and with its state root, passes the state transition with every check on.

After it the offender is slashed, and no other validator gains or loses a slashed flag. -/
public theorem _root_.EthLib.Consensus.HonestBlock.punish_doubleVoter [LawfulSszType
    (BeaconBlockBody preset fork)]
    [LawfulSszProjection (BeaconState preset fork)] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    -- Premise of the slashing step.
    (electra : .pectra ≤ fork) (gloas : fork < .glamsterdam)
    -- The divisors of a slashing are positive, as in the mainnet preset.
    (divisors : preset.SlashingDivisorsPositive fork)
    {checks : SignatureChecks}
    -- The state at the slot of the block, and the block of an honest proposer with no operation.
    {state : BeaconState preset fork} {key : Signatures.SecretKey} {seed : Bytes32}
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork}
    (honest : HonestBlock config state key seed block)
    -- Premise of the slashing step.
    (noAttestations : block.body.attestations.data = #[])
    -- Premise of the slashing step.
    (noDeposits : ∀ before : fork < .hegota, (block.body.deposits before).data = #[])
    -- The proposer is not slashed, and its secret key signs any message for its public key.
    --
    -- EthLib proves this of BLS: `Signatures.sign_ok` and `Signatures.verify_sign`.
    {proposer : Validator} (found : getValidator state block.proposerIndex = .ok proposer)
    -- Premise of the slashing step.
    (signs : ∀ message, ∃ signature, Signatures.sign key message = .ok signature ∧
      checks.verify proposer.pubkey message signature = true)
    -- Premise of the slashing step.
    (unslashed : proposer.slashed = false)
    -- The evidence: two conflicting votes, each valid at the state, by one slashable validator.
    {evidence : AttesterSlashing preset fork} {offender : ValidatorIndex} {guilty : Validator}
    -- Premise of the slashing step.
    (first : evidence.attestation1.attestingIndices.data.toList = [offender])
    -- Premise of the slashing step.
    (second : evidence.attestation2.attestingIndices.data.toList = [offender])
    -- Premise of the slashing step.
    (conflict :
      isSlashableAttestationData evidence.attestation1.data evidence.attestation2.data = true)
    -- Premise of the slashing step.
    (valid1 : isValidIndexedAttestation config checks state evidence.attestation1 = .ok true)
    -- Premise of the slashing step.
    (valid2 : isValidIndexedAttestation config checks state evidence.attestation2 = .ok true)
    -- Premise of the slashing step.
    (offenderFound : getValidator state offender = .ok guilty)
    -- Premise of the slashing step.
    (slashable : isSlashableValidator guilty (getCurrentEpoch state) = true)
    -- A block may carry an attester slashing.
    (oneFits : 1 ≤ (parameters preset fork).MAX_ATTESTER_SLASHINGS.toNat)
    -- The slot has no block yet, and the vote on the deposit contract has room.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- Premise of the slashing step.
    (votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- Premise of the slashing step.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The payload of the block passes after its header, whatever operations the body carries.
    (executes : ∀ body headed, processBlockHeader state { block with body } = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
        processBlockExecution config checks engine headed block.body bellatrix = .ok executed)
    -- Each key of the sync committee is in the registry.
    (syncKeys : ∀ during : .altair ≤ fork ∧ fork < .pq,
      ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- Conditions on the preset and the configuration, which mainnet meets.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (roots : preset.RootsReachPreviousEpoch)
    -- Premise of the slashing step.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- Premise of the slashing step.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- Premise of the slashing step.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- Premise of the slashing step.
    (quotient : config.CHURN_LIMIT_QUOTIENT ≠ 0)
    -- Premise of the slashing step.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- Premise of the slashing step.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The stake and the slashed stake are within a budget, far from the end of 64 bits.
    {budget scoreBound : Nat} (holds : WithinBudget budget scoreBound state)
    -- Premise of the slashing step.
    (room : 8 * budget + 3 * (config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat) < 2 ^ 64)
    -- Premise of the slashing step.
    (rewardRoom :
      budget + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The slot and the exit queue are far from the end of 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- Premise of the slashing step.
    (window : (getCurrentEpoch state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat < 2 ^ 64)
    {bound : Nat}
    -- Premise of the slashing step.
    (firstExit : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ bound)
    -- Premise of the slashing step.
    (queue : (state.earliestExitEpoch electra).toNat ≤ bound) (exits : ExitsBelow state bound)
    -- Premise of the slashing step.
    (exitRoom : bound + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1) :
    -- Resulting slashing invariant.
    ∃ (signed : SignedBeaconBlock preset fork) (after : BeaconState preset fork),
      -- It is the block of the proposer for this slot, and it carries the evidence.
      signed.message = { block with
        body := { block.body with
          attesterSlashings := signed.message.body.attesterSlashings }
        stateRoot := signed.message.stateRoot } ∧
      signed.message.body.attesterSlashings.data = #[evidence] ∧
      getBlockSignature config state signed.message key =
        .ok (signed.signature (Nat.lt_trans gloas (by decide))) ∧
      -- The chain accepts it, with its signature and its state root checked.
      applySignedBlock config checks engine state signed true = .ok after ∧
      -- The offender is slashed, and nobody else is.
      slashedFlag after offender = .ok true ∧
      ∀ position, position ≠ offender.toNat →
        slashedFlagAt after position = slashedFlagAt state position := by
  obtain ⟨carrying, body, attesters⟩ := carrying_exists block evidence oneFits
  have slotC : carrying.slot = state.slot := by rw [body]; exact honest.slot
  have indexC : carrying.proposerIndex = block.proposerIndex := by rw [body]
  obtain ⟨after, processed, flag, others⟩ := core electra gloas divisors honest
    noAttestations noDeposits found signs unslashed first second conflict valid1 valid2
    offenderFound slashable body attesters fresh votesRoom periodFits
    (fun headed ok => executes carrying.body headed (by rw [body] at ok ⊢; exact ok)) syncKeys
    apart roots increment scaled incrementLe quotient minimum maximum holds room rewardRoom
    slotRoom window firstExit queue exits exitRoom
  obtain ⟨signed, message, signatureOk, applied⟩ := sign_block gloas slotC
    (by rw [indexC]; exact found) signs processed
  have list : signed.message.body.attesterSlashings = carrying.body.attesterSlashings := by
    rw [message]
  refine ⟨signed, after, ?_, by rw [list]; exact attesters, signatureOk, applied, flag, others⟩
  rw [list]
  exact message.trans (congrArg (fun other : BeaconBlock preset fork =>
    { other with stateRoot := signed.message.stateRoot }) body)


end EthLib.Consensus.PunishableOffence
