module

public import EthLib.Consensus.Proofs.HonestBlock
public import EthLib.Consensus.Proofs.Transition.AttesterSlashingAccepted
public import EthLib.Consensus.Proofs.Transition.Totality.SlashValidator
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
import EthLib.Consensus.Proofs.HonestBlockDeposits
import EthLib.Consensus.Proofs.Transition.Totality.EpochBeforeAltair

/-!
# An honest proposer slashes a double voter

At Electra and Fulu, a block of an honest proposer with one attester slashing passes the transition.

It slashes the offender alone.

From Fulu, fork choice rejects such a block at `ATTESTER_SLASHINGS_DISABLED_EPOCH` or later.

EIP-8560 at ac34b0a5761332f33805f910d6aab52ccc495954, §Blocks, sets this rule.

So from that epoch an honest proposer includes none, although the state transition accepts it.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Cryptography.Bls
open EthLib.Serialization.Ssz EthLib.Serialization.Ssz.SszType

variable {preset : Preset} {fork : Fork} {config : Config}

/-- From Electra to Fulu, slashing a validator passes when the budget and the exit queue leave room.

The state must be within a budget with room in 64 bits, and its exit queue at most a bound. -/
private theorem slashValidator_exists_of_budget [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    -- The fork is Electra or Fulu.
    (electra : .pectra ≤ fork) (beforeGloas : fork < .glamsterdam)
    -- The divisors of a slashing are positive.
    (divisors : preset.SlashingDivisorsPositive fork)
    {state : BeaconState preset fork} {offender proposerIndex : ValidatorIndex}
    {guilty proposer : Validator}
    -- The registry holds the offender.
    (offenderFound : getValidator state offender = .ok guilty)
    -- The proposer of the slot is at `proposerIndex`.
    (proposes : getBeaconProposerIndex state = .ok proposerIndex)
    -- The registry holds the proposer.
    (found : getValidator state proposerIndex = .ok proposer)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The churn limit quotient is not 0.
    (quotient : config.CHURN_LIMIT_QUOTIENT ≠ 0)
    -- The least churn is at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- The largest churn of activations and exits is at least one increment.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The state is within a budget and a bound on inactivity scores.
    {budget scoreBound : Nat} (holds : WithinBudget budget scoreBound state)
    -- Eight budgets and three times the least churn plus one increment fit in 64 bits.
    (room : 8 * budget + 3 * (config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat) < 2 ^ 64)
    -- The vector of slashings, read from the current epoch, fits in 64 bits.
    (window : (getCurrentEpoch state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat < 2 ^ 64)
    {bound : Nat}
    -- The bound `bound` is at least the first epoch at which an exit may start now.
    (firstExit : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ bound)
    -- The exit queue ends at or before `bound`.
    (queue : (state.earliestExitEpoch electra).toNat ≤ bound)
    -- Each exit epoch already set is at most `bound`.
    (exits : ExitsBelow state bound)
    -- The bound, the cost of every possible exit and the withdrawal delay fit in 64 bits.
    (exitRoom : bound + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1) :
    -- Slashing the offender passes.
    ∃ slashed, slashValidator config state offender = .ok slashed := by
  have noGloas : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt beforeGloas
  have read := getValidator_eq_ok_iff.mp offenderFound
  have inside : offender.toNat < state.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp read).1
  -- The offender's effective balance, the proposer's balance and the slashings fit the budget.
  have sumLe := holds.effectiveBalanceSum_le
  have guiltyLe : guilty.effectiveBalance.toNat ≤ budget :=
    (effectiveBalance_le_effectiveBalanceSum (Array.mem_of_getElem? read)).trans sumLe
  have sizes : state.balances.data.size = state.validators.data.size := holds.matched
  have proposerInside : proposerIndex.toNat < state.balances.data.size := by
    rw [sizes]
    exact (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
  have balanceLe := balance_le_balanceSum state proposerInside
  have stakeLe := balanceSum_le_stakeSum holds.matched
  have funded := holds.funded
  have carried := (holds.carried electra).2
  have vector : preset.EPOCHS_PER_SLASHINGS_VECTOR ≠ 0 := Uint64.ne_zero_of_neZero_toNat
  exact slashValidator_total_of_room divisors offenderFound
    { exit := initiateValidatorExit_total_of_electra electra
        (by rw [ite_eq_right noGloas]; exact quotient) holds.within (by omega)
        (UInt64.pos_iff_ne_zero.mpr increment) minimum maximum inside firstExit queue exits
        (by unfold exitChurnCeiling; omega) exitRoom
      window := window
      vector := vector
      slashed := by
        intro amount ok
        have entry : amount ∈ state.slashings.elements.toList := by
          unfold readCircular at ok
          rw [dite_eq_right vector, Except.ok.injEq] at ok
          rw [← ok]
          simp
        have amountLe : amount.toNat ≤ slashedBalanceSum state :=
          List.le_sum_of_mem (List.mem_map_of_mem entry)
        have := holds.slashed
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
      proposer := ⟨_, _, proposes, getBalance_eq_ok_iff.mpr
        (Array.getElem?_eq_getElem proposerInside), by omega⟩
      balance := ⟨_, getBalance_eq_ok_iff.mpr
        (Array.getElem?_eq_getElem (sizes ▸ inside))⟩ }

/-- At Electra and Fulu, a block that punishes a double or surround vote passes the transition.

It carries the two signed votes as one attester slashing, and slashes the offender alone.

From Fulu, fork choice rejects it at the epoch `ATTESTER_SLASHINGS_DISABLED_EPOCH` or later.

EIP-8560, §Blocks. -/
theorem HonestBlock.applySignedBlock_withAttesterSlashing
    [LawfulSszType (BeaconBlockBody preset fork)] [LawfulSszType (BeaconState preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat] [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The fork is before Gloas.
    (beforeGloas : fork < .glamsterdam)
    -- The divisors of a slashing are positive, as in the mainnet preset.
    (divisors : preset.SlashingDivisorsPositive fork)
    -- The state at the slot of the block, and the block of an honest proposer with key `key`.
    {state : BeaconState preset fork} {key : Signatures.SecretKey}
    {block : BeaconBlock preset fork} {engine : ExecutionEngine preset fork}
    (honest : HonestBlock config state key block)
    -- The block carries no attestation.
    (noAttestations : block.body.attestations.data = #[])
    -- Before Heze, the block carries no deposit.
    (noDeposits : ∀ before : fork < .heze, (block.body.deposits before).data = #[])
    -- The proposer holds the public key of the secret key, and is not slashed.
    (owned : ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.pubkey = Signatures.skToPk key ∧ validator.slashed = false)
    {slashing : AttesterSlashing preset fork} {slashings : AttesterSlashings preset fork}
    -- The list `slashings` of attester slashings holds `slashing` alone.
    (evidence : slashings.data = #[slashing])
    {offender : ValidatorIndex} {guilty : Validator}
    -- The first vote of the slashing names the validator `offender` alone.
    (first : slashing.attestation1.attestingIndices.data.toList = [offender])
    -- The second vote names `offender` alone too.
    (second : slashing.attestation2.attestingIndices.data.toList = [offender])
    -- The two votes are a double or surround vote.
    (conflict :
      isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true)
    -- The offender is the validator `guilty`.
    (offenderFound : getValidator state offender = .ok guilty)
    -- It is slashable at the current epoch: not slashed, activated, not withdrawable.
    (slashable : isSlashableValidator guilty (getCurrentEpoch state) = true)
    -- The key of `guilty` signs the first vote in the attester domain at its target epoch.
    (signedFirst : SignsAttestationAt config .bls state guilty.pubkey slashing.attestation1.data
      slashing.attestation1.signature)
    -- It signs the second vote in the same way.
    (signedSecond : SignsAttestationAt config .bls state guilty.pubkey slashing.attestation2.data
      slashing.attestation2.signature)
    -- The state holds no block at its slot yet.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- Before Heze, the votes on the deposit contract leave room for one more in the period.
    (votesRoom : ∀ before : fork < .heze, (state.eth1DataVotes before).data.size <
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The number of slots of a voting period fits in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- With that list, the execution part of the block passes after its header, an assumption.
    (executes : ∀ headed, processBlockHeader state
        { block with body := { block.body with attesterSlashings := slashings } } = .ok headed →
      ∀ bellatrix : .bellatrix ≤ fork, ∃ executed, processBlockExecution config .bls engine headed
        { block.body with attesterSlashings := slashings } bellatrix = .ok executed)
    -- Each key of the current sync committee is the key of a validator of the registry.
    (syncKeys : ∀ altair : .altair ≤ fork,
      ∀ pubkey ∈ (state.currentSyncCommittee altair).value.pubkeys.toList,
        ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey)
    -- The mixes span more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The buffer of block roots reaches the first slot of the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- The increment of effective balance is not 0.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- One increment is at most the largest effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- The churn limit quotient is not 0.
    (quotient : config.CHURN_LIMIT_QUOTIENT ≠ 0)
    -- The least churn is at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- The largest churn of activations and exits is at least one increment.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The state is within a budget and a bound on inactivity scores.
    {budget scoreBound : Nat} (holds : WithinBudget budget scoreBound state)
    -- Eight budgets and three times the least churn plus one increment fit in 64 bits.
    (room : 8 * budget + 3 * (config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat) < 2 ^ 64)
    -- The budget plus 64 base reward bounds per validator fits in 64 bits.
    (rewardRoom :
      budget + state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    -- The slot plus the length of the buffer of block roots fits in 64 bits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The vector of slashings, read from the current epoch, fits in 64 bits.
    (window : (getCurrentEpoch state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat < 2 ^ 64)
    {bound : Nat}
    -- The bound `bound` is at least the first epoch at which an exit may start now.
    (firstExit : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ bound)
    -- The exit queue ends at or before `bound`.
    (queue : (state.earliestExitEpoch electra).toNat ≤ bound)
    -- Each exit epoch already set is at most `bound`.
    (exits : ExitsBelow state bound)
    -- The bound, the cost of every possible exit and the withdrawal delay fit in 64 bits.
    (exitRoom : bound + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1) :
    -- The state `after` the block has a root `root`.
    ∃ (after : BeaconState preset fork) (root : Root) (signature : BLSSignature),
      hashTreeRoot after = .ok root ∧
      -- The proposer signs the block with that list and that state root.
      getBlockSignature config state { block with
        body := { block.body with attesterSlashings := slashings }, stateRoot := root } key =
          .ok signature ∧
      -- The signed block passes the step of a run with its signature and state root checked.
      applySignedBlock config .bls engine state
        { message := { block with
            body := { block.body with attesterSlashings := slashings }, stateRoot := root },
          signature } true = .ok after ∧
      -- The offender is slashed.
      slashedFlag after offender = .ok true ∧
      -- No other validator gains or loses a slashed flag.
      ∀ position, position ≠ offender.toNat →
        slashedFlagAt after position = slashedFlagAt state position := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  obtain ⟨proposer, found, pubkey, notSlashed⟩ := owned
  -- The block that carries the slashing.
  set carrying : BeaconBlock preset fork :=
    { block with body := { block.body with attesterSlashings := slashings } }
  -- The steps before the operations pass, and keep what the slashing and the aggregate read.
  obtain ⟨input, computed, proposerI, kept, -, -, -, -, earliestI⟩ :=
    stateBeforeOperations_honestBlock_deposits apart honest rfl
      ⟨proposer, found, pubkey, notSlashed⟩ fresh votesRoom periodFits
      (fun later => absurd later (Nat.not_le_of_lt beforeGloas)) (fun _ => executes)
      (fun later => absurd later (Nat.not_le_of_lt beforeGloas))
  have holdsI := kept.budget _ _ holds
  have validatorsI := kept.validators
  have epochI : getCurrentEpoch input = getCurrentEpoch state := by
    unfold getCurrentEpoch
    rw [kept.slot]
  have read : ∀ index, getValidator input index = getValidator state index := fun _ => by
    unfold getValidator
    rw [validatorsI]
  -- The signatures still verify, since the steps keep the fork versions and the genesis root.
  have resigned : ∀ data signature,
      SignsAttestationAt config .bls state guilty.pubkey data signature →
        SignsAttestationAt config .bls input guilty.pubkey data signature := by
    intro data signature ⟨domain, root, domained, rooted, verifies⟩
    refine ⟨domain, root, ?_, rooted, verifies⟩
    unfold getDomain at domained ⊢
    rw [kept.forkVersions, kept.genesisValidatorsRoot]
    exact domained
  -- The offender can be slashed, and the slashing does exactly that.
  obtain ⟨slashed, slashedOk⟩ := slashValidator_exists_of_budget electra beforeGloas divisors
    ((read offender).trans offenderFound) proposerI ((read _).trans found) increment
    quotient minimum maximum holdsI room (by rw [epochI]; exact window)
    (by rw [epochI]; exact firstExit)
    (by rw [earliestI]; exact queue)
    (fun validator member => exits validator (validatorsI ▸ member))
    (by unfold exitCost at exitRoom ⊢; rw [validatorsI]; exact exitRoom)
  have punished : processAttesterSlashing config .bls input slashing = .ok slashed := by
    rw [processAttesterSlashing_eq_slashValidator_of_single first second conflict
      ((read offender).trans offenderFound) (epochI ▸ slashable)
      (resigned _ _ signedFirst) (resigned _ _ signedSecond), slashedOk]
    rfl
  -- The other operations are empty.
  have counted : ∀ before : fork < .heze,
      expectedDepositCount input before = .ok (block.body.deposits before).data.size := by
    intro before
    rw [kept.deposits before, honest.deposits before]
  have operated : processOperations config .bls input carrying.body
      state.latestBlockHeader.slot = .ok slashed := by
    refine processOperations_honest (slashed := slashed) (attested := slashed) honest rfl counted
      ?_ ?_ (fun before => ?_) (fun later => absurd later (Nat.not_le_of_lt beforeGloas))
    · rw [evidence]
      simp only [List.foldlM_cons, List.foldlM_nil, punished, bind, Except.bind, pure,
        Except.pure]
    · rw [noAttestations]
      rfl
    · rw [noDeposits before]
      rfl
  -- The slashing keeps what the empty sync aggregate reads.
  have frameS := frame_processAttesterSlashing punished
  have sizesS := sameSizes_slashValidator slashedOk
  have sumS := effectiveBalanceSum_eq_of_effectiveKept sizesS.1 (effectiveKept_slash slashedOk)
  have slotS : slashed.slot = state.slot := frameS.slot.trans kept.slot
  have rootsS : slashed.blockRoots = state.blockRoots := frameS.blockRoots.trans kept.blockRoots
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
    exact holdsI.effectiveBalanceSum_le_largest
  -- The registry holds the offender, so it is not empty.
  have offenderInside : offender.toNat < input.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp
      (getValidator_eq_ok_iff.mp ((read offender).trans offenderFound))).1
  have sumLe := holdsI.effectiveBalanceSum_le
  have rewardedS := syncParticipantReward_exists withinS summedS increment scaled incrementLe
    slots Uint64.ne_zero_of_neZero_toNat (by rw [sizesS.1]; omega)
    (by rw [sumS, sizesS.1, validatorsI]; omega)
  have keysS : ∀ pubkey ∈ (slashed.currentSyncCommittee altair).value.pubkeys.toList,
      ∃ validator ∈ slashed.validators.data.toList, validator.pubkey = pubkey := by
    intro pubkey member
    rw [(processOperations_currentSyncCommittee altair operated).trans
      (congrFun kept.syncCommittee altair)] at member
    obtain ⟨validator, inside, keyed⟩ := syncKeys altair pubkey member
    have listed : pubkey ∈ validatorKeys input := by
      unfold validatorKeys
      rw [validatorsI]
      exact List.mem_map.mpr ⟨validator, inside, keyed⟩
    exact List.mem_map.mp (frameS.pubkeysPrefix.subset listed)
  obtain ⟨after, synced⟩ := processSyncAggregate_none (config := config) altair
    (honest.syncBits altair) (honest.syncSignature altair) rootedS rewardedS keysS withinS
    (frameS.balancesMatch holdsI.matched)
  -- The block steps pass, and the sync aggregate keeps every slashed flag.
  have processed : processBlock config .bls engine state carrying = .ok after := by
    obtain ⟨started, rfl⟩ := stateBeforeOperations_ok computed
    refine processBlock_eq_result ⟨started, slashed, operated, after, fun _ => ?_,
      fun early => absurd altair (Nat.not_le_of_lt early)⟩
    exact synced
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
  obtain ⟨flag, others⟩ := slashValidator_slashedFlag slashedOk
  obtain ⟨root, signature, rooted, signatureOk, applied⟩ :=
    applySignedBlock_of_processBlock (block := carrying) honest.slot ⟨proposer, found, pubkey⟩
      processed (fun later => absurd later (Nat.not_le_of_lt beforeGloas))
  refine ⟨_, root, signature, rooted, signatureOk, applied, flag, fun position distinct => ?_⟩
  refine (others position distinct).trans ?_
  unfold slashedFlagAt
  rw [validatorsI]

end EthLib.Consensus
