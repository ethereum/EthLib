module

public import EthLib.Consensus.Proofs.HonestBlockInput
public import EthLib.Consensus.Proofs.Transition.BlockLedger
public import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
import Batteries.Data.UInt

/-!
# Proofs: the deposit steps of a block accept the deposits that are due

Each deposit needs a Merkle proof to the deposit root, at the next deposit index.

It then adds a validator, raises a balance or waits in the pending deposits, with room for each.

The deposits keep the frame of a block and the flags of each validator already in the registry.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz SszType

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The next deposit index plus the number of deposits that a block must carry fits in 64 bits.

The count is at most the deposits left in the deposit contract, and is zero from Fulu. -/
theorem expectedDepositCount_index_lt {state : BeaconState preset fork} {before : fork < .hegota}
    {count : Nat} (expected : expectedDepositCount state before = .ok count) :
    (state.eth1DepositIndex before).toNat + count < 2 ^ 64 := by
  have indexLt := (state.eth1DepositIndex before).toNat_lt
  have countLt := (state.eth1Data before).depositCount.toNat_lt
  unfold expectedDepositCount at expected
  split at expected
  · cases expected
    omega
  split at expected
  · rename_i electra
    cases expected
    split
    · -- The count is at most the deposits left below the limit, which is at most the count.
      rename_i below
      have belowNat := UInt64.lt_iff_toNat_lt.mp below
      have limitLe : (min (state.eth1Data before).depositCount
          (state.depositRequestsStartIndex ⟨electra, before⟩)).toNat ≤
            (state.eth1Data before).depositCount.toNat := by
        rw [UInt64.toNat_min]
        exact Nat.min_le_left _ _
      have takeLe : (min preset.MAX_DEPOSITS (min (state.eth1Data before).depositCount
          (state.depositRequestsStartIndex ⟨electra, before⟩) -
            state.eth1DepositIndex before)).toNat ≤
          (min (state.eth1Data before).depositCount
            (state.depositRequestsStartIndex ⟨electra, before⟩)).toNat -
              (state.eth1DepositIndex before).toNat := by
        rw [UInt64.toNat_min, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt below)]
        exact Nat.min_le_right _ _
      omega
    · omega
  · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, subChecked_ok_iff,
      pure, Except.pure, Except.ok.injEq] at expected
    obtain ⟨outstanding, ⟨le, taken⟩, rfl⟩ := expected
    rw [UInt64.toNat_min]
    have := Nat.min_le_right preset.MAX_DEPOSITS.toNat outstanding.toNat
    omega

/-- The balances sum to at most the stake sum, when there is one balance for each validator. -/
theorem balanceSum_le_stakeSum {state : BeaconState preset fork} (matched : BalancesMatch state) :
    balanceSum state ≤ stakeSum state := by
  unfold BalancesMatch at matched
  unfold balanceSum stakeSum
  -- The balances are the second items of the zip with the registry, and each is at most its max.
  conv_lhs => rw [← List.map_snd_zip (l₁ := state.validators.data.toList)
    (l₂ := state.balances.data.toList) (by simp [matched]), List.map_map]
  exact (List.map_zip_eq_zipWith (f := fun pair : Validator × UInt64 =>
    max pair.1.effectiveBalance.toNat pair.2.toNat)) ▸
      sum_map_le_sum_map fun pair _ => Nat.le_max_right _ _

/-! ## One deposit -/

/-- A deposit of a block passes when its proof is valid and the state has room for it. -/
theorem processDeposit_exists_ok
    -- The fork is before Heze.
    (before : fork < .hegota) {state : BeaconState preset fork}
    -- The deposit `deposit`.
    {deposit : Deposit}
    -- The increment is not zero, so a new validator gets an effective balance.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The proof of the deposit leads to the deposit root at the next deposit index.
    (proven : ∃ leaf, hashTreeRoot deposit.data = .ok leaf ∧
      isValidMerkleBranch leaf deposit.proof.toList (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
        (state.eth1DepositIndex before).toNat (state.eth1Data before).depositRoot = true)
    -- The next deposit index plus one fits in 64 bits.
    (indexRoom : (state.eth1DepositIndex before).toNat + 1 < 2 ^ 64)
    -- The registry has room for one more validator.
    (registryRoom : state.validators.data.size < preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- From Electra, the pending deposits have room for one more entry.
    (pendingRoom : ∀ electra : .pectra ≤ fork,
      (state.pendingDeposits electra).data.size < preset.PENDING_DEPOSITS_LIMIT.toNat)
    -- Before Electra, the sum of the balances plus the amount is below `2^64`.
    (funded : fork < .pectra → balanceSum state + deposit.data.amount.toNat < 2 ^ 64)
    -- The balances have one entry per validator.
    (matched : BalancesMatch state)
    -- From Altair, the two lists of participation flags have one entry per validator.
    (sized : ParticipationMatches state)
    -- From Altair, the inactivity scores have one entry per validator.
    (scored : InactivityScoresMatch state) :
    -- The deposit passes, with a state `after`.
    ∃ after, processDeposit config checks before state deposit = .ok after ∧
      -- The registry grows by at most one.
      after.validators.data.size ≤ state.validators.data.size + 1 ∧
      -- From Electra, the pending deposits grow by at most one.
      (∀ electra : .pectra ≤ fork, (after.pendingDeposits electra).data.size ≤
        (state.pendingDeposits electra).data.size + 1) ∧
      -- Before Electra, the sum of the balances grows by at most the amount.
      (fork < .pectra → balanceSum after ≤ balanceSum state + deposit.data.amount.toNat) ∧
      -- From Altair, the participation flags and inactivity scores keep one entry per validator.
      ParticipationMatches after ∧ InactivityScoresMatch after := by
  obtain ⟨leaf, leafOk, valid⟩ := proven
  -- The next deposit index is one more, and fits in 64 bits.
  obtain ⟨next, named⟩ := Uint64.exists_toNat_eq indexRoom
  have nextOk : addChecked (state.eth1DepositIndex before) 1 = .ok next :=
    addChecked_ok_iff.mpr ⟨indexRoom, named⟩
  suffices applied : ∃ after, applyDeposit config checks
      { state with eth1DepositIndex := fun _ => next } deposit.data.pubkey
      deposit.data.withdrawalCredentials deposit.data.amount deposit.data.signature = .ok after ∧
      after.validators.data.size ≤ state.validators.data.size + 1 ∧
      (∀ electra : .pectra ≤ fork, (after.pendingDeposits electra).data.size ≤
        (state.pendingDeposits electra).data.size + 1) ∧
      (fork < .pectra → balanceSum after ≤ balanceSum state + deposit.data.amount.toNat) ∧
      ParticipationMatches after ∧ InactivityScoresMatch after by
    obtain ⟨after, appliedOk, facts⟩ := applied
    refine ⟨after, ?_, facts⟩
    simp only [processDeposit, liftSsz, leafOk, Except.mapError, valid, ensure, ↓reduceIte,
      liftAccessor, liftArith, nextOk, bind, Except.bind]
    exact appliedOk
  by_cases electra : .pectra ≤ fork
  · -- From Electra the deposit waits in the pending deposits, after a new key gets a validator.
    have notEarly : ¬ fork < .pectra := Nat.not_lt_of_le electra
    have appended : ∀ (middle : BeaconState preset fork),
        middle.pendingDeposits = state.pendingDeposits → ∀ deposit : PendingDeposit,
          ∃ after, addPendingDeposit middle electra deposit = .ok after ∧
            after.validators = middle.validators ∧
            (after.pendingDeposits electra).data.size =
              (state.pendingDeposits electra).data.size + 1 ∧
            (ParticipationMatches middle → ParticipationMatches after) ∧
            (InactivityScoresMatch middle → InactivityScoresMatch after) := by
      intro middle same deposit
      have room := pendingRoom electra
      rw [← same] at room
      obtain ⟨pending, pendingOk⟩ : ∃ pending,
          appendWithinLimit (middle.pendingDeposits electra) deposit = .ok pending := by
        unfold appendWithinLimit
        rw [dite_eq_left (Serialization.Ssz.withinBound_forkLimit_none fun _ => by omega)]
        exact ⟨_, rfl⟩
      refine ⟨{ middle with pendingDeposits := fun _ => pending }, ?_, rfl, ?_, id, id⟩
      · simp only [addPendingDeposit, pendingOk, bind, Except.bind, pure, Except.pure]
      · show pending.data.size = _
        rw [appendWithinLimit_data pendingOk, Array.size_push, same]
    obtain ⟨verdict, verdictOk⟩ := isValidDepositSignature_exists_ok config checks
      deposit.data.pubkey deposit.data.withdrawalCredentials deposit.data.amount
      deposit.data.signature
    rw [applyDeposit, dite_eq_left electra]
    unfold applyDepositElectra
    split
    · simp only [verdictOk, bind, Except.bind]
      cases verdict
      · -- A new key with an invalid signature changes nothing but the index.
        exact ⟨_, rfl, by simp, fun _ => by simp, fun early => absurd early notEarly, sized,
          scored⟩
      · -- A new key with a valid signature gets a validator with no balance.
        obtain ⟨added, addedOk⟩ := addValidatorToRegistry_exists_ok increment
          (state := { state with eth1DepositIndex := fun _ => next }) matched sized scored
          registryRoom deposit.data.pubkey deposit.data.withdrawalCredentials 0 .none
        have pendingA : added.pendingDeposits = state.pendingDeposits := by
          obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok addedOk
          rfl
        obtain ⟨after, pendingOk, validatorsA, pendingSize, sizedA, scoredA⟩ := appended added
          pendingA ⟨deposit.data.pubkey, deposit.data.withdrawalCredentials, deposit.data.amount,
            deposit.data.signature, GENESIS_SLOT⟩
        obtain ⟨sizedM, scoredM⟩ := addValidatorToRegistry_matches addedOk sized scored
        refine ⟨after, ?_, ?_, fun _ => by rw [pendingSize], fun early => absurd early notEarly,
          sizedA sizedM, scoredA scoredM⟩
        · simp only [↓reduceIte, addedOk, liftAccessor, pendingOk, Except.mapError]
        · rw [validatorsA, addValidatorToRegistry_validators_eq_push addedOk, Array.size_push]
    · -- A known key waits in the pending deposits.
      obtain ⟨after, pendingOk, validatorsA, pendingSize, sizedA, scoredA⟩ := appended
        { state with eth1DepositIndex := fun _ => next } rfl
        ⟨deposit.data.pubkey, deposit.data.withdrawalCredentials, deposit.data.amount,
          deposit.data.signature, GENESIS_SLOT⟩
      refine ⟨after, ?_, by rw [validatorsA]; exact Nat.le_succ _, fun _ => by rw [pendingSize],
        fun early => absurd early notEarly, sizedA sized, scoredA scored⟩
      simp only [liftAccessor, pendingOk, Except.mapError]
  · -- Before Electra the deposit applies at once.
    have early : fork < .pectra := Nat.lt_of_not_le electra
    obtain ⟨after, appliedOk⟩ := applyPendingDeposit_exists_ok config checks
      (state := { state with eth1DepositIndex := fun _ => next })
      ⟨deposit.data.pubkey, deposit.data.withdrawalCredentials, deposit.data.amount,
        deposit.data.signature, GENESIS_SLOT⟩ increment (Nat.lt_trans early (by decide)) matched
        sized scored registryRoom (funded early)
    obtain ⟨sizedA, scoredA⟩ := applyPendingDeposit_matches appliedOk sized scored
    refine ⟨after, ?_, (applyPendingDeposit_validators_size_le_and_mem appliedOk).1,
      fun electra' => absurd electra' electra,
      fun _ => balanceSum_applyPendingDeposit_le appliedOk, sizedA, scoredA⟩
    simp only [applyDeposit, electra, ↓reduceDIte]
    exact appliedOk

/-! ## The deposits of a block -/

/-- The deposits of a block pass when each proof is valid and the state has room for them. -/
theorem foldlM_processDeposit_exists_ok
    -- The fork is before Heze.
    (before : fork < .hegota)
    -- The increment is not zero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) :
    -- The claim holds for any list `deposits` of deposits and any state `state`.
    ∀ {deposits : List Deposit} {state : BeaconState preset fork},
      -- The proof of each deposit leads to the deposit root at the next index plus its position.
      (∀ (position : Nat) (inside : position < deposits.length), ∃ leaf,
        hashTreeRoot deposits[position].data = .ok leaf ∧
        isValidMerkleBranch leaf deposits[position].proof.toList
          (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
          ((state.eth1DepositIndex before).toNat + position)
          (state.eth1Data before).depositRoot = true) →
      -- The next deposit index plus the number of deposits fits in 64 bits.
      (state.eth1DepositIndex before).toNat + deposits.length < 2 ^ 64 →
      -- The registry has room for a validator for each deposit.
      state.validators.data.size + deposits.length ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat →
      -- From Electra, the pending deposits have room for an entry for each deposit.
      (∀ electra : .pectra ≤ fork, (state.pendingDeposits electra).data.size +
        deposits.length ≤ preset.PENDING_DEPOSITS_LIMIT.toNat) →
      -- Before Electra, the sum of the balances plus the amounts is below `2^64`.
      (fork < .pectra →
        balanceSum state + (deposits.map (·.data.amount.toNat)).sum < 2 ^ 64) →
      -- The balances have one entry per validator.
      BalancesMatch state →
      -- From Altair, the two lists of participation flags have one entry per validator.
      ParticipationMatches state →
      -- From Altair, the inactivity scores have one entry per validator.
      InactivityScoresMatch state →
      -- The deposits pass, with a state `after`.
      ∃ after, deposits.foldlM (processDeposit config checks before) state = .ok after ∧
        -- The registry grows by at most one entry for each deposit.
        after.validators.data.size ≤ state.validators.data.size + deposits.length
  | [], state, _, _, _, _, _, _, _, _ => ⟨state, rfl, by simp⟩
  | deposit :: rest, state, proven, indexRoom, registryRoom, pendingRoom, funded, matched,
      sized, scored => by
    simp only [List.length_cons, List.map_cons, List.sum_cons] at *
    obtain ⟨middle, ok, grown, pended, raised, sizedM, scoredM⟩ :=
      processDeposit_exists_ok (config := config) (checks := checks) before increment
        (by simpa using proven 0 (by simp)) (by omega) (by omega)
        (fun electra => by have := pendingRoom electra; omega)
        (fun early => by have := funded early; omega) matched sized scored
    -- The next deposit index grows by one, and the deposit contract data stays.
    obtain ⟨-, indexM, _, _, applied⟩ := processDeposit_ok ok
    have dataM := (applyDeposit_eth1 applied).2
    obtain ⟨after, folded, size⟩ := foldlM_processDeposit_exists_ok before increment
      (deposits := rest) (state := middle)
      (fun position inside => by
        have := proven (position + 1) (by simp; omega)
        rw [indexM, dataM, Nat.add_assoc, Nat.add_comm 1 position]
        simpa using this)
      (by omega) (by omega) (fun electra => by
        have := pended electra
        have := pendingRoom electra
        omega)
      (fun early => by
        have := raised early
        have := funded early
        omega)
      (balancesMatch_processDeposit ok matched) sizedM scoredM
    refine ⟨after, ?_, by omega⟩
    rw [List.foldlM_cons, ok]
    exact folded

/-- The deposits of a block keep the frame of a block and the flags already in the registry. -/
theorem foldlM_processDeposit_kept {before : fork < .hegota} {deposits : List Deposit}
    {first after : BeaconState preset fork}
    (computed : deposits.foldlM (processDeposit config checks before) first = .ok after) :
    BlockFrame first after ∧ ParticipationKeptBelow first after :=
  foldlM_ok_rel (fun a b : BeaconState preset fork => BlockFrame a b ∧ ParticipationKeptBelow a b)
    (fun a => ⟨BlockFrame.refl a, ParticipationKeptBelow.refl a⟩)
    (fun one two => ⟨one.1.trans two.1, one.2.trans two.2 one.1.registryGrows⟩)
    (fun _ _ _ ok => ⟨frame_processDeposit ok, flagsBelow_deposit ok⟩) computed

end EthLib.Consensus
