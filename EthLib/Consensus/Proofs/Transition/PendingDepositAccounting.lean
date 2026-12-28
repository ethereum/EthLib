module

public import EthLib.Consensus.Proofs.Transition.EpochPending

/-!
# Proofs: credits and losses of pending deposits at Heze

[EIP-8365] tests the key when the pass applies the deposit.

An earlier deposit in the same pass can turn a later one into a top-up.

[EIP-8365]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8365.md#deposit-processing
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset .hegota}

/-- The keys before, the applied deposits, the keys after, the credits and the losses, in order. -/
inductive HezeDepositAccounting (config : Config) (checks : SignatureChecks) :
    List BLSPubkey → List PendingDeposit → List BLSPubkey →
    List PendingDeposit → List PendingDeposit → Prop where
  /-- An empty list leaves the keys unchanged. -/
  | nil {keys} : HezeDepositAccounting config checks keys [] keys [] []
  /-- A known key receives the amount regardless of the credentials and signature. -/
  | topUp {keys rest final credited lost} {deposit : PendingDeposit}
      (known : deposit.pubkey ∈ keys)
      (tail : HezeDepositAccounting config checks keys rest final credited lost) :
      HezeDepositAccounting config checks keys (deposit :: rest) final (deposit :: credited) lost
  /-- A valid deposit with non-BLS credentials adds its key before the next deposit. -/
  | create {keys rest final credited lost} {deposit : PendingDeposit}
      (fresh : deposit.pubkey ∉ keys)
      (allowed : deposit.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
      (valid : depositSignatureAccepted config checks .hegota deposit = .ok true)
      (tail : HezeDepositAccounting config checks (keys ++ [deposit.pubkey]) rest final
        credited lost) :
      HezeDepositAccounting config checks keys (deposit :: rest) final (deposit :: credited) lost
  /-- A new key with BLS credentials or a rejected signature receives nothing and stays absent. -/
  | drop {keys rest final credited lost} {deposit : PendingDeposit}
      (fresh : deposit.pubkey ∉ keys)
      (reason : deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] ∨
        depositSignatureAccepted config checks .hegota deposit = .ok false)
      (tail : HezeDepositAccounting config checks keys rest final credited lost) :
      HezeDepositAccounting config checks keys (deposit :: rest) final credited (deposit :: lost)

/-- Each deposit in a successful Heze fold uses the keys left by the preceding deposits. -/
theorem foldlM_applyPendingDeposit_heze {deposits : List PendingDeposit}
    -- Applying the deposits in order succeeds.
    (computed : deposits.foldlM (applyPendingDeposit config checks) state = .ok after) :
    -- Each occurrence belongs to one of the two lists.
    ∃ credited lost,
      -- The keys at the end are the keys of the resulting registry.
      HezeDepositAccounting config checks (validatorKeys state) deposits (validatorKeys after)
        credited lost ∧
      -- With one balance per validator, the credits give the exact increase.
      (BalancesMatch state → balanceSum after = balanceSum state + pendingAmount credited) := by
  induction deposits generalizing state with
  | nil =>
    cases computed
    exact ⟨[], [], .nil, fun _ => by simp [pendingAmount]⟩
  | cons deposit rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, later⟩ := computed
    obtain ⟨credited, lost, tail, sum⟩ := ih later
    have early : Fork.hegota < .pq := by decide
    -- Both kinds of credit add the whole amount and keep one balance per validator.
    have credit (raised : BalancesMatch state →
        balanceSum middle = balanceSum state + deposit.amount.toNat) (holds : BalancesMatch state) :
        balanceSum after = balanceSum state + pendingAmount (deposit :: credited) := by
      rw [sum ((applyPendingDeposit_kept first).1 holds), raised holds]
      simp [pendingAmount, Nat.add_assoc]
    cases found : state.validators.data.findIdx? (·.pubkey == deposit.pubkey) with
    | some position =>
      obtain ⟨inside, key, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
      have known : deposit.pubkey ∈ validatorKeys state :=
        List.mem_map.mpr
          ⟨_, Array.mem_toList_iff.mpr (Array.getElem_mem inside), by simpa using key⟩
      obtain ⟨raised, same⟩ := applyPendingDeposit_known early found first
      have kept : validatorKeys middle = validatorKeys state := by simp [validatorKeys, same]
      rw [kept] at tail
      exact ⟨_, _, .topUp known tail, credit fun _ => raised⟩
    | none =>
      have fresh : deposit.pubkey ∉ validatorKeys state := by
        simp only [Array.findIdx?_eq_none_iff, beq_eq_false_iff_ne] at found
        simpa [validatorKeys, List.mem_map] using found
      rw [← depositRegistryKey_of_lt_pq early deposit.pubkey] at found
      by_cases bls : deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
      · -- The guard runs before the signature check.
        have same := Except.ok.inj (first.symm.trans
          (applyPendingDeposit_of_blsCredentials (by decide) found bls))
        subst middle
        exact ⟨_, _, .drop fresh (.inl bls) tail, sum⟩
      -- Success rules out a signature check error for a new, non-BLS key.
      simp only [applyPendingDeposit, found, bls, and_false, ↓reduceIte, bind_ok_iff] at first
      obtain ⟨verdict, checked, first⟩ := first
      cases verdict with
      | false =>
        cases first
        exact ⟨_, _, .drop fresh (.inr checked) tail, sum⟩
      | true =>
        obtain ⟨_, _, added⟩ := bind_ok_iff.mp first
        have keys : validatorKeys middle = validatorKeys state ++ [deposit.pubkey] := by
          simp [validatorKeys, addValidatorToRegistry_validators_eq_push added, validatorOfDeposit,
            validatorOfRounded, depositRegistryKey_of_lt_pq early]
        rw [keys] at tail
        refine ⟨_, _, .create fresh bls checked tail, credit fun holds => ?_⟩
        simp [balanceSum, (addValidatorToRegistry_push added holds).2]

/-- The starting keys and applied deposits determine the final keys, credits and losses. -/
theorem HezeDepositAccounting.unique
    {keys final final' : List BLSPubkey}
    {applied credited lost credited' lost' : List PendingDeposit}
    -- The first classification starts with the given keys and deposits.
    (one : HezeDepositAccounting config checks keys applied final credited lost)
    -- The second starts with the same keys and deposits.
    (two : HezeDepositAccounting config checks keys applied final' credited' lost') :
    -- The final registries have the same keys in the same order.
    final = final' ∧
      -- The credits agree in order, including repeated deposits.
      credited = credited' ∧
      -- So do the losses.
      lost = lost' := by
  induction one generalizing final' credited' lost' with
  | nil => cases two; exact ⟨rfl, rfl, rfl⟩
  | topUp known _ ih =>
    cases two with
    | topUp _ tail => simpa using ih tail
    | create fresh _ _ _ => exact absurd known fresh
    | drop fresh _ _ => exact absurd known fresh
  | create fresh allowed valid _ ih =>
    cases two with
    | topUp known _ => exact absurd known fresh
    | create _ _ _ tail => simpa using ih tail
    | drop _ reason _ =>
      rcases reason with bls | invalid
      · exact absurd bls allowed
      · simp [valid] at invalid
  | drop fresh reason _ ih =>
    cases two with
    | topUp known _ => exact absurd known fresh
    | create _ allowed valid _ =>
      rcases reason with bls | invalid
      · exact absurd bls allowed
      · simp [valid] at invalid
    | drop _ _ tail => simpa using ih tail

private theorem HezeDepositAccounting.amount {keys final : List BLSPubkey}
    {applied credited lost : List PendingDeposit}
    (account : HezeDepositAccounting config checks keys applied final credited lost) :
    pendingAmount applied = pendingAmount credited + pendingAmount lost := by
  induction account <;> simp [pendingAmount] at * <;> omega

/-- A successful Heze pass accounts for each deposit and the total loss. -/
theorem processPendingDeposits_accounting_heze
    -- The Heze state has the pending deposit queue introduced at Electra.
    {electra : Fork.pectra ≤ .hegota}
    -- The pending deposits of the epoch take the state to its successor.
    (computed : processPendingDeposits config checks state electra = .ok after) :
    -- The pass uses the churn and the finalized slot of this epoch.
    ∃ churn finalizedSlot, ∃ available : Gwei, ∃ pass read applied moved credited lost,
      depositChurnLimitAtFork config state = .ok churn ∧
      -- The available churn includes the amount carried into this epoch.
      available.toNat = (state.depositBalanceToConsume electra).toNat + churn.toNat ∧
      -- The pass waits for deposits beyond the first slot of the finalized epoch.
      computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch = .ok finalizedSlot ∧
      -- The pass starts at the front of the queue with no churn spent.
      passPendingDeposits config checks (depositWaits state finalizedSlot)
          (getCurrentEpoch state + 1) available state 0 0 #[]
          (state.pendingDeposits electra).data.toList = .ok pass ∧
      -- The same pass determines the prefix, the postponed deposits and the churn spent.
      PassPendingDepositsFacts config checks (depositWaits state finalizedSlot)
          (getCurrentEpoch state + 1) available state 0 0 #[]
          (state.pendingDeposits electra).data.toList pass.1 read applied moved ∧
      -- The untouched suffix precedes the postponed deposits.
      (after.pendingDeposits electra).data.toList = pass.1.rest ++ moved ∧
      -- The keys change only at successful creations, in the order of application.
      HezeDepositAccounting config checks (validatorKeys state) applied (validatorKeys after)
        credited lost ∧
      -- With one balance per validator, the credits give the increase in balances.
      (BalancesMatch state →
        balanceSum after = balanceSum state + pendingAmount credited ∧
        -- The losses give the exact decrease in balances plus queued amounts.
        balanceSum after + pendingAmount (after.pendingDeposits electra).data.toList +
            pendingAmount lost =
          balanceSum state + pendingAmount (state.pendingDeposits electra).data.toList) := by
  obtain ⟨nextEpoch, churn, available, finalizedSlot, pass, next, rate, budget, start, passed,
    registry, balances, queue, _⟩ := processPendingDeposits_pass computed
  -- The addition of one epoch succeeded without overflow.
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at next
  obtain rfl : nextEpoch = getCurrentEpoch state + 1 :=
    UInt64.toNat_inj.mp (next.2.trans (toNat_add_of_lt next.1).symm)
  obtain ⟨read, applied, moved, facts⟩ := passPendingDeposits_applied passed
  obtain ⟨credited, lost, account, sum⟩ := foldlM_applyPendingDeposit_heze facts.applies
  have kept : (after.pendingDeposits electra).data.toList = pass.1.rest ++ moved := by
    rw [queue]
    simpa using facts.pushed
  have fits := (addChecked_ok_iff.mp (mapError_ok_iff.mp budget)).2
  refine ⟨_, _, _, _, _, _, _, credited, lost, rate, fits, mapError_ok_iff.mp start, passed,
    facts, kept, ?_, fun holds => ?_⟩
  · simpa only [validatorKeys, registry] using account
  have raised : balanceSum after = balanceSum state + pendingAmount credited := by
    simpa only [balanceSum, balances] using sum holds
  refine ⟨raised, ?_⟩
  -- The untouched suffix and the postponed deposits occur on both sides.
  have amounts := (facts.perm.map (·.amount.toNat)).sum_nat
  have split := account.amount
  rw [facts.split, kept]
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts split raised ⊢
  omega

end EthLib.Consensus
