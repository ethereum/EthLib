module

public import EthLib.Consensus.Proofs.Transition.EpochPending

/-!
# Proofs: credits and losses of pending deposits

From Electra, a pending deposit looks up its key when the pass applies it, as [EIP-7251] specifies.

An earlier deposit in the same pass can turn a later one into a top-up.

From Heze, a deposit to a new key with BLS withdrawal credentials is lost, as [EIP-8365] specifies.

A deposit names its validator by its registry key; from PQ a legacy key names a derived key.

[EIP-8530] specifies the derivation.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
[EIP-8365]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8365.md#deposit-processing
[EIP-8530]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#execution-requests
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- The keys before, the applied deposits, the keys after, the credits and the losses, in order.

The keys are in the form of the registry, which the fork decides.

The fork also decides the signature check, and whether the BLS credentials rule of Heze applies. -/
inductive DepositAccounting (config : Config) (checks : SignatureChecks) (fork : Fork) :
    List BLSPubkey → List PendingDeposit → List BLSPubkey →
    List PendingDeposit → List PendingDeposit → Prop where
  /-- An empty list leaves the keys unchanged. -/
  | nil {keys} : DepositAccounting config checks fork keys [] keys [] []
  /-- A known key receives the amount regardless of the credentials and signature. -/
  | topUp {keys rest final credited lost} {deposit : PendingDeposit}
      (known : depositRegistryKey fork deposit.pubkey ∈ keys)
      (tail : DepositAccounting config checks fork keys rest final credited lost) :
      DepositAccounting config checks fork keys (deposit :: rest) final (deposit :: credited) lost
  /-- A valid deposit to a new key, outside the BLS credentials rule, adds its key at the end. -/
  | create {keys rest final credited lost} {deposit : PendingDeposit}
      (fresh : depositRegistryKey fork deposit.pubkey ∉ keys)
      (allowed : ¬(.hegota ≤ fork ∧
        deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]))
      (valid : depositSignatureAccepted config checks fork deposit = .ok true)
      (tail : DepositAccounting config checks fork
        (keys ++ [depositRegistryKey fork deposit.pubkey]) rest final credited lost) :
      DepositAccounting config checks fork keys (deposit :: rest) final (deposit :: credited) lost
  /-- A new key with BLS credentials from Heze, or a rejected signature, gets nothing. -/
  | drop {keys rest final credited lost} {deposit : PendingDeposit}
      (fresh : depositRegistryKey fork deposit.pubkey ∉ keys)
      (reason : (.hegota ≤ fork ∧ deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) ∨
        depositSignatureAccepted config checks fork deposit = .ok false)
      (tail : DepositAccounting config checks fork keys rest final credited lost) :
      DepositAccounting config checks fork keys (deposit :: rest) final credited (deposit :: lost)

/-- Each deposit in a successful fold uses the keys left by the preceding deposits. -/
theorem foldlM_applyPendingDeposit_accounting {deposits : List PendingDeposit}
    -- Applying the deposits in order succeeds.
    (computed : deposits.foldlM (applyPendingDeposit config checks) state = .ok after) :
    -- Each occurrence belongs to one of the two lists.
    ∃ credited lost,
      -- The keys at the end are the keys of the resulting registry.
      DepositAccounting config checks fork (validatorKeys state) deposits (validatorKeys after)
        credited lost ∧
      -- With one balance per validator, the credits give the exact increase in balances.
      (BalancesMatch state → balanceSum after = balanceSum state + pendingAmount credited) := by
  induction deposits generalizing state with
  | nil =>
    cases computed
    exact ⟨[], [], .nil, fun _ => by simp [pendingAmount]⟩
  | cons deposit rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, first, later⟩ := computed
    obtain ⟨credited, lost, tail, sum⟩ := ih later
    -- Both kinds of credit add the whole amount and keep one balance per validator.
    have credit (raised : BalancesMatch state →
        balanceSum middle = balanceSum state + deposit.amount.toNat) (holds : BalancesMatch state) :
        balanceSum after = balanceSum state + pendingAmount (deposit :: credited) := by
      rw [sum ((applyPendingDeposit_kept first).1 holds), raised holds]
      simp [pendingAmount, Nat.add_assoc]
    cases found : state.validators.data.findIdx?
        (·.pubkey == depositRegistryKey fork deposit.pubkey) with
    | some position =>
      obtain ⟨inside, key, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
      have known : depositRegistryKey fork deposit.pubkey ∈ validatorKeys state :=
        List.mem_map.mpr
          ⟨_, Array.mem_toList_iff.mpr (Array.getElem_mem inside), by simpa using key⟩
      obtain ⟨same, raised⟩ := applyPendingDeposit_known_registry found first
      have kept : validatorKeys middle = validatorKeys state := by simp [validatorKeys, same]
      rw [kept] at tail
      exact ⟨_, _, .topUp known tail, credit fun _ => raised⟩
    | none =>
      have fresh : depositRegistryKey fork deposit.pubkey ∉ validatorKeys state := by
        simp only [Array.findIdx?_eq_none_iff, beq_eq_false_iff_ne] at found
        simpa [validatorKeys, List.mem_map] using found
      by_cases bls : .hegota ≤ fork ∧ deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
      · -- The guard runs before the signature check.
        have same := Except.ok.inj (first.symm.trans
          (applyPendingDeposit_of_blsCredentials bls.1 found bls.2))
        subst middle
        exact ⟨_, _, .drop fresh (.inl bls) tail, sum⟩
      -- Success rules out a signature check error for a new key outside the guard.
      simp only [applyPendingDeposit, found, bls, ↓reduceIte, bind_ok_iff] at first
      obtain ⟨verdict, checked, first⟩ := first
      cases verdict with
      | false =>
        cases first
        exact ⟨_, _, .drop fresh (.inr checked) tail, sum⟩
      | true =>
        obtain ⟨_, _, added⟩ := bind_ok_iff.mp first
        have keys : validatorKeys middle =
            validatorKeys state ++ [depositRegistryKey fork deposit.pubkey] := by
          simp [validatorKeys, addValidatorToRegistry_validators_eq_push added, validatorOfDeposit,
            validatorOfRounded]
        rw [keys] at tail
        refine ⟨_, _, .create fresh bls checked tail, credit fun holds => ?_⟩
        simp [balanceSum, (addValidatorToRegistry_push added holds).2]

/-- The starting keys and applied deposits determine the final keys, credits and losses. -/
theorem DepositAccounting.unique
    {keys final final' : List BLSPubkey}
    {applied credited lost credited' lost' : List PendingDeposit}
    -- The first classification starts with the given keys and deposits.
    (one : DepositAccounting config checks fork keys applied final credited lost)
    -- The second starts with the same keys and deposits.
    (two : DepositAccounting config checks fork keys applied final' credited' lost') :
    -- The final lists of keys are equal, in the same order.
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

/-- The credits and the losses together are the applied deposits, up to order. -/
theorem DepositAccounting.perm {keys final : List BLSPubkey}
    {applied credited lost : List PendingDeposit}
    (account : DepositAccounting config checks fork keys applied final credited lost) :
    (credited ++ lost).Perm applied := by
  induction account with
  | nil => exact .nil
  | topUp _ _ ih => exact ih.cons _
  | create _ _ _ _ ih => exact ih.cons _
  | drop _ _ _ ih => exact List.perm_middle.trans (ih.cons _)

/-- Before PQ, a successful pass credits or loses each deposit that it applies, in order. -/
theorem processPendingDeposits_accounting (early : fork < .pq)
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after) :
    -- The epoch reads a prefix of the queue and leaves the rest.
    ∃ read rest : List PendingDeposit,
      (state.pendingDeposits electra).data.toList = read ++ rest ∧
      -- It postpones the deposits read whose validator exits and is not withdrawn.
      (after.pendingDeposits electra).data.toList = rest ++ read.filter (fun deposit =>
        -- The validator of a deposit is the first with its key in the state before.
        (state.validators.data.find? (·.pubkey == deposit.pubkey)).any fun validator =>
          -- Its exit epoch is below the far future, and it is withdrawable after this epoch.
          --
          -- The far future: Phase 0 beacon chain specification, §Constants, Misc.
          validator.exitEpoch.toNat < 2 ^ 64 - 1 &&
            (getCurrentEpoch state).toNat < validator.withdrawableEpoch.toNat) ∧
      -- It applies the others in order, and each is credited or lost.
      ∃ credited lost,
        DepositAccounting config checks fork (validatorKeys state) (read.filter fun deposit =>
            !(state.validators.data.find? (·.pubkey == deposit.pubkey)).any fun validator =>
              validator.exitEpoch.toNat < 2 ^ 64 - 1 &&
                (getCurrentEpoch state).toNat < validator.withdrawableEpoch.toNat)
          (validatorKeys after) credited lost ∧
        -- With one balance per validator, the credits give the increase in balances.
        (BalancesMatch state →
          balanceSum after = balanceSum state + pendingAmount credited ∧
          -- The losses give the exact decrease in the sum of balances and queued amounts.
          balanceSum after + pendingAmount (after.pendingDeposits electra).data.toList +
              pendingAmount lost =
            balanceSum state + pendingAmount (state.pendingDeposits electra).data.toList) := by
  obtain ⟨read, rest, next, pending, carried, split, queue, -, applies, rfl⟩ :=
    processPendingDeposits_postponed_epochs early computed
  obtain ⟨credited, lost, account, sum⟩ := foldlM_applyPendingDeposit_accounting applies
  refine ⟨read, rest, split, queue, credited, lost, account, fun holds => ⟨sum holds, ?_⟩⟩
  -- The deposits read are the applied ones and the postponed ones.
  have amounts := ((List.filter_append_perm (fun deposit =>
    (state.validators.data.find? (·.pubkey == deposit.pubkey)).any fun validator =>
      validator.exitEpoch.toNat < 2 ^ 64 - 1 &&
        (getCurrentEpoch state).toNat < validator.withdrawableEpoch.toNat) read).map
    (·.amount.toNat)).sum_nat
  have split' := (account.perm.map (·.amount.toNat)).sum_nat
  have raised := sum holds
  change balanceSum next + pendingAmount pending.data.toList + _ = _
  rw [split, queue]
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts split' raised ⊢
  omega

end EthLib.Consensus
