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

namespace HezeDeposits

/-! ## Removing rejected occurrences from the prefix read at Heze -/

variable {s out : BeaconState preset .hegota} {available : Gwei} {finalized : Slot}
  {read rest kept removed : List PendingDeposit}

/-- Select occurrences with BLS credentials whose keys no earlier deposit could have created.

The caller also checks that their keys were absent at the start.
-/
inductive OmitRejected (config : Config) (checks : SignatureChecks) :
    List PendingDeposit → List PendingDeposit → List PendingDeposit → Prop where
  | nil : OmitRejected config checks [] [] []
  /-- A valid creation prevents any later removal at its key. -/
  | keep {ds retained omitted : List PendingDeposit} {d : PendingDeposit}
      (earlier : ∀ r ∈ omitted, r.pubkey = d.pubkey →
        d.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] ∨
          depositSignatureAccepted config checks .hegota d ≠ .ok true)
      (tail : OmitRejected config checks ds retained omitted) :
      OmitRejected config checks (d :: ds) (d :: retained) omitted
  /-- Omit this occurrence, leaving the choice at later occurrences open. -/
  | reject {ds retained omitted : List PendingDeposit} {d : PendingDeposit}
      (bls : d.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0])
      (tail : OmitRejected config checks ds retained omitted) :
      OmitRejected config checks (d :: ds) retained (d :: omitted)

private theorem status_of_absent {d : PendingDeposit} (fresh : d.pubkey ∉ validatorKeys s) :
    depositTargetStatus s (getCurrentEpoch s + 1) d.pubkey = .ok (false, false) := by
  have none : s.validators.data.findIdx? (·.pubkey == d.pubkey) = none := by
    simp only [Array.findIdx?_eq_none_iff, beq_eq_false_iff_ne]
    simpa [validatorKeys, List.mem_map] using fresh
  rw [depositTargetStatus, depositRegistryKey_of_lt_pq (by decide), none]
  rfl

private theorem OmitRejected.cost
    -- Select rejections in the original prefix.
    (sel : OmitRejected config checks read kept removed)
    -- None of the omitted keys was in the registry.
    (fresh : ∀ d ∈ removed, d.pubkey ∉ validatorKeys s) :
    -- The retained deposits keep their order.
    kept.Sublist read ∧
    -- Every rejection used one place.
    read.length = kept.length + removed.length ∧
    -- Each took its full amount of churn.
    charge s read = charge s kept + pendingAmount removed ∧
    -- The postponed deposits are the same.
    read.filter (postpone s) = kept.filter (postpone s) := by
  induction sel with
  | nil => simp [pendingAmount]
  | @keep ds retained omitted d _ _ ih =>
    obtain ⟨sub, len, cost, moved⟩ := ih fresh
    refine ⟨sub.cons_cons _, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · change charge s ([d] ++ ds) = charge s ([d] ++ retained) + _
      rw [charge_append, charge_append, cost, Nat.add_assoc]
    · simp only [List.filter_cons, moved]
  | @reject ds retained omitted d _ _ ih =>
    obtain ⟨sub, len, cost, moved⟩ := ih fun r mem => fresh r (by simp [mem])
    have status := status_of_absent (fresh d (by simp))
    refine ⟨sub.cons _, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · change charge s ([d] ++ ds) = _
      have one : charge s [d] = d.amount.toNat := by
        simp [charge, status, Except.toOption, pendingAmount]
      rw [charge_append, one, cost]
      simp only [pendingAmount, List.map_cons, List.sum_cons]
      omega
    · have stays : postpone s d = false := by simp [postpone, status, Except.toOption]
      simp [stays, moved]

private theorem OmitRejected.ledger
    -- The keys and the two lists of outcomes in the original ledger.
    {keys final : List BLSPubkey} {credits losses : List PendingDeposit}
    -- The original ledger starts with all the keys of the state.
    (contains : validatorKeys s ⊆ keys)
    -- The selection distinguishes occurrences in the original prefix.
    (sel : OmitRejected config checks read kept removed)
    -- The selected keys are absent at this point in the ledger.
    (fresh : ∀ d ∈ removed, d.pubkey ∉ keys)
    -- Classify the original applications in order.
    (account : DepositAccounting config checks .hegota keys
      (read.filter fun d => !postpone s d) final credits losses) :
    -- The omitted entries are losses.
    removed.Sublist losses ∧
    -- Removing them preserves all credits and final keys.
    ∃ lost, DepositAccounting config checks .hegota keys
      (kept.filter fun d => !postpone s d) final credits lost := by
  induction sel generalizing keys credits losses with
  | nil => exact ⟨List.nil_sublist _, _, account⟩
  | @keep ds retained omitted d earlier _ ih =>
    cases wait : postpone s d with
    | true =>
      simp only [List.filter_cons, wait, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at account ⊢
      exact ih contains fresh account
    | false =>
      simp only [List.filter_cons, wait, Bool.not_false, ↓reduceIte] at account ⊢
      cases account with
      | topUp known tail =>
        obtain ⟨sub, _, keptTail⟩ := ih contains fresh tail
        exact ⟨sub, _, .topUp known keptTail⟩
      | create absent allowed valid tail =>
        -- A creation rules out a later rejection at this key, even for an identical deposit.
        have still : ∀ r ∈ omitted, r.pubkey ∉ keys ++ [depositRegistryKey .hegota d.pubkey] := by
          intro r mem
          rw [depositRegistryKey_of_lt_pq (by decide), List.mem_append, List.mem_singleton]
          rintro (old | eq)
          · exact fresh r mem old
          rcases earlier r mem eq with bls | invalid
          · exact allowed ⟨by decide, bls⟩
          · exact invalid valid
        obtain ⟨sub, _, keptTail⟩ := ih
          (fun _ mem => List.mem_append_left _ (contains mem)) still tail
        exact ⟨sub, _, .create absent allowed valid keptTail⟩
      | drop absent reason tail =>
        obtain ⟨sub, _, keptTail⟩ := ih contains fresh tail
        exact ⟨sub.cons _, _, .drop absent reason keptTail⟩
  | @reject ds retained omitted d bls _ ih =>
    have absent := fresh d (by simp)
    have status := status_of_absent (s := s) (d := d) (fun mem => absent (contains mem))
    have now : postpone s d = false := by simp [postpone, status, Except.toOption]
    simp only [List.filter_cons, now, Bool.not_false, ↓reduceIte] at account
    cases account with
    | topUp known _ => exact absurd known absent
    | create _ allowed _ _ => exact absurd ⟨by decide, bls⟩ allowed
    | drop _ _ tail =>
      obtain ⟨sub, same⟩ := ih contains (fun r mem => fresh r (by simp [mem])) tail
      exact ⟨sub.cons_cons _, same⟩

private theorem append_ledger
    -- The keys at the start, between the lists and at the end.
    {a b c : List BLSPubkey} {xs ys paid more lost rest : List PendingDeposit}
    -- The first list gives the keys at the split.
    (one : DepositAccounting config checks .hegota a xs b paid lost)
    -- The second list starts at those keys.
    (two : DepositAccounting config checks .hegota b ys c more rest) :
    -- Both lists of outcomes keep their order.
    DepositAccounting config checks .hegota a (xs ++ ys) c (paid ++ more) (lost ++ rest) := by
  induction one with
  | nil => exact two
  | topUp known _ ih => exact .topUp known (ih two)
  | create fresh allowed valid _ ih => exact .create fresh allowed valid (ih two)
  | drop fresh reason _ ih => exact .drop fresh reason (ih two)

/-- The second pass reads the retained deposits followed by a prefix of the old remainder. -/
structure Impact (config : Config) (checks : SignatureChecks)
    (s out other : BeaconState preset .hegota) (queue : PendingDeposits preset .hegota)
    (available : Gwei) (finalized : Slot)
    (read rest kept removed credits losses extra tail : List PendingDeposit) : Prop where
  rejected : removed.Sublist losses
  count : read.length = kept.length + removed.length
  used : charge s read = charge s kept + pendingAmount removed
  moved : read.filter (postpone s) = kept.filter (postpone s)
  split : rest = extra ++ tail
  second : Pass config checks { s with pendingDeposits := fun _ => queue } other
    available finalized (kept ++ extra) tail
  -- This test uses only the original state and the shortened queue.
  extra_iff : ∀ {xs : List PendingDeposit}, xs <+: rest →
    (xs <+: extra ↔ Fits s available finalized (kept ++ xs))
  -- The extra applications start with exactly the original final keys.
  ledger : ∃ retainedLosses more lost,
    DepositAccounting config checks .hegota (validatorKeys s)
      (kept.filter fun d => !postpone s d) (validatorKeys out) credits retainedLosses ∧
    DepositAccounting config checks .hegota (validatorKeys out)
      (extra.filter fun d => !postpone s d) (validatorKeys other) more lost ∧
    DepositAccounting config checks .hegota (validatorKeys s)
      ((kept ++ extra).filter fun d => !postpone s d) (validatorKeys other)
      (credits ++ more) (retainedLosses ++ lost) ∧
    (BalancesMatch s → balanceSum other = balanceSum out + pendingAmount more)

private theorem Pass.applies (pass : Pass config checks s out available finalized read rest) :
    ∃ next, (read.filter fun d => !postpone s d).foldlM (applyPendingDeposit config checks) s =
      .ok next ∧ validatorKeys next = validatorKeys out ∧ balanceSum next = balanceSum out := by
  obtain ⟨p, _, _, _, fold, vs, bs⟩ := pass.run
  exact ⟨p.state, fold, by simp [validatorKeys, vs], by simp [balanceSum, bs]⟩

private theorem ledger_of_append
    -- The shorter queue differs only in its deposits.
    {other : BeaconState preset .hegota} {queue : PendingDeposits preset .hegota}
    {extra tail credits retainedLosses : List PendingDeposit}
    -- The retained applications account for all credits of the first pass.
    (keptLedger : DepositAccounting config checks .hegota (validatorKeys s)
      (kept.filter fun d => !postpone s d) (validatorKeys out) credits retainedLosses)
    -- The balances reflect those credits when each validator has a balance.
    (sum : BalancesMatch s → balanceSum out = balanceSum s + pendingAmount credits)
    -- The second pass reads the retained deposits and the extra prefix.
    (second : Pass config checks { s with pendingDeposits := fun _ => queue } other
      available finalized (kept ++ extra) tail) :
    -- The old final keys determine the outcomes of the extra applications.
    ∃ more lost, DepositAccounting config checks .hegota (validatorKeys out)
      (extra.filter fun d => !postpone s d) (validatorKeys other) more lost ∧
      -- With one balance per validator, the extra credits give the additional balance.
      (BalancesMatch s → balanceSum other = balanceSum out + pendingAmount more) := by
  obtain ⟨_, fold, keys, balances⟩ := second.applies
  rw [List.filter_append, List.foldlM_append, bind_ok_iff] at fold
  obtain ⟨middle, first, later⟩ := fold
  obtain ⟨_, _, account, before⟩ := foldlM_applyPendingDeposit_accounting first
  -- The retained prefix ends with the same keys, including any created during the first pass.
  obtain ⟨same, equal, _⟩ := account.unique keptLedger
  obtain ⟨more, lost, added, after⟩ := foldlM_applyPendingDeposit_accounting later
  rw [same, keys] at added
  refine ⟨more, lost, added, fun holds => ?_⟩
  have matched := foldlM_ok_invariant BalancesMatch
    (fun _ _ _ h step => (applyPendingDeposit_kept step).1 h)
    (show BalancesMatch { s with pendingDeposits := fun _ => queue } from holds) first
  rw [← balances, after matched, before holds, equal, sum holds]
  rfl

end HezeDeposits

open HezeDeposits in
/-- Removing selected Heze rejections preserves credits and admits exactly the extra prefix. -/
theorem processPendingDeposits_without_rejected
    -- The state is at Heze, before PQ.
    {s out : BeaconState preset .hegota}
    -- Every queued slot falls in or after the Heze fork epoch.
    (since : ∀ d ∈ (s.pendingDeposits (by decide)).data.toList,
      config.HEZE_FORK_EPOCH ≤ computeEpochAtSlot preset d.slot)
    -- The original pending deposits step succeeds.
    (ok : processPendingDeposits config checks s (by decide) = .ok out) :
    -- The initial state determines the bounds, the split and the two lists of outcomes.
    ∃ churn available finalized read rest credits losses,
      -- At Heze the deposit limit is the activation churn.
      depositChurnLimitAtFork config s = .ok churn ∧
      -- The unused churn carried into this epoch adds to the limit.
      addChecked (s.depositBalanceToConsume (by decide)) churn = .ok available ∧
      -- The cutoff is the first slot of the finalized epoch.
      computeStartSlotAtEpoch preset s.finalizedCheckpoint.epoch = .ok finalized ∧
      -- The pass reads the longest prefix that fits.
      Pass config checks s out available finalized read rest ∧
      -- Each application yields a credit or a loss in order.
      DepositAccounting config checks .hegota (validatorKeys s)
        (read.filter fun d => !postpone s d) (validatorKeys out) credits losses ∧
      -- With one balance per validator, the credits give the increase in balances.
      (BalancesMatch s → balanceSum out = balanceSum s + pendingAmount credits) ∧
      -- Select individual rejections in the prefix, even if identical deposits recur.
      ∀ {kept removed : List PendingDeposit} {queue : PendingDeposits preset .hegota}
        {other : BeaconState preset .hegota},
        -- No earlier deposit to a selected key could have created a validator.
        OmitRejected config checks read kept removed →
        -- No selected key was in the initial registry.
        (∀ d ∈ removed, d.pubkey ∉ validatorKeys s) →
        -- Only these occurrences are missing from the second queue.
        queue.data.toList = kept ++ rest →
        -- Processing that queue also succeeds.
        processPendingDeposits config checks { s with pendingDeposits := fun _ => queue }
          (by decide) = .ok other →
        -- The extra prefix determines the additional credits, the queue and the carry.
        ∃ extra tail, Impact config checks s out other queue available finalized
          read rest kept removed credits losses extra tail := by
  obtain ⟨churn, budget, slot, front, rest, rate, total, start, _, pass⟩ := pass_of_ok since ok
  obtain ⟨_, fold, keys, balances⟩ := pass.applies
  obtain ⟨credits, losses, account, sum⟩ := foldlM_applyPendingDeposit_accounting fold
  rw [keys] at account
  rw [balances] at sum
  refine ⟨churn, budget, slot, front, rest, credits, losses, rate, total, start, pass, account,
    sum, ?_⟩
  intro kept removed queue other sel fresh shorter success
  obtain ⟨sub, count, used, moved⟩ := sel.cost fresh
  obtain ⟨rejected, retainedLosses, retained⟩ := sel.ledger (List.Subset.refl _) fresh account
  rw [pass.split] at since
  have slots : ∀ d ∈ queue.data.toList, config.HEZE_FORK_EPOCH ≤ computeEpochAtSlot preset d.slot :=
    fun d mem => since d ((sub.append_right rest).subset (shorter ▸ mem))
  obtain ⟨c, b, f, front', tail, rate', total', start', _, second⟩ := pass_of_ok slots success
  -- Changing only the queue keeps the activation churn, carry into the pass and finality.
  obtain rfl : churn = c := Except.ok.inj (rate.symm.trans rate')
  obtain rfl : budget = b := Except.ok.inj (total.symm.trans total')
  obtain rfl : slot = f := Except.ok.inj (start.symm.trans start')
  have split : kept ++ rest = front' ++ tail := shorter.symm.trans second.split
  -- Removing rejections frees count and churn, so the whole retained prefix still fits.
  have fit := (pass.prefix_iff (List.prefix_append _ _)).mp (List.prefix_refl _)
  have retainedFit : Fits s budget slot kept := by
    refine ⟨fun d mem => fit.1 d (sub.subset mem), Nat.le_trans sub.length_le fit.2.1, ?_⟩
    exact Nat.le_trans (by rw [used]; omega) fit.2.2
  have pref : kept <+: front' :=
    (second.prefix_iff (by rw [← split]; exact List.prefix_append _ _)).mpr retainedFit
  obtain ⟨extra, rfl⟩ := List.prefix_iff_exists_eq_append.mp pref
  rw [List.append_assoc] at split
  have restEq := List.append_cancel_left split
  obtain ⟨more, lost, ledger, raised⟩ := ledger_of_append retained sum second
  refine ⟨extra, tail, rejected, count, used, moved, restEq, second, ?_, retainedLosses,
    more, lost, retained, ledger, by rw [List.filter_append]; exact append_ledger retained ledger,
    raised⟩
  intro xs part
  rw [← List.prefix_append_right_inj kept]
  apply second.prefix_iff
  rw [List.append_assoc, ← split]
  exact (List.prefix_append_right_inj kept).mpr part

end EthLib.Consensus
