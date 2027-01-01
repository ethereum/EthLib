module

public import EthLib.Consensus.Proofs.Transition.DepositExtras
public import EthLib.Consensus.Proofs.Transition.PendingDepositAccounting

/-!
# Proofs: credits, losses and postponed pending deposits from PQ

From PQ, a deposit to a new legacy key without `0x00` credentials creates a validator.

That validator exits at once, and is withdrawable after the least withdrawability delay.

When that delay is positive, a later deposit to that key in the same pass is postponed.

So a pass postpones more deposits than the validators at its start predict.

[EIP-8530][requests] says how deposits name keys.

[requests]: https://github.com/ethereum/EIPs/blob/94433ac718cc93de3a0cc1ce674c019ccd4d1d5f/EIPS/eip-8530.md#execution-requests
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib.Base
open EthLib.Base.Uint64 (addChecked_ok_iff)
open EthLib.Cryptography.Bls (BLSPubkey)

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after s s' s₀ : BeaconState preset fork} {before : List PendingDeposit}
  {d : PendingDeposit} {nextEpoch : Epoch} {k : BLSPubkey}

/-- From PQ, a deposit tops up, drops for BLS credentials, or adds a validator. -/
private theorem applyPendingDeposit_pq_cases
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- Applying the pending deposit succeeds.
    (computed : applyPendingDeposit config checks s d = .ok s') :
    -- Either the registry key is already present and the registry is unchanged,
    (depositRegistryKey fork d.pubkey ∈ validatorKeys s ∧ s'.validators = s.validators) ∨
    -- or the key is new with BLS credentials and the state is unchanged,
    (depositRegistryKey fork d.pubkey ∉ validatorKeys s ∧
      d.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] ∧ s' = s) ∨
    -- or the key is new with other credentials and a validator is appended.
    (depositRegistryKey fork d.pubkey ∉ validatorKeys s ∧
      d.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0] ∧
      -- For a legacy key, the withdrawable epoch of the new validator fits 64 bits.
      (isLegacyPubkey d.pubkey.bytes = true →
        (getCurrentEpoch s).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) ∧
      s'.validators.data = s.validators.data.push (validatorOfDeposit preset fork d.pubkey
        d.withdrawalCredentials d.amount (depositExtras config s d))) := by
  have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
  cases found : s.validators.data.findIdx? (·.pubkey == depositRegistryKey fork d.pubkey) with
  | some position =>
    obtain ⟨inside, key, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    refine .inl ⟨List.mem_map.mpr
      ⟨_, Array.mem_toList_iff.mpr (Array.getElem_mem inside), by simpa using key⟩,
      (applyPendingDeposit_known_registry found computed).1⟩
  | none =>
    have fresh : depositRegistryKey fork d.pubkey ∉ validatorKeys s := by
      simp only [Array.findIdx?_eq_none_iff, beq_eq_false_iff_ne] at found
      simpa [validatorKeys, List.mem_map] using found
    by_cases bls : d.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
    · exact .inr (.inl ⟨fresh, bls, Except.ok.inj (computed.symm.trans
        (applyPendingDeposit_of_blsCredentials heze found bls))⟩)
    have guard : ¬(Fork.hegota ≤ fork ∧ d.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) :=
      fun h => bls h.2
    -- From PQ a deposit carries no signature, so the check accepts it.
    have accepted : depositSignatureAccepted config checks fork d = .ok true := by
      simp [depositSignatureAccepted, pq, pure, Except.pure]
    simp only [applyPendingDeposit, found, guard, ↓reduceIte, bind_ok_iff] at computed
    obtain ⟨verdict, given, computed⟩ := computed
    rw [accepted] at given
    cases given
    simp only [↓reduceIte, bind_ok_iff] at computed
    obtain ⟨_, checked, added⟩ := computed
    exact .inr (.inr ⟨fresh, bls, checkDepositExtras_eq_ok_iff.mp checked pq,
      addValidatorToRegistry_validators_eq_push added⟩)

/-- A deposit keeps the slot. -/
private theorem applyPendingDeposit_slot
    (computed : applyPendingDeposit config checks s d = .ok s') :
    s'.slot = s.slot := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · rfl
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    rfl
  · obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok added
    rfl

/-- The first validator with key `k`, the one that the status of a deposit reads. -/
private abbrev firstWithKey (s : BeaconState preset fork) (k : BLSPubkey) : Option Validator :=
  s.validators.data.find? (·.pubkey == k)

/-- The first deposit of `before` to key `k` that is not dropped for BLS credentials. -/
private def creatorDeposit (fork : Fork) (before : List PendingDeposit) (k : BLSPubkey) :
    Option PendingDeposit :=
  before.find? fun e => depositRegistryKey fork e.pubkey == k &&
    e.withdrawalCredentials[0] != BLS_WITHDRAWAL_PREFIX[0]

/-- Whether a deposit to key `k`, read after `before`, is postponed. -/
private def postponedKey (config : Config) (s₀ : BeaconState preset fork)
    (before : List PendingDeposit) (k : BLSPubkey) : Bool :=
  -- The validator at the start of the pass exits and is not withdrawn,
  (firstWithKey s₀ k).any (fun v => v.exitEpoch < FAR_FUTURE_EPOCH &&
      getCurrentEpoch s₀ < v.withdrawableEpoch) ||
    -- or, with a positive least delay, a new key that an earlier legacy deposit created.
    (decide (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY) &&
      !(validatorKeys s₀).contains k &&
      (creatorDeposit fork before k).any fun e => isLegacyPubkey e.pubkey.bytes)

/-- What a pass from PQ keeps from its start `s₀` after reading `before`. -/
private def PassInvariant (config : Config) (s₀ : BeaconState preset fork)
    (before : List PendingDeposit) (s : BeaconState preset fork) : Prop :=
  -- The slot stays.
  s.slot = s₀.slot ∧
  -- A key held at the start keeps its first validator.
  ∀ k, (k ∈ validatorKeys s₀ → firstWithKey s k = firstWithKey s₀ k) ∧
    -- A new key has a validator exactly when a deposit read created it, with its exit epochs.
    (k ∉ validatorKeys s₀ → match creatorDeposit fork before k with
      | none => firstWithKey s k = none
      | some e => ∃ v, firstWithKey s k = some v ∧
        v.exitEpoch = (depositExtras config s₀ e).exitEpoch ∧
        v.withdrawableEpoch = (depositExtras config s₀ e).withdrawableEpoch ∧
        (isLegacyPubkey e.pubkey.bytes = true → (getCurrentEpoch s₀).toNat +
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64))

private theorem firstWithKey_eq_none_iff : firstWithKey s k = none ↔ k ∉ validatorKeys s := by
  simp [firstWithKey, validatorKeys, Array.find?_eq_none, List.mem_map]

private theorem creatorDeposit_append :
    creatorDeposit fork (before ++ [d]) k = (creatorDeposit fork before k).or
      (if depositRegistryKey fork d.pubkey = k ∧
        d.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0] then some d else none) := by
  simp only [creatorDeposit, List.find?_append, List.find?_cons, List.find?_nil]
  by_cases c : depositRegistryKey fork d.pubkey = k ∧
      ¬d.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
  · have : (depositRegistryKey fork d.pubkey == k &&
        d.withdrawalCredentials[0] != BLS_WITHDRAWAL_PREFIX[0]) = true := by simpa using c
    rw [this, ite_eq_left_of_eq_true _ _ (eq_true c)]
  · have : (depositRegistryKey fork d.pubkey == k &&
        d.withdrawalCredentials[0] != BLS_WITHDRAWAL_PREFIX[0]) = false := by
      grind
    simp only [this, c, ↓reduceIte]

private theorem passInvariant_start : PassInvariant config s [] s :=
  ⟨rfl, fun k => ⟨fun _ => rfl, fun absent => by
    simpa [creatorDeposit] using firstWithKey_eq_none_iff.mpr absent⟩⟩

/-- The status read at `s` is (exits, not withdrawn) exactly when the deposit is postponed. -/
private theorem postponed_iff (pq : .pq ≤ fork)
    {p : BLSPubkey} {status : Bool × Bool} (inv : PassInvariant config s₀ before s)
    (next : nextEpoch.toNat = (getCurrentEpoch s₀).toNat + 1)
    (ok : depositTargetStatus s nextEpoch p = .ok status) :
    status = (true, false) ↔ postponedKey config s₀ before (depositRegistryKey fork p) = true := by
  have bound : nextEpoch.toNat < 2 ^ 64 := nextEpoch.toNat_lt
  have conv : ∀ v : Validator, ((decide (v.exitEpoch.toNat < 2 ^ 64 - 1),
      decide (v.withdrawableEpoch.toNat < nextEpoch.toNat)) = (true, false)) ↔
      ((v.exitEpoch < FAR_FUTURE_EPOCH && getCurrentEpoch s₀ < v.withdrawableEpoch) = true) := by
    intro v
    have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true, next,
      UInt64.lt_iff_toNat_lt, far]
    omega
  obtain ⟨-, late⟩ := inv
  have stEq := depositTargetStatus_of_ok ok
  obtain ⟨held, fresh⟩ := late (depositRegistryKey fork p)
  by_cases mem : depositRegistryKey fork p ∈ validatorKeys s₀
  · rw [show s.validators.data.find? (·.pubkey == depositRegistryKey fork p) = _ from held mem]
      at stEq
    have has : (validatorKeys s₀).contains (depositRegistryKey fork p) = true :=
      List.contains_iff_mem.mpr mem
    subst stEq
    simp only [postponedKey, has, Bool.not_true, Bool.and_false]
    cases firstWithKey s₀ (depositRegistryKey fork p) with
    | none => simp
    | some v => simpa using conv v
  have none0 : firstWithKey s₀ (depositRegistryKey fork p) = none :=
    firstWithKey_eq_none_iff.mpr mem
  have has : (validatorKeys s₀).contains (depositRegistryKey fork p) = false := by
    simpa using mem
  have fact := fresh mem
  cases cr : creatorDeposit fork before (depositRegistryKey fork p) with
  | none =>
    rw [cr] at fact
    rw [show s.validators.data.find? (·.pubkey == depositRegistryKey fork p) = _ from fact]
      at stEq
    subst stEq
    simp [postponedKey, none0, cr]
  | some e =>
    rw [cr] at fact
    obtain ⟨v, fv, ex, wd, fit⟩ := fact
    rw [show s.validators.data.find? (·.pubkey == depositRegistryKey fork p) = _ from fv] at stEq
    subst stEq
    simp only [postponedKey, none0, cr, has, Option.any_none, Option.any_some,
      Bool.not_false, Bool.and_true, Bool.false_or]
    rw [ex, wd]
    by_cases legacy : isLegacyPubkey e.pubkey.bytes = true
    · -- A legacy creator exits now and is withdrawable after the least delay.
      obtain ⟨exitEq, wdEq⟩ := depositExtras_of_checkDepositExtras pq legacy
        (checkDepositExtras_eq_ok_iff.mpr fun _ _ => fit legacy)
      rw [exitEq, legacy]
      simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_true,
        wdEq, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero]
      omega
    · -- Another creator never exits.
      have noLegacy : isLegacyPubkey e.pubkey.bytes = false := by simpa using legacy
      have exitEq : (depositExtras config s₀ e).exitEpoch = FAR_FUTURE_EPOCH := by
        simp [depositExtras, pq, noLegacy]; rfl
      rw [exitEq, noLegacy]
      simp [FAR_FUTURE_EPOCH]

/-- A postponed deposit keeps the invariant: its key is held at the start or has a creator. -/
private theorem passInvariant_postpone (pq : .pq ≤ fork)
    (inv : PassInvariant config s₀ before s)
    (next : nextEpoch.toNat = (getCurrentEpoch s₀).toNat + 1)
    (ok : depositTargetStatus s nextEpoch d.pubkey = .ok (true, false)) :
    PassInvariant config s₀ (before ++ [d]) s := by
  have post := (postponed_iff pq inv next ok).mp rfl
  obtain ⟨slot, late⟩ := inv
  refine ⟨slot, fun k => ⟨(late k).1, fun absent => ?_⟩⟩
  have fact := (late k).2 absent
  rw [creatorDeposit_append]
  cases cr : creatorDeposit fork before k with
  | some e => rw [cr] at fact; exact fact
  | none =>
    rw [cr] at fact
    by_cases same : depositRegistryKey fork d.pubkey = k
    · subst same
      exfalso
      have none0 : firstWithKey s₀ (depositRegistryKey fork d.pubkey) = none :=
        firstWithKey_eq_none_iff.mpr absent
      simp [postponedKey, none0, cr] at post
    · simp only [Option.none_or, same, false_and, ↓reduceIte]
      exact fact

/-- An applied deposit keeps the invariant, with the deposit read. -/
private theorem passInvariant_apply (pq : .pq ≤ fork)
    (inv : PassInvariant config s₀ before s)
    (computed : applyPendingDeposit config checks s d = .ok s') :
    PassInvariant config s₀ (before ++ [d]) s' := by
  obtain ⟨slot, late⟩ := inv
  refine ⟨(applyPendingDeposit_slot computed).trans slot, fun k => ?_⟩
  obtain ⟨held, fresh⟩ := late k
  rcases applyPendingDeposit_pq_cases pq computed with
    ⟨known, same⟩ | ⟨_, bls, rfl⟩ | ⟨absent, nonBls, fit, pushed⟩
  · have firstEq : firstWithKey s' k = firstWithKey s k := by simp only [firstWithKey, same]
    rw [firstEq]
    refine ⟨held, fun absent0 => ?_⟩
    have fact := fresh absent0
    rw [creatorDeposit_append]
    cases cr : creatorDeposit fork before k with
    | some e => rw [cr] at fact; exact fact
    | none =>
      rw [cr] at fact
      by_cases key : depositRegistryKey fork d.pubkey = k
      · subst key
        exact absurd known (firstWithKey_eq_none_iff.mp fact)
      · simp only [Option.none_or, key, false_and, ↓reduceIte]
        exact fact
  · refine ⟨held, fun absent0 => ?_⟩
    have fact := fresh absent0
    rw [creatorDeposit_append]
    have cond : ¬(depositRegistryKey fork d.pubkey = k ∧
        d.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0]) := fun h => h.2 bls
    simp only [cond, ↓reduceIte, Option.or_none]
    exact fact
  · have epoch : getCurrentEpoch s = getCurrentEpoch s₀ := by simp [getCurrentEpoch, slot]
    have extras : depositExtras config s d = depositExtras config s₀ d := by
      simp only [depositExtras, epoch]
    have newKey : (validatorOfDeposit preset fork d.pubkey d.withdrawalCredentials d.amount
        (depositExtras config s d)).pubkey = depositRegistryKey fork d.pubkey := by
      simp [validatorOfDeposit, validatorOfRounded]
    have firstEq : firstWithKey s' k = (firstWithKey s k).or
        (if depositRegistryKey fork d.pubkey = k then some (validatorOfDeposit preset fork d.pubkey
          d.withdrawalCredentials d.amount (depositExtras config s d)) else none) := by
      simp only [firstWithKey, pushed, Array.find?_push, newKey, beq_iff_eq]
    by_cases key : depositRegistryKey fork d.pubkey = k
    · subst key
      have none1 : firstWithKey s (depositRegistryKey fork d.pubkey) = none :=
        firstWithKey_eq_none_iff.mpr absent
      have absent0 : depositRegistryKey fork d.pubkey ∉ validatorKeys s₀ := by
        intro mem
        have := held mem
        rw [none1] at this
        exact firstWithKey_eq_none_iff.mp this.symm mem
      refine ⟨fun mem => absurd mem absent0, fun _ => ?_⟩
      have fact := fresh absent0
      cases cr : creatorDeposit fork before (depositRegistryKey fork d.pubkey) with
      | some e =>
        rw [cr] at fact
        obtain ⟨v, fv, -⟩ := fact
        rw [none1] at fv
        cases fv
      | none =>
        rw [creatorDeposit_append, cr]
        simp only [Option.none_or, nonBls, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        refine ⟨validatorOfDeposit preset fork d.pubkey d.withdrawalCredentials d.amount
          (depositExtras config s d), by rw [firstEq, none1]; simp, ?_, ?_,
          fun legacy => epoch ▸ fit legacy⟩
        · simp [validatorOfDeposit, validatorOfRounded, extras]
        · simp [validatorOfDeposit, validatorOfRounded, extras]
    · have firstEq' : firstWithKey s' k = firstWithKey s k := by rw [firstEq]; simp [key]
      rw [firstEq']
      refine ⟨held, fun absent0 => ?_⟩
      have fact := fresh absent0
      rw [creatorDeposit_append]
      simp only [key, false_and, ↓reduceIte, Option.or_none]
      exact fact

/-- The deposits of a list that `keep` selects, each judged after the deposits before it. -/
private def selectRead (keep : List PendingDeposit → PendingDeposit → Bool) :
    List PendingDeposit → List PendingDeposit → List PendingDeposit
  | _, [] => []
  | before, d :: rest => (if keep before d then [d] else []) ++ selectRead keep (before ++ [d]) rest

/-- Whether a deposit read after `before` is postponed. -/
private abbrev postponedDeposit (config : Config) (s₀ : BeaconState preset fork)
    (before : List PendingDeposit) (d : PendingDeposit) : Bool :=
  postponedKey config s₀ before (depositRegistryKey fork d.pubkey)

/-- From PQ, a pass postpones the deposits whose validator waits, and applies the others.

Both keep their order. -/
private theorem passPendingDeposits_pq {stop : PendingDeposit → Bool} {available : Gwei}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- The next epoch is one past the current epoch.
    (next : nextEpoch.toNat = (getCurrentEpoch s₀).toNat + 1) :
    -- For any remaining suffix of the queue:
    ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
      {count : Nat} {postponed : Array PendingDeposit} {pass} (before : List PendingDeposit),
      -- The invariant holds before the remaining deposits.
      PassInvariant config s₀ before state →
      -- The pass succeeds on the remaining deposits.
      passPendingDeposits config checks stop nextEpoch available state processed count postponed
        deposits = .ok pass →
      -- The pass reads a prefix of the queue.
      ∃ read, deposits = read ++ pass.1.rest ∧
        -- Postponed deposits are appended in order.
        pass.1.postponed.toList =
          postponed.toList ++ selectRead (postponedDeposit config s₀) before read ∧
        -- The remaining deposits are applied in order.
        (selectRead (fun b d => !postponedDeposit config s₀ b d) before read).foldlM
          (applyPendingDeposit config checks) state = .ok pass.1.state
  | [], _, _, _, _, _, _, _, computed => by
    simp only [passPendingDeposits, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨[], rfl, by simp [selectRead], rfl⟩
  | deposit :: rest, state, processed, count, postponed, pass, before, inv, computed => by
    unfold passPendingDeposits at computed
    split at computed
    · cases computed
      exact ⟨[], rfl, by simp [selectRead], rfl⟩
    obtain ⟨⟨exited, withdrawn⟩, found, computed⟩ := bind_ok_iff.mp computed
    have ok := liftAccessor_ok.mp found
    have iff := postponed_iff pq inv next ok
    dsimp only at computed
    split at computed
    · -- A withdrawn validator's deposit is applied.
      rename_i isWithdrawn
      obtain ⟨state', step, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨_, later, computed⟩ := bind_ok_iff.mp computed
      cases computed
      obtain ⟨read, split, pushed, applies⟩ :=
        passPendingDeposits_pq pq next (before ++ [deposit]) (passInvariant_apply pq inv step) later
      have notPost : postponedDeposit config s₀ before deposit = false :=
        Bool.eq_false_iff.mpr fun h => by cases iff.mpr h; simp at isWithdrawn
      refine ⟨deposit :: read, by simp [split], ?_, ?_⟩
      · simp [selectRead, notPost, pushed]
      · simp only [selectRead, notPost, Bool.not_false, ↓reduceIte, List.singleton_append]
        rw [List.foldlM_cons, step]
        exact applies
    rename_i notWithdrawn
    split at computed
    · -- An exiting, unwithdrawn validator's deposit is postponed.
      rename_i isExited
      obtain ⟨_, later, computed⟩ := bind_ok_iff.mp computed
      cases computed
      simp only [Bool.not_eq_true] at notWithdrawn
      subst isExited notWithdrawn
      obtain ⟨read, split, pushed, applies⟩ := passPendingDeposits_pq pq next
        (before ++ [deposit]) (passInvariant_postpone pq inv next ok) later
      have post : postponedDeposit config s₀ before deposit = true := iff.mp rfl
      refine ⟨deposit :: read, by simp [split], ?_, ?_⟩
      · simp [selectRead, post, pushed]
      · simpa [selectRead, post] using applies
    -- Any other deposit is applied if the churn allows it.
    rename_i notExited
    simp only [Bool.not_eq_true] at notWithdrawn notExited
    have notPost : postponedDeposit config s₀ before deposit = false :=
      Bool.eq_false_iff.mpr fun h => by cases iff.mpr h; simp at notExited
    obtain ⟨total, -, computed⟩ := bind_ok_iff.mp computed
    split at computed
    · cases computed
      exact ⟨[], rfl, by simp [selectRead], rfl⟩
    obtain ⟨state', step, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, later, computed⟩ := bind_ok_iff.mp computed
    cases computed
    obtain ⟨read, split, pushed, applies⟩ :=
      passPendingDeposits_pq pq next (before ++ [deposit]) (passInvariant_apply pq inv step) later
    refine ⟨deposit :: read, by simp [split], ?_, ?_⟩
    · simp [selectRead, notPost, pushed]
    · simp only [selectRead, notPost, Bool.not_false, ↓reduceIte, List.singleton_append]
      rw [List.foldlM_cons, step]
      exact applies

private theorem selectRead_eq_filter (keep : List PendingDeposit → PendingDeposit → Bool) :
    ∀ (l before : List PendingDeposit),
      (l.zipIdx.filter fun x => keep (before ++ l.take x.2) x.1).map (·.1) =
        selectRead keep before l
  | [], _ => rfl
  | d :: l, before => by
    simp only [selectRead, ← selectRead_eq_filter keep l (before ++ [d])]
    simp only [List.zipIdx_cons', List.filter_cons, List.take_zero, List.append_nil,
      List.filter_map]
    have tail : (List.filter ((fun x => keep (before ++ List.take x.2 (d :: l)) x.1) ∘
        Prod.map id (· + 1)) l.zipIdx) =
        l.zipIdx.filter fun x => keep (before ++ [d] ++ List.take x.2 l) x.1 := by
      apply List.filter_congr
      intro x _
      simp [List.take_succ_cons]
    rw [tail]
    cases keep before d <;> simp [Function.comp_def]

private theorem selectRead_perm (keep : List PendingDeposit → PendingDeposit → Bool) :
    ∀ (l before : List PendingDeposit),
      (selectRead keep before l ++ selectRead (fun b d => !keep b d) before l).Perm l
  | [], _ => .nil
  | d :: l, before => by
    have ih := selectRead_perm keep l (before ++ [d])
    cases h : keep before d
    · simp only [selectRead, h, Bool.not_false, ↓reduceIte]
      exact List.perm_middle.trans (ih.cons d)
    · simp only [selectRead, h, Bool.not_true, ↓reduceIte, List.cons_append]
      exact ih.cons d

/-- From PQ, a pass postpones the deposits whose validator at its start exits and is not withdrawn.

When the least withdrawability delay is positive, it also postpones each later deposit to a new key.

That key is one that an earlier legacy deposit of the pass created.

It credits or loses each deposit that it applies, in order, with keys in the form of the registry.
-/
theorem processPendingDeposits_accounting_pq {electra : .pectra ≤ fork}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- The pending-deposit step takes `state` to `after`.
    (computed : processPendingDeposits config checks state electra = .ok after) :
    -- The key in the form of the registry: a legacy BLS key names its derived key.
    let key := fun deposit : PendingDeposit => depositRegistryKey fork deposit.pubkey
    -- The first validator with key `k` in `state` exits and is not withdrawn.
    --
    -- The far future: Phase 0 beacon chain specification, §Constants, Misc.
    let waits := fun k : BLSPubkey => (state.validators.data.find? (·.pubkey == k)).any
      fun validator => validator.exitEpoch < FAR_FUTURE_EPOCH &&
        getCurrentEpoch state < validator.withdrawableEpoch
    -- A deposit read after `before` is postponed when its validator waits.
    let postponed := fun (before : List PendingDeposit) (deposit : PendingDeposit) =>
      waits (key deposit) ||
        -- It is also postponed when the least withdrawability delay is positive, its key is new,
        (decide (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY) &&
          !(validatorKeys state).contains (key deposit) &&
          -- and the first deposit before it that created that key has a legacy key.
          (before.find? fun earlier => key earlier == key deposit &&
              earlier.withdrawalCredentials[0] != BLS_WITHDRAWAL_PREFIX[0]).any
            fun earlier => isLegacyPubkey earlier.pubkey.bytes)
    ∃ read rest : List PendingDeposit,
      -- The step reads a prefix of the queue and leaves the rest.
      (state.pendingDeposits electra).data.toList = read ++ rest ∧
      -- It moves the postponed deposits, in order, behind the rest.
      (after.pendingDeposits electra).data.toList = rest ++
        (read.zipIdx.filter fun x => postponed (read.take x.2) x.1).map (·.1) ∧
      -- It applies the others in order, and each is credited or lost.
      ∃ credited lost,
        DepositAccounting config checks fork (validatorKeys state)
          ((read.zipIdx.filter fun x => !postponed (read.take x.2) x.1).map (·.1))
          (validatorKeys after) credited lost ∧
        -- With one balance per validator, the credits give the increase in balances.
        (BalancesMatch state →
          balanceSum after = balanceSum state + pendingAmount credited ∧
          -- The losses give the exact decrease in the sum of balances and queued amounts.
          balanceSum after + pendingAmount (after.pendingDeposits electra).data.toList +
              pendingAmount lost =
            balanceSum state + pendingAmount (state.pendingDeposits electra).data.toList) := by
  intro key waits postponed
  have same : postponed = postponedDeposit config state := rfl
  rw [same]
  obtain ⟨nextEpoch, _, _, _, pass, added, -, -, -, passed, vals, bals, queue, -⟩ :=
    processPendingDeposits_pass computed
  have next : nextEpoch.toNat = (getCurrentEpoch state).toNat + 1 :=
    (addChecked_ok_iff.mp (mapError_ok_iff.mp added)).2
  obtain ⟨read, split, pushed, applies⟩ :=
    passPendingDeposits_pq pq next [] passInvariant_start passed
  obtain ⟨credited, lost, account, sum⟩ := foldlM_applyPendingDeposit_accounting applies
  have keysAfter : validatorKeys after = validatorKeys pass.1.state := by simp [validatorKeys, vals]
  have sumAfter : balanceSum after = balanceSum pass.1.state := by simp [balanceSum, bals]
  have moved := selectRead_eq_filter (postponedDeposit config state) read []
  have kept := selectRead_eq_filter (fun b d => !postponedDeposit config state b d) read []
  simp only [List.nil_append] at moved kept
  have queueAfter : (after.pendingDeposits electra).data.toList = pass.1.rest ++
      selectRead (postponedDeposit config state) [] read := by
    rw [queue, Array.toList_append, pushed]
    simp
  refine ⟨read, pass.1.rest, split, by rw [queueAfter, moved], credited, lost,
    by rw [keysAfter, kept]; exact account, fun holds => ⟨sumAfter.trans (sum holds), ?_⟩⟩
  -- The deposits read are the applied ones and the postponed ones.
  have split' := (account.perm.map (·.amount.toNat)).sum_nat
  have amounts :=
    ((selectRead_perm (postponedDeposit config state) read []).map (·.amount.toNat)).sum_nat
  have raised := sum holds
  have q0 := congrArg pendingAmount split
  rw [sumAfter, queueAfter]
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts split' raised q0 ⊢
  omega

end EthLib.Consensus
