module

public import EthLib.Consensus.Proofs.Transition.PendingDepositAccounting

/-!
# Pending-deposit accounting through PQ

Extends the pending-deposit ledger from Electra through the PQ fork using registry keys.

Also shows why raw-key accounting fails from PQ when a legacy key maps to a registered derived key.
-/

@[expose] public section

namespace EthLib.Consensus


open EthLib.Base
open EthLib.Base.Uint64 (addChecked_ok_iff)
open EthLib.Cryptography.Bls (BLSPubkey)

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
 {state after s s' s₀ : BeaconState preset fork} {before : List PendingDeposit} {d : PendingDeposit}
 {nextEpoch : Epoch} {k : BLSPubkey}

/-- A deposit keeps the slot. -/
private theorem slot_apply (computed : applyPendingDeposit config checks s d = .ok s') :
  s'.slot = s.slot := by
 rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
 · rfl
 · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
   rfl
 · obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok added
   rfl

/-- From PQ, a deposit tops up, drops for BLS credentials, or adds a validator. -/
private theorem apply_pq
  -- The fork is at least PQ.
  (pq : .pq ≤ fork)
  -- Applying the pending deposit succeeds.
  (computed : applyPendingDeposit config checks s d = .ok s') :
  -- Either the registry key is already present and the registry is unchanged,
  (depositRegistryKey fork d.pubkey ∈ validatorKeys s ∧ s'.validators = s.validators) ∨
  -- or the key is new with BLS credentials and the state is unchanged,
  (depositRegistryKey fork d.pubkey ∉ validatorKeys s ∧
   d.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] ∧ s' = s) ∨
  -- or the key is new with non-BLS credentials and a validator is appended.
  (depositRegistryKey fork d.pubkey ∉ validatorKeys s ∧
   d.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0] ∧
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
  have accepted : depositSignatureAccepted config checks fork d = .ok true := by
   simp [depositSignatureAccepted, pq, pure, Except.pure]
  simp only [applyPendingDeposit, found, guard, ↓reduceIte, bind_ok_iff] at computed
  obtain ⟨verdict, given, computed⟩ := computed
  rw [accepted] at given
  cases given
  simp only [↓reduceIte, bind_ok_iff] at computed
  obtain ⟨_, checked, added⟩ := computed
  refine .inr (.inr ⟨fresh, bls, fun legacy => ?_,
   addValidatorToRegistry_validators_eq_push added⟩)
  simp only [checkDepositExtras, pq, legacy, and_self, ↓reduceIte, discard, liftArith] at checked
  cases sum : Uint64.addChecked (getCurrentEpoch s) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY with
  | error _ =>
   rw [sum] at checked
   cases checked
  | ok _ => exact (addChecked_ok_iff.mp sum).1

/-- The first validator with key `k`. -/
private abbrev first (s : BeaconState preset fork) (k : BLSPubkey) : Option Validator :=
 s.validators.data.find? (·.pubkey == k)

/-- The first deposit of `before` to key `k` that is not dropped for BLS credentials. -/
private def creator (fork : Fork) (before : List PendingDeposit) (k : BLSPubkey) :
    Option PendingDeposit :=
 before.find? fun e => depositRegistryKey fork e.pubkey == k &&
  e.withdrawalCredentials[0] != BLS_WITHDRAWAL_PREFIX[0]

/-- Whether a deposit read after `before` to key `k` is postponed. -/
private def PostK (config : Config) (s₀ : BeaconState preset fork) (before : List PendingDeposit)
  (k : BLSPubkey) : Bool :=
 (first s₀ k).any (fun v => v.exitEpoch < FAR_FUTURE_EPOCH &&
   getCurrentEpoch s₀ < v.withdrawableEpoch) ||
  (decide (Fork.pq ≤ fork) && decide (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY) &&
   !(validatorKeys s₀).contains k &&
   (creator fork before k).any fun e => isLegacyPubkey e.pubkey.bytes)

/-- What a pass keeps from its start `s₀` after reading `before`. -/
private def Inv (config : Config) (s₀ : BeaconState preset fork) (before : List PendingDeposit)
  (s : BeaconState preset fork) : Prop :=
 s.slot = s₀.slot ∧
 (fork < .pq → ∀ e p, depositTargetStatus s e p = depositTargetStatus s₀ e p) ∧
 (.pq ≤ fork → ∀ k, (k ∈ validatorKeys s₀ → first s k = first s₀ k) ∧
  (k ∉ validatorKeys s₀ → match creator fork before k with
   | none => first s k = none
   | some e => ∃ v, first s k = some v ∧
     v.exitEpoch = (depositExtras config s₀ e).exitEpoch ∧
     v.withdrawableEpoch = (depositExtras config s₀ e).withdrawableEpoch ∧
     (isLegacyPubkey e.pubkey.bytes = true → (getCurrentEpoch s₀).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)))

private theorem first_none_iff : first s k = none ↔ k ∉ validatorKeys s := by
 simp [first, validatorKeys, Array.find?_eq_none, List.mem_map]

private theorem creator_append :
  creator fork (before ++ [d]) k = (creator fork before k).or
   (if depositRegistryKey fork d.pubkey = k ∧
    d.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0] then some d else none) := by
 simp only [creator, List.find?_append, List.find?_cons, List.find?_nil]
 by_cases c : depositRegistryKey fork d.pubkey = k ∧
   ¬d.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
 · have : (depositRegistryKey fork d.pubkey == k &&
     d.withdrawalCredentials[0] != BLS_WITHDRAWAL_PREFIX[0]) = true := by simpa using c
   rw [this, ite_eq_left_of_eq_true _ _ (eq_true c)]
 · have : (depositRegistryKey fork d.pubkey == k &&
     d.withdrawalCredentials[0] != BLS_WITHDRAWAL_PREFIX[0]) = false := by
    grind
   simp only [this, c, ↓reduceIte]

private theorem extras_congr (same : s'.slot = s.slot) :
  depositExtras config s' d = depositExtras config s d := by
 have epoch : getCurrentEpoch s' = getCurrentEpoch s := by simp [getCurrentEpoch, same]
 simp only [depositExtras, epoch]

private theorem inv_start : Inv config s [] s :=
 ⟨rfl, fun _ _ _ => rfl, fun _ k => ⟨fun _ => rfl, fun absent => by
  simpa [creator] using first_none_iff.mpr absent⟩⟩

/-- The status read at `s` is (exits, not withdrawn) exactly when the deposit is postponed. -/
private theorem post_iff
  {p : BLSPubkey} {st : Bool × Bool} (inv : Inv config s₀ before s)
  (next : nextEpoch.toNat = (getCurrentEpoch s₀).toNat + 1)
  (ok : depositTargetStatus s nextEpoch p = .ok st) :
  st = (true, false) ↔ PostK config s₀ before (depositRegistryKey fork p) = true := by
 have bound : nextEpoch.toNat < 2 ^ 64 := nextEpoch.toNat_lt
 have conv : ∀ v : Validator, ((decide (v.exitEpoch.toNat < 2 ^ 64 - 1),
   decide (v.withdrawableEpoch.toNat < nextEpoch.toNat)) = (true, false)) ↔
   ((v.exitEpoch < FAR_FUTURE_EPOCH && getCurrentEpoch s₀ < v.withdrawableEpoch) = true) := by
  intro v
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true, next,
   UInt64.lt_iff_toNat_lt, far]
  omega
 obtain ⟨slot, early, late⟩ := inv
 by_cases pq : Fork.pq ≤ fork
 · have stEq := depositTargetStatus_of_ok ok
   obtain ⟨held, fresh⟩ := late pq (depositRegistryKey fork p)
   by_cases mem : depositRegistryKey fork p ∈ validatorKeys s₀
   · have hfind := held mem
     rw [show s.validators.data.find? (·.pubkey == depositRegistryKey fork p) = _ from hfind]
       at stEq
     have has : (validatorKeys s₀).contains (depositRegistryKey fork p) = true :=
      List.contains_iff_mem.mpr mem
     subst stEq
     simp only [PostK, has, Bool.not_true, Bool.and_false]
     cases first s₀ (depositRegistryKey fork p) with
     | none => simp
     | some v => simpa using conv v
   · have none0 : first s₀ (depositRegistryKey fork p) = none := first_none_iff.mpr mem
     have has : (validatorKeys s₀).contains (depositRegistryKey fork p) = false := by
      simpa using mem
     have fact := fresh mem
     cases cr : creator fork before (depositRegistryKey fork p) with
     | none =>
      rw [cr] at fact
      rw [show s.validators.data.find? (·.pubkey == depositRegistryKey fork p) = _ from fact]
        at stEq
      subst stEq
      simp [PostK, none0, cr]
     | some e =>
      rw [cr] at fact
      obtain ⟨v, fv, ex, wd, fit⟩ := fact
      rw [show s.validators.data.find? (·.pubkey == depositRegistryKey fork p) = _ from fv] at stEq
      subst stEq
      simp only [PostK, none0, cr, has, pq, Option.any_none, Option.any_some, decide_true,
       Bool.true_and, Bool.not_false, Bool.and_true, Bool.false_or]
      rw [ex, wd]
      by_cases legacy : isLegacyPubkey e.pubkey.bytes = true
      · have fits := fit legacy
        have exitEq : (depositExtras config s₀ e).exitEpoch = getCurrentEpoch s₀ := by
         simp [depositExtras, pq, legacy, fits]
        have wdEq : (depositExtras config s₀ e).withdrawableEpoch.toNat =
          (getCurrentEpoch s₀).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
         simp [depositExtras, pq, legacy, fits, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
        rw [exitEq, legacy]
        simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_true,
         wdEq, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero]
        omega
      · have noLegacy : isLegacyPubkey e.pubkey.bytes = false := by simpa using legacy
        have exitEq : (depositExtras config s₀ e).exitEpoch = FAR_FUTURE_EPOCH := by
         simp [depositExtras, pq, noLegacy]; rfl
        rw [exitEq, noLegacy]
        simp [FAR_FUTURE_EPOCH]
 · rw [early (Nat.lt_of_not_le pq) nextEpoch p] at ok
   have stEq := depositTargetStatus_of_ok ok
   subst stEq
   simp only [PostK, pq, decide_false, Bool.false_and, Bool.or_false]
   cases h : s₀.validators.data.find? (·.pubkey == depositRegistryKey fork p) with
   | none => simp [h]
   | some v => simpa [h] using conv v

/-- A postponed deposit keeps the invariant: its key is held at the start or has a creator. -/
private theorem inv_postpone
  (inv : Inv config s₀ before s)
  (next : nextEpoch.toNat = (getCurrentEpoch s₀).toNat + 1)
  (ok : depositTargetStatus s nextEpoch d.pubkey = .ok (true, false)) :
  Inv config s₀ (before ++ [d]) s := by
 have post := (post_iff inv next ok).mp rfl
 obtain ⟨slot, early, late⟩ := inv
 refine ⟨slot, early, fun pq k => ⟨(late pq k).1, fun absent => ?_⟩⟩
 have fact := (late pq k).2 absent
 rw [creator_append]
 cases cr : creator fork before k with
 | some e => rw [cr] at fact; exact fact
 | none =>
  rw [cr] at fact
  by_cases same : depositRegistryKey fork d.pubkey = k
  · subst same
    exfalso
    have none0 : first s₀ (depositRegistryKey fork d.pubkey) = none := first_none_iff.mpr absent
    simp [PostK, none0, cr] at post
  · simp only [Option.none_or, same, false_and, ↓reduceIte]
    exact fact

/-- An applied deposit keeps the invariant, with the deposit read. -/
private theorem inv_apply
  (inv : Inv config s₀ before s)
  (computed : applyPendingDeposit config checks s d = .ok s') :
  Inv config s₀ (before ++ [d]) s' := by
 obtain ⟨slot, early, late⟩ := inv
 have slot' := slot_apply computed
 refine ⟨slot'.trans slot, fun lt e p => ?_, fun pq k => ?_⟩
 · rw [← early lt e p, depositTargetStatus_applyPendingDeposit lt computed]
 obtain ⟨held, fresh⟩ := late pq k
 rcases apply_pq pq computed with ⟨known, same⟩ | ⟨_, bls, rfl⟩ | ⟨absent, nonBls, fit, pushed⟩
 · have firstEq : first s' k = first s k := by simp only [first, same]
   rw [firstEq]
   refine ⟨held, fun absent0 => ?_⟩
   have fact := fresh absent0
   rw [creator_append]
   cases cr : creator fork before k with
   | some e => rw [cr] at fact; exact fact
   | none =>
    rw [cr] at fact
    by_cases key : depositRegistryKey fork d.pubkey = k
    · subst key
      exact absurd known (first_none_iff.mp fact)
    · simp only [Option.none_or, key, false_and, ↓reduceIte]
      exact fact
 · refine ⟨held, fun absent0 => ?_⟩
   have fact := fresh absent0
   rw [creator_append]
   have cond : ¬(depositRegistryKey fork d.pubkey = k ∧
     d.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0]) := fun h => h.2 bls
   simp only [cond, ↓reduceIte, Option.or_none]
   exact fact
 · have epoch : getCurrentEpoch s = getCurrentEpoch s₀ := by simp [getCurrentEpoch, slot]
   have newKey : (validatorOfDeposit preset fork d.pubkey d.withdrawalCredentials d.amount
     (depositExtras config s d)).pubkey = depositRegistryKey fork d.pubkey := by
    simp [validatorOfDeposit, validatorOfRounded]
   have firstEq : first s' k = (first s k).or
     (if depositRegistryKey fork d.pubkey = k then some (validatorOfDeposit preset fork d.pubkey
      d.withdrawalCredentials d.amount (depositExtras config s d)) else none) := by
    simp only [first, pushed, Array.find?_push, newKey, beq_iff_eq]
   by_cases key : depositRegistryKey fork d.pubkey = k
   · subst key
     have none1 : first s (depositRegistryKey fork d.pubkey) = none := first_none_iff.mpr absent
     have absent0 : depositRegistryKey fork d.pubkey ∉ validatorKeys s₀ := by
      intro mem
      have := held mem
      rw [none1] at this
      exact first_none_iff.mp this.symm mem
     refine ⟨fun mem => absurd mem absent0, fun _ => ?_⟩
     have fact := fresh absent0
     cases cr : creator fork before (depositRegistryKey fork d.pubkey) with
     | some e =>
      rw [cr] at fact
      obtain ⟨v, fv, -⟩ := fact
      rw [none1] at fv
      cases fv
     | none =>
      rw [creator_append, cr]
      simp only [Option.none_or, nonBls, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      refine ⟨validatorOfDeposit preset fork d.pubkey d.withdrawalCredentials d.amount
       (depositExtras config s d), by rw [firstEq, none1]; simp, ?_, ?_,
       fun legacy => epoch ▸ fit legacy⟩
      · simp [validatorOfDeposit, validatorOfRounded, extras_congr slot]
      · simp [validatorOfDeposit, validatorOfRounded, extras_congr slot]
   · have firstEq' : first s' k = first s k := by rw [firstEq]; simp [key]
     rw [firstEq']
     refine ⟨held, fun absent0 => ?_⟩
     have fact := fresh absent0
     rw [creator_append]
     simp only [key, false_and, ↓reduceIte, Option.or_none]
     exact fact

/-- The deposits of `read` that `keep` selects, each judged after the deposits before it. -/
private def sel (keep : List PendingDeposit → PendingDeposit → Bool) :
  List PendingDeposit → List PendingDeposit → List PendingDeposit
 | _, [] => []
 | before, d :: rest => (if keep before d then [d] else []) ++ sel keep (before ++ [d]) rest

/-- Whether a deposit read after `before` is postponed. -/
private abbrev Post (config : Config) (s₀ : BeaconState preset fork) (before : List PendingDeposit)
  (d : PendingDeposit) : Bool :=
 PostK config s₀ before (depositRegistryKey fork d.pubkey)

/-- A pass postpones exactly the deposits that `Post` selects, and applies the others in order. -/
private theorem pass_ledger {stop : PendingDeposit → Bool} {available : Gwei}
  -- The next epoch is one past the current epoch.
  (next : nextEpoch.toNat = (getCurrentEpoch s₀).toNat + 1) :
  -- For any remaining suffix of the queue:
  ∀ {deposits : List PendingDeposit} {state : BeaconState preset fork} {processed : Gwei}
   {count : Nat} {postponed : Array PendingDeposit} {pass} (before : List PendingDeposit),
   -- The invariant holds before the remaining deposits.
   Inv config s₀ before state →
   -- The pass succeeds on the remaining deposits.
   passPendingDeposits config checks stop nextEpoch available state processed count postponed
    deposits = .ok pass →
   -- The pass reads a prefix of the queue.
   ∃ read, deposits = read ++ pass.1.rest ∧
    -- Postponed deposits are appended in order.
    pass.1.postponed.toList = postponed.toList ++ sel (Post config s₀) before read ∧
    -- The remaining deposits are applied in order.
    (sel (fun b d => !Post config s₀ b d) before read).foldlM
     (applyPendingDeposit config checks) state = .ok pass.1.state
 | [], _, _, _, _, _, _, _, computed => by
  simp only [passPendingDeposits, pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  exact ⟨[], rfl, by simp [sel], rfl⟩
 | deposit :: rest, state, processed, count, postponed, pass, before, inv, computed => by
  unfold passPendingDeposits at computed
  split at computed
  · cases computed
    exact ⟨[], rfl, by simp [sel], rfl⟩
  obtain ⟨⟨exited, withdrawn⟩, found, computed⟩ := bind_ok_iff.mp computed
  have ok := liftAccessor_ok.mp found
  have iff := post_iff inv next ok
  dsimp only at computed
  split at computed
  · rename_i isWithdrawn
    obtain ⟨state', step, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, later, computed⟩ := bind_ok_iff.mp computed
    cases computed
    obtain ⟨read, split, pushed, applies⟩ :=
     pass_ledger next (before ++ [deposit]) (inv_apply inv step) later
    have notPost : Post config s₀ before deposit = false :=
     Bool.eq_false_iff.mpr fun h => by cases iff.mpr h; simp at isWithdrawn
    refine ⟨deposit :: read, by simp [split], ?_, ?_⟩
    · simp [sel, notPost, pushed]
    · simp only [sel, notPost, Bool.not_false, ↓reduceIte, List.singleton_append]
      rw [List.foldlM_cons, step]
      exact applies
  rename_i notWithdrawn
  split at computed
  · rename_i isExited
    obtain ⟨_, later, computed⟩ := bind_ok_iff.mp computed
    cases computed
    simp only [Bool.not_eq_true] at notWithdrawn
    subst isExited notWithdrawn
    obtain ⟨read, split, pushed, applies⟩ :=
     pass_ledger next (before ++ [deposit]) (inv_postpone inv next ok) later
    have post : Post config s₀ before deposit = true := iff.mp rfl
    refine ⟨deposit :: read, by simp [split], ?_, ?_⟩
    · simp [sel, post, pushed]
    · simpa [sel, post] using applies
  rename_i notExited
  simp only [Bool.not_eq_true] at notWithdrawn notExited
  have notPost : Post config s₀ before deposit = false :=
   Bool.eq_false_iff.mpr fun h => by cases iff.mpr h; simp at notExited
  obtain ⟨total, -, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · cases computed
    exact ⟨[], rfl, by simp [sel], rfl⟩
  obtain ⟨state', step, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, later, computed⟩ := bind_ok_iff.mp computed
  cases computed
  obtain ⟨read, split, pushed, applies⟩ :=
   pass_ledger next (before ++ [deposit]) (inv_apply inv step) later
  refine ⟨deposit :: read, by simp [split], ?_, ?_⟩
  · simp [sel, notPost, pushed]
  · simp only [sel, notPost, Bool.not_false, ↓reduceIte, List.singleton_append]
    rw [List.foldlM_cons, step]
    exact applies

private theorem sel_eq (keep : List PendingDeposit → PendingDeposit → Bool) :
  ∀ (l before : List PendingDeposit),
   (l.zipIdx.filter fun x => keep (before ++ l.take x.2) x.1).map (·.1) = sel keep before l
 | [], _ => rfl
 | d :: l, before => by
  simp only [sel, ← sel_eq keep l (before ++ [d])]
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

private theorem sel_perm (keep : List PendingDeposit → PendingDeposit → Bool) :
  ∀ (l before : List PendingDeposit),
   (sel keep before l ++ sel (fun b d => !keep b d) before l).Perm l
 | [], _ => .nil
 | d :: l, before => by
  have ih := sel_perm keep l (before ++ [d])
  cases h : keep before d
  · simp only [sel, h, Bool.not_false, ↓reduceIte]
    exact List.perm_middle.trans (ih.cons d)
  · simp only [sel, h, Bool.not_true, ↓reduceIte,
     List.cons_append]
    exact ih.cons d

/-- The deposit with its key in registry form. -/
private abbrev rekey (fork : Fork) (d : PendingDeposit) : PendingDeposit :=
 { d with pubkey := depositRegistryKey fork d.pubkey }

private theorem sig_rekey :
  depositSignatureAccepted config checks fork (rekey fork d) =
   depositSignatureAccepted config checks fork d := by
 by_cases pq : Fork.pq ≤ fork
 · simp [depositSignatureAccepted, pq]
 · simp only [rekey, depositRegistryKey_of_lt_pq (Nat.lt_of_not_le pq)]

private theorem acct_nil {keys final : List BLSPubkey} {credited lost : List PendingDeposit}
  (account : DepositAccounting config checks fork keys [] final credited lost) :
  final = keys ∧ credited = [] ∧ lost = [] := by
 cases account
 exact ⟨rfl, rfl, rfl⟩

private theorem foldlM_rekeyed
  {deposits : List PendingDeposit}
  (computed : deposits.foldlM (applyPendingDeposit config checks) state = .ok after) :
  ∃ credited lost : List PendingDeposit,
   DepositAccounting config checks fork (validatorKeys state) (deposits.map (rekey fork))
    (validatorKeys after) (credited.map (rekey fork)) (lost.map (rekey fork)) ∧
   (BalancesMatch state → balanceSum after = balanceSum state + pendingAmount credited) := by
 induction deposits generalizing state with
 | nil =>
  cases computed
  exact ⟨[], [], .nil, fun _ => by simp [pendingAmount]⟩
 | cons deposit rest ih =>
  rw [List.foldlM_cons, bind_ok_iff] at computed
  obtain ⟨middle, first, later⟩ := computed
  obtain ⟨credited, lost, tail, sum⟩ := ih later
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
   exact ⟨deposit :: credited, lost, .topUp (deposit := rekey fork deposit) known tail,
    credit fun _ => raised⟩
  | none =>
   have fresh : depositRegistryKey fork deposit.pubkey ∉ validatorKeys state := by
    simp only [Array.findIdx?_eq_none_iff, beq_eq_false_iff_ne] at found
    simpa [validatorKeys, List.mem_map] using found
   by_cases bls : .hegota ≤ fork ∧ deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
   · have same := Except.ok.inj (first.symm.trans
      (applyPendingDeposit_of_blsCredentials bls.1 found bls.2))
     subst middle
     exact ⟨credited, deposit :: lost, .drop (deposit := rekey fork deposit) fresh (.inl bls) tail,
      sum⟩
   simp only [applyPendingDeposit, found, bls, ↓reduceIte, bind_ok_iff] at first
   obtain ⟨verdict, checked, first⟩ := first
   cases verdict with
   | false =>
    cases first
    exact ⟨credited, deposit :: lost,
     .drop (deposit := rekey fork deposit) fresh (.inr (sig_rekey.trans checked)) tail, sum⟩
   | true =>
    obtain ⟨_, _, added⟩ := bind_ok_iff.mp first
    have keys : validatorKeys middle =
        validatorKeys state ++ [depositRegistryKey fork deposit.pubkey] := by
     simp [validatorKeys, addValidatorToRegistry_validators_eq_push added, validatorOfDeposit,
      validatorOfRounded]
    rw [keys] at tail
    refine ⟨deposit :: credited, lost,
     .create (deposit := rekey fork deposit) fresh bls (sig_rekey.trans checked) tail,
     credit fun holds => ?_⟩
    simp [balanceSum, (addValidatorToRegistry_push added holds).2]

/-- A pending-deposit pass from Electra through PQ accounts for applied deposits by registry key. -/
theorem processPendingDeposits_accounting_pq {preset : Preset} {fork : Fork} {config : Config}
    {checks : SignatureChecks} {state after : BeaconState preset fork}
    -- The fork is at least Electra.
    {electra : .pectra ≤ fork}
    -- The epoch pending-deposit pass succeeds.
    (computed : processPendingDeposits config checks state electra = .ok after) :
    -- The key in registry form: from PQ a legacy BLS key names its derived key.
    let key := fun d : PendingDeposit => depositRegistryKey fork d.pubkey
    let rekeyed := fun d : PendingDeposit => { d with pubkey := key d }
    -- The first validator with key `k` in `state` exits and is not yet withdrawable.
    let waits := fun k : BLSPubkey => (state.validators.data.find? (·.pubkey == k)).any fun v =>
      v.exitEpoch < FAR_FUTURE_EPOCH && getCurrentEpoch state < v.withdrawableEpoch
    -- A deposit is postponed when its validator waits or an earlier legacy deposit exits at once.
    let postponed := fun (before : List PendingDeposit) (d : PendingDeposit) =>
      waits (key d) || (decide (Fork.pq ≤ fork) &&
        decide (0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY) &&
        !(validatorKeys state).contains (key d) &&
        (before.find? fun e => key e == key d &&
          e.withdrawalCredentials.get 0 != BLS_WITHDRAWAL_PREFIX.get 0).any
          fun e => isLegacyPubkey e.pubkey.bytes)
    let queue := (state.pendingDeposits electra).data.toList
    let queue' := (after.pendingDeposits electra).data.toList
    ∃ read rest : List PendingDeposit,
      -- The step reads a prefix of the queue and leaves the rest.
      queue = read ++ rest ∧
      -- It moves the postponed deposits, in order, behind the rest.
      queue' = rest ++
        (read.zipIdx.filter fun x => postponed (read.take x.2) x.1).map (·.1) ∧
      -- The ledger classifies the remaining deposits, in order, with registry keys.
      ∃ credited lost : List PendingDeposit,
        DepositAccounting config checks fork (validatorKeys state)
          ((read.zipIdx.filter fun x => !postponed (read.take x.2) x.1).map (rekeyed ·.1))
          (validatorKeys after) (credited.map rekeyed) (lost.map rekeyed) ∧
        -- With one balance per validator, the credits give the increase in balances.
        (BalancesMatch state →
          balanceSum after = balanceSum state + pendingAmount credited ∧
          -- The losses give the decrease in the sum of balances and queued amounts.
          balanceSum after + pendingAmount queue' + pendingAmount lost =
            balanceSum state + pendingAmount queue) := by
  intro key rekeyed waits postponed queue queue'
  simp only [queue, queue']
  have same : postponed = Post config state := rfl
  rw [same]
  obtain ⟨nextEpoch, _, _, _, pass, added, -, -, -, passed, vals, bals, queue, -⟩ :=
    processPendingDeposits_pass computed
  have next : nextEpoch.toNat = (getCurrentEpoch state).toNat + 1 :=
    (addChecked_ok_iff.mp (mapError_ok_iff.mp added)).2
  obtain ⟨read, split, pushed, applies⟩ := pass_ledger next [] inv_start passed
  obtain ⟨credited, lost, account, sum⟩ := foldlM_rekeyed applies
  have keysAfter : validatorKeys after = validatorKeys pass.1.state := by simp [validatorKeys, vals]
  have sumAfter : balanceSum after = balanceSum pass.1.state := by simp [balanceSum, bals]
  have moved := sel_eq (Post config state) read []
  have kept := sel_eq (fun b d => !Post config state b d) read []
  simp only [List.nil_append] at moved kept
  have queueAfter : (after.pendingDeposits electra).data.toList = pass.1.rest ++
      sel (Post config state) [] read := by
    rw [queue, Array.toList_append, pushed]
    simp
  refine ⟨read, pass.1.rest, split, by rw [queueAfter, moved], credited, lost, ?_, fun holds => ?_⟩
  · rw [keysAfter]
    have e : (read.zipIdx.filter fun x => !Post config state (read.take x.2) x.1).map
        (fun x => rekeyed x.1) =
        (sel (fun b d => !Post config state b d) [] read).map (rekey fork) := by
      rw [← kept, List.map_map]
      rfl
    rw [e]
    exact account
  have raised := sum holds
  refine ⟨sumAfter.trans raised, ?_⟩
  have split' := ((account.perm).map (·.amount.toNat)).sum_nat
  simp only [List.map_append, List.map_map, Function.comp_def] at split'
  have amounts := ((sel_perm (Post config state) read []).map (·.amount.toNat)).sum_nat
  have q0 := congrArg pendingAmount split
  rw [sumAfter, queueAfter]
  simp only [pendingAmount, List.map_append, List.sum_append_nat] at amounts split' raised q0 ⊢
  omega

/-- Raw-key accounting fails from PQ when an unregistered key maps to a registered derived key. -/
theorem not_depositAccounting_rawKey_of_derivedKey {preset : Preset} {fork : Fork}
    {config : Config} {checks : SignatureChecks} {state after : BeaconState preset fork}
    {deposit : PendingDeposit}
    -- The raw key is absent from the registry.
    (raw : deposit.pubkey ∉ validatorKeys state)
    -- Its derived registry key is already present.
    (derived : depositRegistryKey fork deposit.pubkey ∈ validatorKeys state)
    -- The deposit carries positive ether.
    (positive : 0 < deposit.amount.toNat)
    -- Balances match validators.
    (matched : BalancesMatch state)
    -- Applying the deposit alone succeeds.
    (computed : [deposit].foldlM (applyPendingDeposit config checks) state = .ok after) :
    -- No raw-key accounting witness can match the resulting balance sum.
    ¬∃ credited lost, DepositAccounting config checks fork (validatorKeys state) [deposit]
      (validatorKeys after) credited lost ∧
      (BalancesMatch state → balanceSum after = balanceSum state + pendingAmount credited) := by
  rintro ⟨credited, lost, account, sum⟩
  rw [List.foldlM_cons, bind_ok_iff] at computed
  obtain ⟨middle, first, last⟩ := computed
  cases last
  obtain ⟨position, found⟩ : ∃ position, state.validators.data.findIdx?
      (·.pubkey == depositRegistryKey fork deposit.pubkey) = some position := by
    cases h : state.validators.data.findIdx? (·.pubkey == depositRegistryKey fork deposit.pubkey)
    · simp only [Array.findIdx?_eq_none_iff, beq_eq_false_iff_ne] at h
      exact absurd derived (by simpa [validatorKeys, List.mem_map] using h)
    · exact ⟨_, rfl⟩
  obtain ⟨regs, raised⟩ := applyPendingDeposit_known_registry found first
  have keys : validatorKeys after = validatorKeys state := by simp [validatorKeys, regs]
  rw [keys] at account
  cases account with
  | topUp known _ => exact raw known
  | create _ _ _ tail =>
    have := congrArg List.length (acct_nil tail).1
    simp at this
  | drop _ _ tail =>
    obtain ⟨-, rfl, -⟩ := acct_nil tail
    have := sum matched
    simp [pendingAmount] at this
    omega

end EthLib.Consensus
