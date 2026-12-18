module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import EthLib.Consensus.Proofs.Transition.EpochReads
public import EthLib.Consensus.Proofs.Transition.BranchLedger
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.RiseBeforeAltair
public import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.DepositCarry
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.Transition.Withdrawals
import Batteries.Data.UInt

/-!
# The rise of the effective balances over the end of an epoch

The effective balances of the validators active in the next epoch rise by at most a gain.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The rise of an effective balance over the end of an epoch -/

open ConsolidationQueueRise in
/-- Inside one epoch the queue keeps its old entries, and each new source exits after that epoch.

If the run ends at PQ or later, the unregistered withdrawal delay must be at least the minimum. -/
private theorem run_queueFrom {g x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (history : Run config checks g x) (genesis : Genesis (config := config) (checks := checks) g)
    -- The run stays in the epoch of `x`.
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    -- The withdrawability delay is at least 1.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : .pq ≤ y.fork → config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    -- Take a list `L` kept by the queue of `x`, with each other source exiting after its epoch.
    ∀ L, QueueFrom L (getCurrentEpoch x.state) x.state →
      -- The queue of `y` keeps `L` in the same way.
      QueueFrom L (getCurrentEpoch x.state) y.state := by
  revert delays
  refine Run.induction_of_same_epoch
    (fun w _ => (.pq ≤ w.fork → config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) →
      ∀ L, QueueFrom L (getCurrentEpoch x.state) x.state →
        QueueFrom L (getCurrentEpoch x.state) w.state)
    (fun _ _ h => h)
    (fun _ _ _ ok pre prior delays => ?_)
    (fun _ _ lastEq cachedOk _ prior delays => ?_) tail same
  · obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have step := riseStep_processBlock delay run.processedOk
    have le := currentEpoch_le_of_chainSteps pre.chainSteps
    intro L start electra
    -- An entry queued before the block keeps its source exit, which the invariant assigns.
    obtain ⟨old, new⟩ := prior delays L start electra
    obtain ⟨grows, added⟩ := step.2.2 electra
    refine ⟨fun c member => grows c (old c member), fun c member => ?_⟩
    rcases added c member with before | ⟨w, read, later, -⟩
    · rcases new c before with listed | ⟨w, read, later⟩
      · exact .inl listed
      · obtain ⟨v, found, -, -, assigned⟩ :=
          ((history.append pre).pendingConsolidation_invariant genesis electra delay delays).2
            c before
        rw [read, Option.some.injEq] at found
        subst found
        obtain ⟨w', read', kept⟩ := step.2.1.validators _ w read
        exact .inr ⟨w', read', by rw [kept.exitEpoch assigned]; exact later⟩
    · exact .inr ⟨w, read, UInt64.lt_of_le_of_lt le later⟩
  · subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior delays

/-! ### What the epoch keeps up to the update of the effective balances -/

private theorem pendingDeposits_validators {f : Fork} {s t : BeaconState preset f}
    {electra : .pectra ≤ f} (ok : processPendingDeposits config checks s electra = .ok t)
    (i : ℕ) (inside : i < s.validators.data.size) :
    t.validators.data[i]? = s.validators.data[i]? := by
  rw [Array.getElem?_eq_getElem inside]
  exact processPendingDeposits_getElem? ok i _ (Array.getElem?_eq_getElem inside)

/-- From Electra, the pending deposits run one pass with the churn available. -/
private theorem pendingDeposits_pass {f : Fork} {s t : BeaconState preset f}
    -- The fork is Electra or later.
    {electra : .pectra ≤ f}
    -- The pending deposits take `s` to `t`.
    (ok : processPendingDeposits config checks s electra = .ok t) :
    -- Some `churn`, `available`, `stop`, `pass`, `read`, `applied` and `moved` witness the step.
    ∃ (churn available : Gwei) (stop : PendingDeposit → Bool)
      (pass : PendingDepositsPass preset f) (read applied moved : List PendingDeposit),
      -- The deposit churn limit of `s` is `churn`.
      depositChurnLimitAtFork config s = .ok churn ∧
      -- The available churn is the balance left to consume in `s` plus `churn`.
      available.toNat = (s.depositBalanceToConsume electra).toNat + churn.toNat ∧
      -- One pass over the queue of `s`, for the next epoch, reads, applies and moves those lists.
      PassPendingDepositsFacts config checks stop (getCurrentEpoch s + 1) available s 0 0 #[]
        (s.pendingDeposits electra).data.toList pass read applied moved ∧
      -- The pass uses at most the available churn.
      pass.processed ≤ available ∧
      -- The balances of `t` are those that the pass leaves.
      t.balances = pass.state.balances := by
  obtain ⟨_, _, _, _, _, added, churned, avail, -, passed, -, balances, -⟩ :=
    processPendingDeposits_pass ok
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at added avail
  -- The next epoch that the pass reads is the current epoch plus one, with no overflow.
  obtain rfl := UInt64.toNat_inj.mp (added.2.trans (toNat_add_of_lt added.1).symm)
  obtain ⟨read, applied, moved, facts⟩ := passPendingDeposits_applied passed
  exact ⟨_, _, _, _, read, applied, moved, churned, avail.2, facts,
    passPendingDeposits_processed_le passed UInt64.zero_le, balances⟩

/-- The status that the pending deposits read of a key is that of its first validator.

The key is in the form of the registry. -/
private theorem depositTargetStatus_of_found {f : Fork} {s : BeaconState preset f} {next : Epoch}
    {pubkey : Cryptography.Bls.BLSPubkey} {i : ℕ} {status : Bool × Bool}
    (found : s.validators.data.findIdx? (·.pubkey == depositRegistryKey f pubkey) = some i)
    (ok : depositTargetStatus s next pubkey = .ok status) :
    ∃ v, s.validators.data[i]? = some v ∧
      status = (decide (v.exitEpoch < FAR_FUTURE_EPOCH), decide (v.withdrawableEpoch < next)) := by
  unfold depositTargetStatus at ok
  rw [found] at ok
  simp only [bind, Except.bind, liftArith, Except.mapError] at ok
  split at ok
  · cases ok
  rename_i index converted
  have conv : ofNatChecked i = .ok index := by
    split at converted
    · cases converted
    · rename_i v h
      cases converted
      exact h
  obtain ⟨_, same⟩ := ofNatChecked_ok_iff.mp conv
  split at ok
  · cases ok
  · rename_i v read
    cases ok
    exact ⟨v, same ▸ getValidator_eq_ok_iff.mp read, rfl⟩

/-- Applied deposits credit an old position only with deposits whose key first sits there. -/
private theorem appliedDeposits_balances {f : Fork} {s : BeaconState preset f} (early : f < .pq) :
    -- Deposits `A`, and two states `u` and `w` whose balances match the registry in `u`.
    ∀ (A : List PendingDeposit) (u w : BeaconState preset f), BalancesMatch u →
      -- The registry of `u` is at least as long as that of `s`.
      s.validators.data.size ≤ u.validators.data.size →
      -- It holds the validators of `s` at their positions.
      (∀ j < s.validators.data.size, u.validators.data[j]? = s.validators.data[j]?) →
      -- Applying the deposits `A` in order takes `u` to `w`.
      A.foldlM (applyPendingDeposit config checks) u = .ok w →
      -- Each old position gains at most the deposits whose key first sits there in `s`.
      ∀ i < s.validators.data.size, actualBalanceAt ⟨f, w⟩ i ≤ actualBalanceAt ⟨f, u⟩ i +
        pendingAmount (A.filter fun d =>
          s.validators.data.findIdx? (·.pubkey == d.pubkey) == some i)
  | [], u, w, _, _, _, ok, i, _ => by
    cases ok
    simp [pendingAmount]
  | d :: rest, u, w, matched, grows, same, ok, i, inside => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨u1, step, ok⟩ := ok
    have matched1 := (applyPendingDeposit_kept step).1 matched
    have one : (s.validators.data.size ≤ u1.validators.data.size ∧
        ∀ j < s.validators.data.size, u1.validators.data[j]? = s.validators.data[j]?) ∧
        actualBalanceAt ⟨f, u1⟩ i ≤ actualBalanceAt ⟨f, u⟩ i +
          (if (s.validators.data.findIdx? (·.pubkey == d.pubkey) == some i) = true then
            d.amount.toNat else 0) := by
      cases known : u.validators.data.findIdx? (·.pubkey == d.pubkey) with
      | some k =>
        obtain ⟨⟨balance, raised, before, after, value⟩, others⟩ :=
          applyPendingDeposit_known_balances early known step
        have validators : u1.validators = u.validators :=
          (applyPendingDeposit_known_registry
            (by rwa [depositRegistryKey_of_lt_pq early]) step).1
        refine ⟨⟨by rw [validators]; exact grows, fun j lt => by rw [validators]; exact same j lt⟩,
          ?_⟩
        by_cases here : k = i
        · subst here
          have first := Array.findIdx?_of_prefix inside same known
          simp only [first, beq_self_eq_true, ↓reduceIte]
          simp [actualBalanceAt, before, after, value]
        · have kept : actualBalanceAt ⟨f, u1⟩ i = actualBalanceAt ⟨f, u⟩ i := by
            simp [actualBalanceAt, others i (Ne.symm here)]
          omega
      | none =>
        unfold applyPendingDeposit at step
        rw [depositRegistryKey_of_lt_pq early] at step
        split at step
        · split at step
          · cases step
            exact ⟨⟨grows, same⟩, Nat.le_add_right _ _⟩
          simp only [bind_ok_iff] at step
          obtain ⟨_, _, step⟩ := step
          split at step
          · obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
            obtain ⟨validators, balances⟩ := addValidatorToRegistry_push step matched
            have small : i < u.balances.data.size := by
              have := matched; unfold BalancesMatch at this; omega
            refine ⟨⟨by rw [validators, Array.size_push]; omega, fun j lt => ?_⟩, ?_⟩
            · rw [validators, Array.getElem?_push]
              split
              · omega
              · exact same j lt
            · simp only [actualBalanceAt, balances, Array.getElem?_push, Nat.ne_of_lt small,
                ↓reduceIte]
              exact Nat.le_add_right _ _
          · cases step
            exact ⟨⟨grows, same⟩, Nat.le_add_right _ _⟩
        · rename_i position found
          rw [known] at found
          cases found
    have later := appliedDeposits_balances early rest u1 w matched1 one.1.1 one.1.2 ok i inside
    have two := one.2
    simp only [List.filter_cons]
    split
    · rename_i hit
      simp only [hit, ↓reduceIte] at two
      simp only [pendingAmount, List.map_cons, List.sum_cons] at later ⊢
      omega
    · rename_i miss
      simp only [miss, Bool.false_eq_true, ↓reduceIte] at two
      omega

/-- Pending amounts grow with the filter. -/
private theorem pendingAmount_filter_le (l : List PendingDeposit) {p q : PendingDeposit → Bool}
    (le : ∀ d ∈ l, p d = true → q d = true) :
    pendingAmount (l.filter p) ≤ pendingAmount (l.filter q) := by
  -- The deposits that pass `p` are those of the `q` deposits that pass `p`.
  have kept : l.filter p = (l.filter q).filter p := by
    rw [List.filter_filter]
    exact List.filter_congr fun d member => by cases hp : p d <;> simp [hp, le d member]
  unfold pendingAmount
  rw [kept]
  exact Base.sum_map_filter_le

/-- From Electra, the pending deposits credit at most the limit of validators per epoch. -/
private theorem rise_pendingDeposits {f : Fork} {s t : BeaconState preset f}
    -- The fork is Electra or later.
    {electra : .pectra ≤ f} (early : f < .pq)
    -- The pending deposits take `s` to `t`.
    (ok : processPendingDeposits config checks s electra = .ok t)
    -- The registry and the balances of `s` have one entry for each validator.
    (matched : BalancesMatch s) :
    -- Some credit for each position, and a set of credited positions.
    ∃ (credit : ℕ → ℕ) (keys : Finset ℕ),
      -- At most the limit of pending deposits per epoch are credited.
      keys.card ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧ (∀ i ∉ keys, credit i = 0) ∧
      -- Each position of `s` gains at most its credit.
      (∀ i < s.validators.data.size,
        actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i + credit i) ∧
      -- For each set `U` of positions, with `churn` the deposit churn limit of `s`, the rest holds.
      ∀ (U : Finset ℕ) (churn : Gwei), depositChurnLimitAtFork config s = .ok churn →
        -- Each validator of `U` has a withdrawable epoch at or after the next epoch.
        (∀ i ∈ U, ∃ v, s.validators.data[i]? = some v ∧
          ¬ v.withdrawableEpoch < getCurrentEpoch s + 1) →
        -- The credits of `U` are at most the balance left to consume plus `churn`.
        ∑ i ∈ U, credit i ≤ (s.depositBalanceToConsume electra).toNat + churn.toNat := by
  obtain ⟨churn, available, stop, pass, read, applied, moved, churned, avail, facts, within,
    balances⟩ := pendingDeposits_pass ok
  let tgt (d : PendingDeposit) := s.validators.data.findIdx? (·.pubkey == d.pubkey)
  refine ⟨fun i => pendingAmount (applied.filter fun d => tgt d == some i),
    (applied.filterMap tgt).toFinset, ?_, ?_, ?_, ?_⟩
  · refine (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans
      (facts.appliedSublist.length_le.trans ?_))
    have := facts.bounded
    omega
  · intro i absent
    show pendingAmount _ = 0
    have empty : (applied.filter fun d => tgt d == some i) = [] := by
      rw [List.filter_eq_nil_iff]
      intro d member hit
      apply absent
      rw [List.mem_toFinset, List.mem_filterMap]
      exact ⟨d, member, by simpa using hit⟩
    rw [empty]
    rfl
  · intro i inside
    have bound := appliedDeposits_balances early applied s pass.state matched (Nat.le_refl _)
      (fun _ _ => rfl) facts.applies i inside
    simpa only [actualBalanceAt, balances] using bound
  · intro U churn' churnedOk hU
    rw [churnedOk] at churned
    cases churned
    -- The credits to the validators of `U` come from the deposits whose key first sits in `U`.
    let inU (d : PendingDeposit) : Bool := match tgt d with
      | some i => decide (i ∈ U)
      | none => false
    have split (A : List PendingDeposit) :
        ∑ i ∈ U, pendingAmount (A.filter fun d => tgt d == some i) =
          pendingAmount (A.filter inU) := by
      induction A with
      | nil => simp [pendingAmount]
      | cons d rest ih =>
        have each : ∀ i, pendingAmount ((d :: rest).filter fun d => tgt d == some i) =
            (if tgt d = some i then d.amount.toNat else 0) +
              pendingAmount (rest.filter fun d => tgt d == some i) := by
          intro i
          simp only [List.filter_cons]
          split
          · rename_i hit
            simp only [beq_iff_eq] at hit
            simp [hit, pendingAmount]
          · rename_i miss
            simp only [beq_iff_eq] at miss
            simp [miss]
        rw [Finset.sum_congr rfl (fun i _ => each i), Finset.sum_add_distrib, ih]
        simp only [List.filter_cons]
        cases hd : tgt d with
        | none => simp [inU, hd]
        | some j =>
          simp only [Option.some.injEq, Finset.sum_ite_eq, inU, hd]
          by_cases member : j ∈ U
          · simp [member, pendingAmount]
          · simp [member]
    show ∑ i ∈ U, pendingAmount (applied.filter fun d => tgt d == some i) ≤ _
    rw [split, facts.appliedFilter early, List.filter_filter]
    have le := pendingAmount_filter_le read (q := fun deposit =>
        (depositTargetStatus s (getCurrentEpoch s + 1) deposit.pubkey).toOption ==
          some (false, false))
      (p := fun d => inU d && ((depositTargetStatus s (getCurrentEpoch s + 1) d.pubkey).toOption !=
          some (true, false))) (by
        intro d member both
        simp only [Bool.and_eq_true] at both
        obtain ⟨inside, applies⟩ := both
        obtain ⟨status, statusOk⟩ := facts.statusOk d member
        cases hd : tgt d with
        | none => simp [inU, hd] at inside
        | some j =>
          simp only [inU, hd, decide_eq_true_eq] at inside
          obtain ⟨v, read, rfl⟩ := depositTargetStatus_of_found
            (by rw [depositRegistryKey_of_lt_pq early]; exact hd) statusOk
          obtain ⟨v', read', notWithdrawn⟩ := hU j inside
          rw [read, Option.some.injEq] at read'
          subst v'
          simp only [statusOk, Except.toOption, bne_iff_ne, ne_eq] at applies
          simp only [statusOk, Except.toOption, beq_iff_eq]
          simp only [notWithdrawn, decide_false] at applies ⊢
          cases h : decide (v.exitEpoch < FAR_FUTURE_EPOCH)
          · rfl
          · rw [h] at applies
            exact absurd rfl applies)
    have used := facts.used early
    have availLe := UInt64.le_iff_toNat_le.mp within
    simp only [UInt64.toNat_zero, Nat.zero_add] at used
    omega

/-- A consolidation moves at most the effective balance of a due source that is not slashed. -/
private def consolidationGain {f : Fork} (s : BeaconState preset f) (next : Epoch)
    (c : PendingConsolidation) : ℕ :=
  match s.validators.data[c.sourceIndex.toNat]? with
  | some w => if w.slashed = false ∧ w.withdrawableEpoch ≤ next then w.effectiveBalance.toNat
    else 0
  | none => 0

/-- A pass of the consolidations keeps the registry and credits each target at most its gains. -/
private theorem passConsolidations_gain {f : Fork} {next : Epoch} :
    ∀ {list : List PendingConsolidation} {s : BeaconState preset f} {result},
      passPendingConsolidations next s list = .ok result →
      result.1.validators = s.validators ∧
      ∀ i, actualBalanceAt ⟨f, result.1⟩ i ≤ actualBalanceAt ⟨f, s⟩ i +
        (list.map fun c => if c.targetIndex.toNat = i then consolidationGain s next c else 0).sum
  | [], _, _, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨rfl, fun _ => Nat.le_add_right _ _⟩
  | consolidation :: rest, s, result, computed => by
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i source sourceOk
    have sourceRead := getValidator_eq_ok_iff.mp (liftAccessor_ok.mp sourceOk)
    split at computed
    · split at computed
      · cases computed
      rename_i recur
      cases computed
      obtain ⟨same, bound⟩ := passConsolidations_gain recur
      refine ⟨same, fun i => (bound i).trans ?_⟩
      simp only [List.map_cons, List.sum_cons]
      omega
    split at computed
    · cases computed
      exact ⟨rfl, fun _ => Nat.le_add_right _ _⟩
    rename_i notSlashed waiting
    split at computed
    · cases computed
    split at computed
    · cases computed
    rename_i loweredState loweredOk
    split at computed
    · cases computed
    rename_i raisedState raisedOk
    split at computed
    · cases computed
    rename_i recur
    cases computed
    have lowered := liftAccessor_ok.mp loweredOk
    have raised := liftAccessor_ok.mp raisedOk
    have validators : raisedState.validators = s.validators :=
      (increaseBalance_validators raised).trans (decreaseBalance_validators lowered)
    obtain ⟨same, bound⟩ := passConsolidations_gain recur
    have gains : ∀ c, consolidationGain raisedState next c = consolidationGain s next c := by
      intro c
      simp only [consolidationGain, validators]
    simp only [gains] at bound
    refine ⟨same.trans validators, fun i => ?_⟩
    have down := actualBalanceAt_decreaseBalance lowered i
    have up := actualBalanceAt_increaseBalance raised i
    have head : (if consolidation.targetIndex.toNat = i then
        consolidationGain s next consolidation else 0) =
        if consolidation.targetIndex.toNat = i then source.effectiveBalance.toNat else 0 := by
      have clear : source.slashed = false := by simpa using notSlashed
      have due : source.withdrawableEpoch ≤ next := UInt64.not_lt.mp waiting
      simp [consolidationGain, sourceRead, clear, due]
    have moved := UInt64.toNat_min ‹Gwei› source.effectiveBalance
    have movedLe : (min ‹Gwei› source.effectiveBalance).toNat ≤ source.effectiveBalance.toNat := by
      rw [moved]; exact Nat.min_le_right _ _
    have later := bound i
    simp only [List.map_cons, List.sum_cons, head]
    split at up <;> split <;> omega

/-- The slashings of an epoch never raise a balance. -/
private theorem slashings_lower {f : Fork} {s t : BeaconState preset f}
    (ok : processSlashings s = .ok t) (i : ℕ) :
    actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i := by
  rcases later : t.balances.data[i]? with _ | balance
  · simp [actualBalanceAt, later]
  · obtain ⟨earlier, found, le⟩ := balanceNotRaised_processSlashings ok i balance later
    simpa [actualBalanceAt, later, found] using UInt64.le_iff_toNat_le.mp le

/-! ### The end of an epoch -/

/-- The update of one effective balance changes only the validator at its position. -/
private theorem updateEffectiveBalance_read {f : Fork} {s t : BeaconState preset f} {j : ℕ}
    -- The update of the effective balance at position `j` takes `s` to `t`.
    (ok : updateEffectiveBalance s j = .ok t) :
    -- It keeps every balance.
    t.balances = s.balances ∧ ∃ validator balance next,
      -- The registry holds `validator` at `j`.
      s.validators.data[j]? = some validator ∧
      -- The balance at `j` is `balance`.
      s.balances.data[j]? = some balance ∧
      -- The new effective balance from that balance, its cap and the old value is `next`.
      updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset f validator) balance
        validator.effectiveBalance = .ok next ∧
      -- The registry of `t` holds `validator` with `next` at `j`, keeping its other fields.
      ∀ i, t.validators.data[i]? =
        if i = j then some { validator with effectiveBalance := next }
        -- It holds the validators of `s` at the other positions.
        else s.validators.data[i]? := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨validator, found, balance, read, next, updated, set⟩ := ok
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, validator, balance, next, getValidatorAt_eq_ok_iff.mp found,
    getBalanceAt_eq_ok_iff.mp read, updated, fun i => ?_⟩
  by_cases same : i = j
  · subst i
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  · simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, Ne.symm same, same]

/-- A validator with only its effective balance cleared, to compare the other fields. -/
private def withoutEffective (v : Validator) : Validator := { v with effectiveBalance := 0 }

/-- The update of the effective balances keeps every other field of each validator. -/
private theorem effectiveUpdates_others {f : Fork} {s t : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates s = .ok t) (i : ℕ) :
    (t.validators.data[i]?).map withoutEffective =
      (s.validators.data[i]?).map withoutEffective := by
  refine processEffectiveBalanceUpdates_induction
    (fun w : BeaconState preset f =>
      (w.validators.data[i]?).map withoutEffective = (s.validators.data[i]?).map withoutEffective)
    (fun a j b prior step => ?_) rfl ok
  obtain ⟨-, validator, -, next, found, -, -, reads⟩ := updateEffectiveBalance_read step
  rw [reads i]
  split
  · rename_i here
    subst here
    rw [← prior, found]
    rfl
  · exact prior

private theorem rise_update {f : Fork} {s t : BeaconState preset f}
    (ok : processEffectiveBalanceUpdates s = .ok t) {i : ℕ} {v : Validator}
    (found : s.validators.data[i]? = some v) :
    effectiveAt ⟨f, t⟩ i ≤ v.effectiveBalance.toNat ∨
      (v.effectiveBalance.toNat + preset.upwardBand < actualBalanceAt ⟨f, s⟩ i ∧
        effectiveAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i ∧
        effectiveAt ⟨f, t⟩ i ≤ (maxEffectiveBalanceAtFork preset f v).toNat) := by
  obtain ⟨balance, balanceRead⟩ := processEffectiveBalanceUpdates_owned ok found
  obtain ⟨next, read, updated⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq ok found balanceRead
  have balanceValue : balance.toNat = actualBalanceAt ⟨f, s⟩ i := by
    simp [actualBalanceAt, balanceRead]
  have eff : effectiveAt ⟨f, t⟩ i = next.toNat := by
    simp [effectiveAt, read]
  rw [eff, ← balanceValue]
  rcases updatedEffectiveBalance_split updated with ⟨rfl, -, -⟩ | ⟨rfl, crossed⟩
  · exact .inl (Nat.le_refl _)
  · have value : (min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
        (maxEffectiveBalanceAtFork preset f v)).toNat =
        min (balance.toNat - balance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
          (maxEffectiveBalanceAtFork preset f v).toNat := by
      rw [UInt64.toNat_min, Base.Uint64.toNat_sub_mod]
    rw [value]
    have := Nat.mod_le balance.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    have low := Nat.min_le_left (balance.toNat - balance.toNat %
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat) (maxEffectiveBalanceAtFork preset f v).toNat
    rcases crossed with down | up
    · exact .inl (by omega)
    · exact .inr ⟨up, by omega, Nat.min_le_right _ _⟩

/-- The pending balances keep every existing validator. -/
private theorem pendingBalances_validators {f : Fork} {s t : BeaconState preset f}
    (ok : processPendingBalances config checks s = .ok t) (i : ℕ)
    (inside : i < s.validators.data.size) :
    t.validators.data[i]? = s.validators.data[i]? := by
  unfold processPendingBalances at ok
  split at ok
  · obtain ⟨deposited, depositedOk, consolidatedOk⟩ := bind_ok_iff.mp ok
    rw [(processPendingConsolidations_kept consolidatedOk).1]
    exact pendingDeposits_validators depositedOk i inside
  · cases ok; rfl

/-- Two registries that agree on a position, up to its effective balance, agree on its activity. -/
private theorem isActiveAt_eq_of_others {f g : Fork} {a : BeaconState preset f}
    {b : BeaconState preset g} {i : ℕ} (epoch : Epoch)
    (same : (b.validators.data[i]?).map withoutEffective =
      (a.validators.data[i]?).map withoutEffective) :
    isActiveAt b epoch i = isActiveAt a epoch i := by
  unfold isActiveAt
  cases hb : b.validators.data[i]? <;> cases ha : a.validators.data[i]? <;>
    simp only [hb, ha, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at same ⊢
  rename_i w v
  have activation := congrArg Validator.activationEpoch same
  have exit := congrArg Validator.exitEpoch same
  simp only [withoutEffective] at activation exit
  simp only [Option.getD_some, isActiveValidator, activation, exit]

/-- The steps of an epoch transition up to the pending balances, and what they keep. -/
private theorem rise_epoch {f : Fork} {c t : BeaconState preset f}
    -- The epoch transition takes `c` to `t`.
    (ok : processEpoch config checks c = .ok t) :
    -- Some states witness the stages of the transition.
    ∃ justified scored rewarded reset before after : BeaconState preset f,
      -- Justification and finalization take `c` to `justified`.
      processJustificationAndFinalization config c = .ok justified ∧
      -- From Altair, the inactivity update takes `justified` to `scored`.
      (∀ altair : .altair ≤ f, processInactivityUpdates config justified altair = .ok scored) ∧
      -- Before Altair the inactivity stage keeps the state.
      (f < .altair → scored = justified) ∧
      -- The rewards read the state after the inactivity update, which follows justification.
      processRewardsAndPenalties config scored = .ok rewarded ∧
      -- The registry updates, the slashings and the reset after the rewards only lower balances.
      (∀ i, actualBalanceAt ⟨f, reset⟩ i ≤ actualBalanceAt ⟨f, rewarded⟩ i) ∧
      -- The pending balances take `reset` to `before`.
      processPendingBalances config checks reset = .ok before ∧
      -- From Gloas the builder payments take `before` to `paid`; before Gloas, `paid` is `before`.
      (∃ paid, EpochStage.Edge config checks .payments before paid ∧
        processEffectiveBalanceUpdates paid = .ok after) ∧ t.validators = after.validators ∧
      -- They do not shrink the registry.
      reset.slot = c.slot ∧ c.validators.data.size ≤ reset.validators.data.size ∧
      -- They keep activity in each epoch up to the fixed epoch of `c`.
      (∀ epoch ≤ activityFixedEpoch c, ∀ i, isActiveAt reset epoch i = isActiveAt c epoch i) ∧
      EffectiveKept c reset ∧ RegistryLifecycle c reset ∧
      -- Once an exit is set, a withdrawable epoch only rises, and moves only once slashed.
      WithdrawableKept c reset ∧
      -- The total active balance reads without error after the steps, since the slashings read it.
      (∃ total, getTotalActiveBalance reset = .ok total) ∧
      -- A validator slashed in `c` stays slashed.
      (∀ (i : ℕ) (v w : Validator), c.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.slashed = true → w.slashed = true) ∧
      -- Each validator of `c` keeps its withdrawal credentials.
      (∀ (i : ℕ) (v : Validator), c.validators.data[i]? = some v → ∃ w,
        reset.validators.data[i]? = some w ∧
          w.withdrawalCredentials = v.withdrawalCredentials) ∧
      -- If each validator of `c` becomes withdrawable no earlier than it exits, so does `reset`.
      (ExitsOrdered c → ExitsOrdered reset) ∧ (BalancesMatch c → BalancesMatch reset) ∧
      -- The invariant of the pending consolidations passes from `c` to `reset`.
      (PendingConsolidationInvariant config c → PendingConsolidationInvariant config reset) ∧
      -- The steps keep the queue of pending consolidations.
      reset.pendingConsolidations = c.pendingConsolidations ∧
      -- The steps keep the deposit balance left to consume.
      reset.depositBalanceToConsume = c.depositBalanceToConsume := by
  obtain ⟨run⟩ := (processEpoch_trace ok).through_payments
  match run with
  | { justified, justifiedOk := jA, scored, scoredOk := sA, rewarded, rewardedOk := rA,
      registered, registeredOk := gA, slashed, slashedOk := lA, reset, resetOk := eA, deposited,
      depositedOk := dA, consolidated := before, consolidatedOk := cA, paid, paidOk := pA,
      settled := ready, settledOk := between, updated := after, updatedOk := uA,
      laterOk := rest, .. } => ?_
  -- The update of the effective balances follows the payments, as the statement says.
  change EpochTrace _ [] _ _ at between
  cases between
  have jE := EpochStage.action_cases.mp jA
  have sE := EpochStage.action_cases.mp sA
  have rE := EpochStage.action_cases.mp rA
  have gE := EpochStage.action_cases.mp gA
  have lE := EpochStage.action_cases.mp lA
  have eE := EpochStage.action_cases.mp eA
  have dE := EpochStage.action_cases.mp dA
  have cE := EpochStage.action_cases.mp cA
  have pE := EpochStage.action_cases.mp pA
  have uE := EpochStage.action_cases.mp uA
  have jOk : processJustificationAndFinalization config c = .ok justified := jE
  have sOk :
      ∀ altair : .altair ≤ f, processInactivityUpdates config justified altair = .ok scored :=
    fun altair => by simpa only [EpochStage.Edge, altair, ↓reduceDIte] using sE
  have sEarly : f < .altair → scored = justified := by
    intro early
    have notAltair : ¬ .altair ≤ f := Nat.not_le_of_lt early
    have same := sE
    simp only [EpochStage.Edge, notAltair, ↓reduceDIte] at same
    exact same.symm
  have rOk : processRewardsAndPenalties config scored = .ok rewarded := rE
  have gOk : processRegistryUpdates config rewarded = .ok registered := gE
  have lOk : processSlashings registered = .ok slashed := lE
  -- The effective-balance update takes `paid` to `after`.
  have uOk : processEffectiveBalanceUpdates paid = .ok after := uE
  have paidV : paid.validators = before.validators := pE.validators_eq ⟨nofun, nofun, nofun⟩
  -- The steps after the update keep the registry.
  have last : t.validators = after.validators := (EpochTrace.records (by decide) rest).1
  -- The pending balances.
  have pendingOk : processPendingBalances config checks reset = .ok before := by
    unfold processPendingBalances
    by_cases electra : .pectra ≤ f
    · simp only [electra, ↓reduceDIte]
      have dOk : processPendingDeposits config checks reset electra = .ok deposited := by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using dE
      have cOk : processPendingConsolidations deposited electra = .ok before := by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using cE
      exact bind_ok_iff.mpr ⟨_, dOk, cOk⟩
    · simp only [electra, ↓reduceDIte]
      have one : reset = deposited := by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using dE
      have two : deposited = before := by
        simpa only [EpochStage.Edge, electra, ↓reduceDIte] using cE
      rw [one, two]
      rfl
  -- What each step before the pending balances keeps.
  have jRec := jE.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have sRec := sE.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have eRec := eE.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have rSame := rE.validators_eq ⟨nofun, nofun, nofun⟩
  have lSame := lE.validators_eq ⟨nofun, nofun, nofun⟩
  have laws := mutatorEpochFrameLaws.toEpochStepLaws (preset := preset) (fork := f)
  have frame : MutatorFrame justified reset :=
    (laws.epochEdge (stage := .inactivity) ⟨nofun, nofun, nofun, nofun⟩ sA).trans <|
    (laws.epochEdge (stage := .rewards) ⟨nofun, nofun, nofun, nofun⟩ rA).trans <|
    (laws.epochEdge (stage := .registry) ⟨nofun, nofun, nofun, nofun⟩ gA).trans <|
    (laws.epochEdge (stage := .slashings) ⟨nofun, nofun, nofun, nofun⟩ lA).trans
      (laws.epochEdge (stage := .eth1Reset) ⟨nofun, nofun, nofun, nofun⟩ eA)
  have growsG : rewarded.validators.data.size ≤ registered.validators.data.size :=
    (frame_processRegistryUpdates gOk).registryGrows
  have sizeR : registered.validators.data.size = reset.validators.data.size := by
    rw [eRec.1, lSame]
  have rewardedV : rewarded.validators = c.validators := by
    rw [rSame, sRec.1, jRec.1]
  have growsReset : c.validators.data.size ≤ reset.validators.data.size := by
    rw [← sizeR, ← rewardedV]; exact growsG
  -- They keep the effective balance of each validator of `c`.
  have keptReset : EffectiveKept c reset :=
    EffectiveKept.trans (effectiveKept_data (by rw [rewardedV]))
      (EffectiveKept.trans (effectiveKept_registry gOk)
        (effectiveKept_data (by rw [eRec.1, lSame])) growsG) (by rw [rewardedV])
  -- The registry does not shrink, and each validator of `c` keeps its assigned epochs.
  have lifeReset : RegistryLifecycle c reset :=
    (RegistryLifecycle.of_data (by rw [rewardedV])).trans
      ((registryLifecycle_processRegistryUpdates gOk).trans
        (RegistryLifecycle.of_data (by rw [eRec.1, lSame])))
  -- A's registry lemma, read across the steps around it, which keep the registry.
  have wdReset : WithdrawableKept c reset := fun i v w found read =>
    withdrawableKept_processRegistryUpdates gOk i v w (by rw [rewardedV]; exact found)
      (by rw [eRec.1, lSame] at read; exact read)
  have slashedReset : ∀ (i : ℕ) (v w : Validator), c.validators.data[i]? = some v →
      reset.validators.data[i]? = some w → v.slashed = true → w.slashed = true :=
    fun i v w found read flag => frame.slashed i v w (by rw [jRec.1]; exact found) read flag
  -- The registry frame keeps the credentials; the other steps keep the registry.
  have credReset : ∀ (i : ℕ) (v : Validator), c.validators.data[i]? = some v → ∃ w,
      reset.validators.data[i]? = some w ∧ w.withdrawalCredentials = v.withdrawalCredentials := by
    intro i v found
    obtain ⟨w, read, same⟩ :=
      (processRegistryUpdates_kept gOk).1 i v (by rw [rewardedV]; exact found)
    exact ⟨w, by rw [eRec.1, lSame]; exact read, same.2.2.1⟩
  -- Activity at the reset reads the registry after the epoch, which keeps it.
  have activeReset : ∀ epoch ≤ activityFixedEpoch c, ∀ i,
      isActiveAt reset epoch i = isActiveAt c epoch i := by
    intro epoch le i
    by_cases inside : i < reset.validators.data.size
    · have others : (t.validators.data[i]?).map withoutEffective =
          (reset.validators.data[i]?).map withoutEffective := by
        rw [last, effectiveUpdates_others uOk i, paidV]
        by_cases electra : .pectra ≤ f
        · have dOk : processPendingDeposits config checks reset electra = .ok deposited := by
            simpa only [EpochStage.Edge, electra, ↓reduceDIte] using dE
          have cOk : processPendingConsolidations deposited electra = .ok before := by
            simpa only [EpochStage.Edge, electra, ↓reduceDIte] using cE
          rw [(processPendingConsolidations_kept cOk).1, pendingDeposits_validators dOk i inside]
        · have one : reset = deposited := by
            simpa only [EpochStage.Edge, electra, ↓reduceDIte] using dE
          have two : deposited = before := by
            simpa only [EpochStage.Edge, electra, ↓reduceDIte] using cE
          rw [one, two]
      rw [← isActiveAt_eq_of_others epoch others]
      exact activeKept_processEpoch ok epoch le i
    · have absent : reset.validators.data[i]? = Option.none := Array.getElem?_eq_none (by omega)
      have absent' : c.validators.data[i]? = Option.none := Array.getElem?_eq_none (by omega)
      simp only [isActiveAt, absent, absent', Option.map_none]
  -- The slashings read the total active balance, which the reset reads the same.
  have totalReset : ∃ total, getTotalActiveBalance reset = .ok total := by
    have slotSame : reset.slot = registered.slot :=
      ((laws.epochEdge (stage := .slashings) ⟨nofun, nofun, nofun, nofun⟩ lA).trans
        (laws.epochEdge (stage := .eth1Reset) ⟨nofun, nofun, nofun, nofun⟩ eA)).slot
    have same : getTotalActiveBalance reset = getTotalActiveBalance registered := by
      unfold getTotalActiveBalance getActiveValidatorIndicesChecked getTotalBalance
      rw [show getCurrentEpoch reset = getCurrentEpoch registered by
        simp only [getCurrentEpoch, slotSame]]
      simp only [eRec.1, lSame]
    rw [same]
    unfold processSlashings at lOk
    cases h : getTotalActiveBalance registered with
    | error err => simp [h, bind, Except.bind, liftAccessor, Except.mapError] at lOk
    | ok total => exact ⟨total, rfl⟩
  refine ⟨justified, scored, rewarded, reset, before, after, jOk, sOk, sEarly, rOk, fun i => ?_,
    pendingOk, ⟨paid, pE, uOk⟩, last, ?_, growsReset, activeReset, keptReset, lifeReset, wdReset,
    totalReset, slashedReset,
    credReset, fun h => ?_,
    fun h => ?_, fun h => ?_, ?_, ?_⟩
  · have one : actualBalanceAt ⟨f, reset⟩ i = actualBalanceAt ⟨f, slashed⟩ i := by
      simp only [actualBalanceAt, eRec.2.1]
    have two := slashings_lower lOk i
    have three : actualBalanceAt ⟨f, registered⟩ i = actualBalanceAt ⟨f, rewarded⟩ i := by
      simp only [actualBalanceAt, processRegistryUpdates_balances gOk]
    omega
  · rw [frame.slot, jRec.2.2.2.2]
  · apply frame.exitsOrdered
    unfold ExitsOrdered at h ⊢
    rw [jRec.1]
    exact h
  · apply frame.balancesMatch
    unfold BalancesMatch at h ⊢
    rw [jRec.1, jRec.2.1]
    exact h
  · exact eE.pendingConsolidationInvariant <| lE.pendingConsolidationInvariant <|
      gE.pendingConsolidationInvariant <| rE.pendingConsolidationInvariant <|
      sE.pendingConsolidationInvariant <| jE.pendingConsolidationInvariant h
  · rw [eE.samePendingQueue nofun, lE.samePendingQueue nofun, gE.samePendingQueue nofun,
      rE.samePendingQueue nofun, sE.samePendingQueue nofun, jE.samePendingQueue nofun]
  · rw [eE.depositCarry nofun, lE.depositCarry nofun, gE.depositCarry nofun,
      rE.depositCarry nofun, sE.depositCarry nofun, jE.depositCarry nofun]

/-- The slot that ends an epoch, read from its last state. -/
private theorem rise_edge {z z' : ForkedBeaconState preset}
    -- One slot, with the upgrades due at the slot it reaches, takes `z` to `z'`.
    (ok : advanceSlotAcross config checks z = .ok z')
    -- The epoch of `z'` is the epoch after that of `z`.
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1) :
    -- Some states witness the stages of the slot.
    ∃ cached justified scored rewarded reset before : BeaconState preset z.fork,
      -- The processing of the slot takes the state of `z` to `cached`.
      processSlot z.state = .ok cached ∧
      -- Justification and finalization take `cached` to `justified`.
      processJustificationAndFinalization config cached = .ok justified ∧
      -- From Altair, the inactivity update takes `justified` to `scored`.
      (∀ altair : .altair ≤ z.fork,
        processInactivityUpdates config justified altair = .ok scored) ∧
      -- Before Altair the inactivity stage keeps the state.
      (z.fork < .altair → scored = justified) ∧
      -- The rewards read the state after the inactivity update, which follows justification.
      processRewardsAndPenalties config scored = .ok rewarded ∧
      -- The steps after the rewards up to the pending balances only lower balances.
      (∀ i, actualBalanceAt ⟨z.fork, reset⟩ i ≤ actualBalanceAt ⟨z.fork, rewarded⟩ i) ∧
      -- The pending balances take `reset` to `before`.
      processPendingBalances config checks reset = .ok before ∧
      -- The state `reset` keeps the slot of `z`.
      reset.slot = z.state.slot ∧
      -- The registry of `reset` is at least as long as that of `z`.
      z.state.validators.data.size ≤ reset.validators.data.size ∧
      -- The state `reset` keeps activity in each epoch up to the fixed epoch of `z`.
      (∀ epoch ≤ activityFixedEpoch z.state, ∀ i,
        isActiveAt reset epoch i = isActiveAt z.state epoch i) ∧
      -- Each validator of `z` keeps its effective balance in `reset`.
      EffectiveKept z.state reset ∧
      -- The registry does not shrink, and each validator of `z` keeps its assigned epochs.
      RegistryLifecycle z.state reset ∧
      -- Once an exit is set, a withdrawable epoch only rises, and moves only once slashed.
      WithdrawableKept z.state reset ∧
      -- The total active balance of `reset` reads without error.
      (∃ total, getTotalActiveBalance reset = .ok total) ∧
      -- A validator slashed in `z` stays slashed.
      (∀ (i : ℕ) (v w : Validator), z.state.validators.data[i]? = some v →
        reset.validators.data[i]? = some w → v.slashed = true → w.slashed = true) ∧
      -- If each validator of `z` becomes withdrawable no earlier than it exits, so does `reset`.
      (ExitsOrdered z.state → ExitsOrdered reset) ∧
      -- If the balances of `z` have one entry for each validator, so do those of `reset`.
      (BalancesMatch z.state → BalancesMatch reset) ∧
      -- The invariant of the pending consolidations passes from `z` to `reset`.
      (PendingConsolidationInvariant config z.state →
        PendingConsolidationInvariant config reset) ∧
      -- The state `reset` keeps the queue of pending consolidations.
      reset.pendingConsolidations = z.state.pendingConsolidations ∧
      -- The state `reset` keeps the deposit balance left to consume.
      reset.depositBalanceToConsume = z.state.depositBalanceToConsume ∧
      -- An effective balance after the slot rises only past the upward band.
      ∀ (i : ℕ) (v : Validator), z.state.validators.data[i]? = some v →
        -- Either the effective balance at `z'` is at most that of `v`.
        effectiveAt z' i ≤ v.effectiveBalance.toNat ∨
          -- Or the balance after the pending balances is past the upward band above that of `v`.
          (v.effectiveBalance.toNat + preset.upwardBand < actualBalanceAt ⟨z.fork, before⟩ i ∧
            -- The effective balance then rises to at most the balance after the pending balances.
            effectiveAt z' i ≤ actualBalanceAt ⟨z.fork, before⟩ i ∧
            -- The effective balance also rises to at most the cap of `v` at the fork of `z`.
            effectiveAt z' i ≤ (maxEffectiveBalanceAtFork preset z.fork v).toNat) := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
  have slotAfter : z'.state.slot = run.next := processUpgrades_slot upgraded
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedOk := run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at cachedOk epochedOk
  obtain ⟨_, epochedOk⟩ | ⟨inside, _⟩ := processEpochIfLastSlot_cases epochedOk
  swap
  · have same := nextSlot_epoch_of_inside run.next_toNat inside
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, slotAfter] at next
    omega
  obtain ⟨justified, scored, rewarded, reset, before, after, justifiedOk, scoredOk, scoredEarly,
    rewardedOk, lower, pendingOk, ⟨paid, paidEdge, updated⟩, validators, slot, size, active, kept,
    life, wd, total, persist, cred, exits, matched, holds, queue, carry⟩ := rise_epoch epochedOk
  refine ⟨_, justified, scored, rewarded, reset, before, cachedOk, justifiedOk, scoredOk,
    scoredEarly, rewardedOk, lower, pendingOk, slot, size, active, kept,
    RegistryLifecycle.trans (RegistryLifecycle.of_data (by rfl)) life,
    wd, total, persist, exits,
    matched, holds, queue,
    carry, fun i v found => ?_⟩
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨w, read, sameKeys⟩ := cred i v found
  have insideReset := (Array.getElem?_eq_some_iff.mp read).1
  have readPaid : paid.validators.data[i]? = some w := by
    rw [paidEdge.validators_eq ⟨nofun, nofun, nofun⟩,
      pendingBalances_validators pendingOk i insideReset]
    exact read
  have paidBalance : actualBalanceAt ⟨z.fork, paid⟩ i = actualBalanceAt ⟨z.fork, before⟩ i := by
    simp only [actualBalanceAt,
      paidEdge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩]
  have effective : w.effectiveBalance.toNat = v.effectiveBalance.toNat := by
    have one := kept i inside
    simp only [effectiveAt, read, found, Option.map_some, Option.getD_some] at one
    exact one
  have upgradedLe := balanceDrift_upgrades_upper upgraded i
  have endSame : effectiveAt ⟨z.fork, run.result⟩ i =
      effectiveAt ⟨z.fork, after⟩ i := by
    simp only [effectiveAt, validators]
  have capSame : maxEffectiveBalanceAtFork preset z.fork w =
      maxEffectiveBalanceAtFork preset z.fork v := by
    unfold maxEffectiveBalanceAtFork getMaxEffectiveBalance hasCompoundingWithdrawalCredential
    rw [sameKeys]
  rw [← effective, ← capSame]
  rcases rise_update updated readPaid with low | ⟨crossed, belowBalance, belowCap⟩
  · exact .inl (by omega)
  · rw [paidBalance] at crossed belowBalance
    exact .inr ⟨crossed, by omega, by omega⟩

/-! ### The rise of one validator, in natural numbers -/

/-- The rise of one effective balance over the end of an epoch, from bounds on its balance. -/
private theorem rise_one {EB effY band bal aZ aR aP flag extra blocksSync slotsSync pc dep
      slashBack nSync capR capZ capP minAct : ℕ}
    -- Either `effY <= EB`, or `bal` passed the band and `effY` is at most both `bal` and `capZ`.
    (update : effY ≤ EB ∨ (EB + band < bal ∧ effY ≤ bal ∧ effY ≤ capZ))
    -- The balance read is at most `aZ + flag + extra`.
    (balance : bal ≤ aZ + flag + extra)
    -- The balance `aZ` is at most `aR + blocksSync + pc + dep`.
    (branch : aZ ≤ aR + blocksSync + pc + dep)
    -- The sync term of the blocks is at most that of the slots.
    (blocks : blocksSync ≤ slotsSync)
    -- When the cap changes from `capR` to `capZ`, `aZ` is at most `minAct + blocksSync + pc + dep`.
    (converted : capZ ≠ capR → aZ ≤ minAct + blocksSync + pc + dep)
    -- When the cap changes and `capR` is at most `EB`, the activation balance is at most `EB`.
    (activation : capR ≤ EB → capZ ≠ capR → minAct ≤ EB) :
    -- First case: suppose `aR <= aP + slashBack + nSync` and `capR = capP`.
    ((aR ≤ aP + slashBack + nSync → capR = capP →
      -- Then the rise is at most a crossing term, a band term and `pc + extra + dep`.
      effY - EB ≤ (if EB < capP then
          -- Below the cap, the crossing term is the excess of the bound over `EB`, past the band.
          (if EB + band < aP + slashBack + nSync + (flag + slotsSync) then
            aP + slashBack + nSync + (flag + slotsSync) - EB else 0)
        -- At or above the cap, it is `flag + slotsSync` when that is above the band, and else 0.
        else (if band < flag + slotsSync then flag + slotsSync else 0)) +
        -- The band term is the band unless `pc + extra + dep = 0`.
        (if pc + extra + dep = 0 then 0 else band) + (pc + extra) + dep) ∧
    -- Second case: suppose `aR <= EB + band` whenever `EB < capR`.
    ((EB < capR → aR ≤ EB + band) →
      -- Then the rise is at most `band + (flag + slotsSync) + (pc + extra) + dep`.
      effY - EB ≤ band + (flag + slotsSync) + (pc + extra) + dep)) := by
  constructor
  · intro nondebited caps
    rcases update with low | ⟨crossed, belowBalance, belowCap⟩
    · have : effY - EB = 0 := by omega
      omega
    by_cases below : EB < capP
    · simp only [below, ↓reduceIte]
      split <;> split <;> omega
    · simp only [below, ↓reduceIte]
      by_cases same : capZ = capR
      · omega
      · have conv := converted same
        have act := activation (by omega) same
        split <;> split <;> omega
  · intro debited
    rcases update with low | ⟨crossed, belowBalance, belowCap⟩
    · omega
    by_cases below : EB < capR
    · have := debited below
      omega
    · by_cases same : capZ = capR
      · omega
      · have conv := converted same
        have act := activation (by omega) same
        omega

/-- The rises add up to the crossings, bands, largest credits, transfers and deposit caps. -/
private theorem rise_sum {U A D B : Finset ℕ} {rise crossing transfer : ℕ → ℕ}
    {band creditMax capMax : ℕ}
    (each : ∀ i ∈ U, i ∉ B → rise i ≤ crossing i + (if i ∈ A then band else 0) +
      (if i ∈ D then band + creditMax else 0) + transfer i)
    (deposited : ∀ i ∈ U, i ∈ B → rise i ≤ capMax) :
    ∑ i ∈ U, rise i ≤ ∑ i ∈ U, crossing i + (U ∩ A).card * band +
      (U ∩ D).card * (band + creditMax) + ∑ i ∈ U, transfer i + (U ∩ B).card * capMax := by
  have pointwise : ∀ i ∈ U, rise i ≤ crossing i + (if i ∈ A then band else 0) +
      (if i ∈ D then band + creditMax else 0) + transfer i + (if i ∈ B then capMax else 0) := by
    intro i member
    by_cases inB : i ∈ B
    · have := deposited i member inB
      simp only [inB, ↓reduceIte]
      omega
    · have := each i member inB
      simp only [inB, ↓reduceIte]
      omega
  refine (Finset.sum_le_sum pointwise).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const,
    Nat.mul_add]
  rfl

/-- Within one epoch, the churn left of the pending deposits stays. -/
private theorem run_depositCarry {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    ∀ (one : .pectra ≤ y.fork) (two : .pectra ≤ x.fork),
      y.state.depositBalanceToConsume one = x.state.depositBalanceToConsume two :=
  Run.induction_of_same_epoch
    (fun w _ => ∀ (one : .pectra ≤ w.fork) (two : .pectra ≤ x.fork),
      w.state.depositBalanceToConsume one = x.state.depositBalanceToConsume two)
    (fun _ _ => rfl)
    (fun _ _ _ ok _ prior one two => by
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      rw [show _ = _ from congrFun (depositCarry_processBlock run.processedOk) one]
      exact prior one two)
    (fun _ _ lastEq cachedOk _ prior => by
      subst lastEq
      obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
      exact prior)
    tail same

/-- Gains of distinct entries, each on a distinct list with a value, sum to at most the values.

Their keys number at most that list. -/
private theorem gain_sum_le {list due : List PendingConsolidation}
    {gain value : PendingConsolidation → ℕ} (key : PendingConsolidation → ℕ)
    (nodupList : list.Nodup) (nodupDue : due.Nodup)
    (into : ∀ c ∈ list, 0 < gain c → c ∈ due ∧ gain c = value c) :
    (list.map gain).sum ≤ (due.map value).sum ∧
      (((list.filter fun c => 0 < gain c).map key).toFinset).card ≤ due.length := by
  set S := list.filter fun c => 0 < gain c with hS
  have dropZero : (list.map gain).sum = (S.map gain).sum := by
    simpa only [hS, Nat.pos_iff_ne_zero] using (Base.sum_map_filter_ne_zero gain list).symm
  have nodupS : S.Nodup := nodupList.filter _
  have sub : S.toFinset ⊆ due.toFinset := by
    intro c member
    rw [List.mem_toFinset, hS, List.mem_filter, decide_eq_true_eq] at member
    exact List.mem_toFinset.mpr (into c member.1 member.2).1
  have values : (S.map gain).sum = (S.map value).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro c member
    rw [hS, List.mem_filter, decide_eq_true_eq] at member
    exact (into c member.1 member.2).2
  refine ⟨?_, ?_⟩
  · rw [dropZero, values, ← List.sum_toFinset _ nodupS, ← List.sum_toFinset _ nodupDue]
    exact Finset.sum_le_sum_of_subset sub
  · refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map, ← List.toFinset_card_of_nodup nodupS,
      ← List.toFinset_card_of_nodup nodupDue]
    exact Finset.card_le_card sub


/-- The caching of a slot and the justification keep the pending attestations and the registry.

They also keep the slot. -/
private theorem pending_slotJustification {f : Fork} {s c j : BeaconState preset f}
    (cachedOk : processSlot s = .ok c)
    (justifiedOk : processJustificationAndFinalization config c = .ok j) :
    j.previousEpochAttestations = s.previousEpochAttestations ∧
      j.currentEpochAttestations = s.currentEpochAttestations ∧ j.slot = s.slot ∧
      j.validators = s.validators := by
  obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
  rcases processJustificationAndFinalization_ok justifiedOk with rfl | ⟨_, _, _, weighed⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · have rest := weighJustificationAndFinalization_frame weighed
    exact ⟨congrArg (·.previousEpochAttestations) rest, congrArg (·.currentEpochAttestations) rest,
      congrArg (·.slot) rest, congrArg (·.validators) rest⟩

/-- The effective balances of the validators active in the next epoch rise by at most the gain. -/
theorem effectiveRise_le
  -- The epoch starts at `R`: genesis, or right after its epoch transition.
  -- One branch leads from `R` to the call's state `P`, inside the epoch.
  {g R P y : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- A run goes from `g` to `R`.
    (history : Run config checks g R)
    -- One branch leads from `R` to the call's state `P`, inside the epoch.
    (tailP : Run config checks R P)
    -- Another branch leads from `R` to `y` in the next epoch.
    (tailS : Run config checks R y)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The least withdrawability delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is positive and at most the upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The largest seed lookahead is at least one epoch.
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The hysteresis holds at `R`.
    -- The registry at `y` is within its limit.
    (hysteresis : Hysteresis R.state) (within : y.state.RegistryWithinLimit)
    -- The fork at `P` is before PQ.
    (early : P.fork < .pq)
    -- The least inclusion delay is positive, as on mainnet and minimal.
    (inclusionDelay : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- The state `P` is in the epoch of `R`.
    (callEpoch : getCurrentEpoch P.state = getCurrentEpoch R.state)
    -- The state `y` is in the epoch after that of `R`.
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch R.state).toNat + 1)
    -- The premises read a block count `n` through the debited set and the sync amounts.
    {n : ℕ} (debitedKeys : Finset ValidatorIndex) :
    -- Every read is at `P`, with its epoch, the increment, the slots per epoch and the parameters.
    let state := P.state
    let epoch := getCurrentEpoch state
    let inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    let slots := preset.SLOTS_PER_EPOCH.toNat
    let p := parameters preset P.fork
    -- The registry gives the positions, and the validator, effective balance and balance at each.
    let positions := Finset.range state.validators.data.size
    let validator (i : ℕ) := state.validators.data[i]?
    let effective (i : ℕ) := balanceAt state i
    let actual (i : ℕ) := ((state.balances.data[i]?).map (·.toNat)).getD 0
    -- Each position has the cap of its validator, or zero past the registry.
    let cap (i : ℕ) :=
      ((validator i).map fun v => (maxEffectiveBalanceAtFork preset P.fork v).toNat).getD 0
    -- From Electra the largest cap is `MAX_EFFECTIVE_BALANCE_ELECTRA`.
    let capMax := if .pectra ≤ P.fork then preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
      -- Before Electra the largest cap is `MAX_EFFECTIVE_BALANCE`.
      else preset.MAX_EFFECTIVE_BALANCE.toNat
    -- Activity is read in the current, next and previous epochs, and in the previous or current.
    let current (i : ℕ) := isActiveAt state epoch i
    let upcoming (i : ℕ) := isActiveAt state (epoch + 1) i
    let before (i : ℕ) := isActiveAt state (getPreviousEpoch state) i
    let recent (i : ℕ) := before i || current i
    -- A position is slashed when it holds a slashed validator.
    let slashed (i : ℕ) := ((validator i).map (·.slashed)).getD false
    -- The total is the total active balance, or zero on an error, in Gwei and as a number.
    let totalGwei := (getTotalActiveBalance state).toOption.getD 0
    let total := totalGwei.toNat
    -- Each position has its base reward, or zero on an error.
    let base (i : ℕ) := ((getBaseReward state totalGwei (UInt64.ofNat i)).toOption.getD 0).toNat
    -- The numerator is the stake active in the previous epoch, in increments and at least 1.
    let num := max 1 ((∑ i ∈ positions with before i, effective i) / inc)
    -- The denominator is the total active stake, in increments and at least 1.
    let den := max 1 (total / inc)
    -- The flag weight is the sum of the weights of the participation flags.
    let flagWeight := (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum
    -- From Altair, the seat reward is that of one sync committee seat for one slot, else zero.
    let seatReward := if .altair ≤ P.fork then ((syncParticipantReward state).toOption.getD 0).toNat
      else 0
    -- From Altair, a validator has its count of seats in the current sync committee, else zero.
    let seats (i : ℕ) := if altair : .altair ≤ P.fork ∧ P.fork < .pq then
        ((state.currentSyncCommittee altair).value.pubkeys.toList.filter fun key =>
          (validator i).any (·.pubkey == key)).length
      else 0
    -- The sync reward of a validator for one slot covers all its seats.
    let sync (i : ℕ) := seats i * seatReward
    -- The deposit churn is the deposit churn limit at `P`, or zero on an error.
    let depositChurn := ((depositChurnLimitAtFork config state).toOption.getD 0).toNat
    -- The credit bounds the attestation rewards of the epoch and the sync rewards of its slots.
    let credit (i : ℕ) :=
      (if .altair ≤ P.fork then base i * flagWeight * num / (WEIGHT_DENOMINATOR.toNat * den)
       else 3 * (base i * max num den / den) + base i) + slots * sync i
    -- From Altair, the sync proposer credit is the proposer share of the sync rewards, else zero.
    let syncProposer := if .altair ≤ P.fork then
        slots * preset.SYNC_COMMITTEE_SIZE.toNat *
          ((syncProposerReward (UInt64.ofNat seatReward)).toOption.getD 0).toNat
      else 0
    -- The proposer credit is a base reward per recently active validator, plus the sync share.
    let proposerCredit := (∑ i ∈ positions with recent i, base i) + syncProposer
    -- Before Altair the end of the epoch also pays the includers of the previous epoch's votes.
    -- Each vote of a validator active in the previous epoch pays a share of its base reward.
    let includerCredit := if .altair ≤ P.fork then 0 else
      ∑ i ∈ positions with before i, base i / preset.PROPOSER_REWARD_QUOTIENT.toNat
    -- The whistleblower bound sums the stake activated and not yet withdrawable at `epoch`.
    let whistleblower := (∑ i ∈ positions with (validator i).any (fun v =>
        v.activationEpoch ≤ epoch && epoch < v.withdrawableEpoch), effective i) /
      -- That stake is divided by the whistleblower reward quotient.
      p.WHISTLEBLOWER_REWARD_QUOTIENT.toNat
    -- From Electra, the deposit credit is the balance left to consume plus the churn, else zero.
    let depositCredit := if electra : .pectra ≤ P.fork then
        (state.depositBalanceToConsume electra).toNat + depositChurn else 0
    -- From Electra, some pending consolidations are due; before Electra, none are.
    let due := if electra : .pectra ≤ P.fork then
        (state.pendingConsolidations electra).data.toList.filter fun c =>
          -- A consolidation is due when its source is slashed or withdrawable by `epoch + 1`.
          ((validator c.sourceIndex.toNat).map fun v =>
            v.slashed || decide (v.withdrawableEpoch ≤ epoch + 1)).getD false
      else []
    -- The due stake sums the effective balances of the sources of those consolidations.
    let dueStake := (due.map fun c => effective c.sourceIndex.toNat).sum
    -- The proposers of the epoch's blocks, and before Altair the includers of two epochs.
    let proposers := if .altair ≤ P.fork then slots else 3 * slots
    -- From Electra, the deposit recipients number `MAX_PENDING_DEPOSITS_PER_EPOCH`.
    let depositRecipients := if .pectra ≤ P.fork then preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat
      -- Before Electra, they number `MAX_DEPOSITS` per slot of an epoch.
      else slots * preset.MAX_DEPOSITS.toNat
    -- The recipients count the deposit recipients from Electra, due consolidations and proposers.
    let recipients := (if .pectra ≤ P.fork then depositRecipients else 0) + due.length + proposers
    -- The debit count over `n` blocks counts the withdrawals of each payload from Capella.
    let debited := ((if .shapella ≤ P.fork then preset.MAX_WITHDRAWALS_PER_PAYLOAD.toNat else 0) +
      -- The debit count also counts the consolidation requests of each payload from Electra.
      (if .pectra ≤ P.fork then preset.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat else 0)) * n
    -- The epoch also transfers balance to other validators, to a bounded number of recipients.
    -- From Electra they are churn-limited deposits and due consolidations.
    let transfers := depositCredit + dueStake + proposerCredit + includerCredit + whistleblower
    -- From Electra a block deposit only queues, so it credits no balance inside the epoch.
    -- Before Electra a block deposit credits a balance, so its recipient may rise to the cap.
    let depositGain := if .pectra ≤ P.fork then 0 else depositRecipients * capMax
    -- The slash-back is the initial slashing penalty of a slashed validator, and zero otherwise.
    let slashBack (i : ℕ) :=
      if slashed i then effective i / p.MIN_SLASHING_PENALTY_QUOTIENT.toNat else 0
    -- The sync amount of a validator over `n` blocks is `n` times its sync reward.
    let syncP (i : ℕ) := n * sync i
    -- The largest credit is taken over the validators active in the next epoch.
    let creditMax := positions.sup fun i => if upcoming i then credit i else 0
    -- The crossing sums a bound on the rise of each validator active in the next epoch.
    let crossing := ∑ i ∈ positions with upcoming i,
      -- A validator below its cap rises only past the upward band, and by at most its balance.
      if effective i < cap i then
        -- The branch and the epoch transition bound that balance.
        (let top := actual i + slashBack i + syncP i + credit i
         if effective i + preset.upwardBand < top then top - effective i else 0)
      -- At its cap, a validator rises only after a credential change, and by at most its credits.
      else (if preset.upwardBand < credit i then credit i else 0)
    -- The headroom sums the room below the largest cap for each validator active in the next epoch.
    let headroom := ∑ i ∈ positions with upcoming i, (capMax - effective i)
    -- Assume the debited set holds at most `debited` validators, the payload limits of `n` blocks.
    debitedKeys.card ≤ debited →
    -- Off that set, a balance at `R` exceeds that at `P` by at most the slashing and sync amounts.
    (∀ v, v ∉ debitedKeys → actualBalanceAt R v.toNat ≤
      actualBalanceAt P v.toNat + slashBack v.toNat + syncP v.toNat) →
    -- Off that set, the largest effective balance stays.
    (∀ v validator, v ∉ debitedKeys → R.state.validators.data[v.toNat]? = some validator →
      ∃ later, P.state.validators.data[v.toNat]? = some later ∧
        maxEffectiveBalanceAtFork preset P.fork later =
          maxEffectiveBalanceAtFork preset R.fork validator) →
    -- The effective balances of the validators active in the next epoch rise by at most a bound.
    ∑ i ∈ positions with upcoming i, (effectiveAt y i - effective i) ≤
      -- Each recipient and each debited validator adds at most the upward band.
      min headroom (crossing + (recipients + debited) * preset.upwardBand +
        -- Each debited validator adds at most the largest credit.
        debited * creditMax + transfers + depositGain)
  := by
  have hPR : P.fork = R.fork := Run.fork_eq_of_same_epoch tailP callEpoch
  obtain ⟨fR, r⟩ := R
  obtain ⟨F, q⟩ := P
  dsimp only at hPR
  subst fR
  intro state epoch inc slots p positions validator effective actual cap capMax current upcoming
    before recent slashed totalGwei total base num den flagWeight seatReward seats sync
    -- They are also proposer credits, whistleblower rewards and before Altair includer credits.
    depositChurn credit syncProposer proposerCredit includerCredit whistleblower depositCredit due
    dueStake proposers depositRecipients recipients debited transfers depositGain slashBack syncP
    creditMax crossing headroom debitedCard offDebited capsKept
  -- The branch of `y` leaves the epoch at one slot, from its last state `z` in the epoch.
  obtain ⟨z, z', toZ, edge, fromZ', zEpoch, z'Epoch⟩ := Run.split_next tailS next
  have zFork : z.fork = F := Run.fork_eq_of_same_epoch toZ zEpoch
  obtain ⟨fZ, zs⟩ := z
  dsimp only at zFork
  subst fZ
  -- The registries of `R` and of `z` are within the limit, since the registry of `y` is.
  have withinR : r.RegistryWithinLimit := Nat.le_trans tailS.validators_size_le within
  have withinZ : zs.RegistryWithinLimit :=
    Nat.le_trans ((Run.nil.snoc (.slot edge)).append fromZ').validators_size_le within
  -- The epoch `e` of the branches, and the next one.
  obtain ⟨e, he⟩ : ∃ e, getCurrentEpoch r = e := ⟨_, rfl⟩
  have epochP : getCurrentEpoch q = e := callEpoch.trans he
  have epochZ : getCurrentEpoch zs = e := zEpoch.trans he
  have nextR : (getCurrentEpoch y.state).toNat = e.toNat + 1 := by rw [← he]; exact next
  have small := (getCurrentEpoch y.state).toNat_lt
  have nextNat : (e + 1).toNat = e.toNat + 1 := by
    rw [UInt64.toNat_add]
    simp only [UInt64.toNat_one]
    omega
  have fixedNext : e + 1 ≤ activityFixedEpoch r := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, nextNat, he]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  have fixedNow : e ≤ activityFixedEpoch r := he ▸ getCurrentEpoch_le_activityFixedEpoch r
  have fixedBefore : getPreviousEpoch r ≤ activityFixedEpoch r :=
    UInt64.le_trans (getPreviousEpoch_le r) (getCurrentEpoch_le_activityFixedEpoch r)
  -- What the states of the epoch keep from `R`.
  have activeP := activeKept_of_chainSteps tailP.chainSteps (.inl early)
  have activeZ := activeKept_of_chainSteps toZ.chainSteps (.inl early)
  have keptP : EffectiveKept r q := tailP.effectiveKept_of_same_epoch callEpoch
  have keptZ : EffectiveKept r zs := toZ.effectiveKept_of_same_epoch zEpoch
  have growsP := tailP.validators_size_le
  have growsZ := toZ.validators_size_le
  have keysP := (validatorKeys_prefix_and_distinct_of_chainSteps tailP.chainSteps (.inl early)).1
  have keysZ := (validatorKeys_prefix_and_distinct_of_chainSteps toZ.chainSteps (.inl early)).1
  have committeeP := Run.currentSyncCommittee_eq_of_same_epoch tailP callEpoch
  have committeeZ := Run.currentSyncCommittee_eq_of_same_epoch toZ zEpoch
  -- The reachable invariants.
  have histZ := history.append toZ
  have histP := history.append tailP
  have invG : Invariant g.state := genesis.invariant
  have invR := Run.invariant invG history
  have invZ := Run.invariant invG histZ
  have invP := Run.invariant invG histP
  have delays (pq : .pq ≤ F) : config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat :=
    absurd pq (Nat.not_le_of_lt early)
  have holdsZ : PendingConsolidationInvariant config zs := fun electra =>
    histZ.pendingConsolidation_invariant genesis electra withdrawDelay delays
  have holdsP : PendingConsolidationInvariant config q := fun electra =>
    histP.pendingConsolidation_invariant genesis electra withdrawDelay delays
  have holdsR : PendingConsolidationInvariant config r := fun electra =>
    history.pendingConsolidation_invariant genesis electra withdrawDelay delays
  -- The slashes, exits, withdrawal epochs and queues inside the epoch.
  have queueP := run_queueFrom tailP history genesis callEpoch withdrawDelay delays
  have queueZ := run_queueFrom toZ history genesis zEpoch withdrawDelay delays
  have wdP := Run.withdrawableKept_of_same_epoch tailP callEpoch invR.balancesMatch
  have wdZ := Run.withdrawableKept_of_same_epoch toZ zEpoch invR.balancesMatch
  -- The slot that ends the epoch.
  have nextZ : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch zs).toNat + 1 := by
    rw [z'Epoch, epochZ]; exact nextR
  obtain ⟨cached, justified, scored, rewarded, reset, beforeState, cachedOk, justifiedOk,
    scoredOk, scoredEarly, rewardedOk, lower, pendingOk, resetSlot, resetSize, resetActive,
    resetKept,
    resetLife, resetWd, resetTotal, resetSlashed, resetExits, resetMatch, resetHolds, resetQueue,
    resetCarry, updateBound⟩ :=
    rise_edge edge nextZ
  -- The sums of effective balances active in an epoch up to the fixed one read the same.
  have sumPR : ∀ ep ≤ activityFixedEpoch r,
      ∑ i ∈ (Finset.range q.validators.data.size).filter (fun i => isActiveAt q ep i = true),
        ((q.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ∑ i ∈ (Finset.range r.validators.data.size).filter (fun i => isActiveAt r ep i = true),
        ((r.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 :=
    fun ep le => activeSum_eq (fun i => activeP ep le i) keptP growsP
  have sumZR : ∀ ep ≤ activityFixedEpoch r,
      ∑ i ∈ (Finset.range zs.validators.data.size).filter (fun i => isActiveAt zs ep i = true),
        ((zs.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ∑ i ∈ (Finset.range r.validators.data.size).filter (fun i => isActiveAt r ep i = true),
        ((r.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 :=
    fun ep le => activeSum_eq (fun i => activeZ ep le i) keptZ growsZ
  have prevP : getPreviousEpoch q = getPreviousEpoch r := by
    unfold getPreviousEpoch; rw [epochP, he]
  have prevZ : getPreviousEpoch zs = getPreviousEpoch r := by
    unfold getPreviousEpoch; rw [epochZ, he]
  -- The states of the epoch read the total of `R`, errors included.
  have totalPR : getTotalActiveBalance q = getTotalActiveBalance r :=
    DirectSafety.total_active_congr
      (activeP.mono (getCurrentEpoch_le_activityFixedEpoch r)) (epochP.trans he.symm) keptP
  have totalZR : getTotalActiveBalance zs = getTotalActiveBalance r :=
    DirectSafety.total_active_congr
      (activeZ.mono (getCurrentEpoch_le_activityFixedEpoch r)) (epochZ.trans he.symm) keptZ
  have resetEpoch : getCurrentEpoch reset = e := by
    rw [← epochZ]; simp only [getCurrentEpoch, resetSlot]
  have totalResetZ : getTotalActiveBalance reset = getTotalActiveBalance zs :=
    DirectSafety.total_active_congr
      (fun ep le i =>
        resetActive ep (UInt64.le_trans le (getCurrentEpoch_le_activityFixedEpoch zs)) i)
      (resetEpoch.trans epochZ.symm) resetKept
  -- The slashings at the epoch end read the total, so the total read succeeds.
  obtain ⟨T, totalOk⟩ : ∃ T, getTotalActiveBalance q = .ok T := by
    rw [totalPR, ← totalZR, ← totalResetZ]
    exact resetTotal
  have totalGweiEq : totalGwei = T := by simp only [totalGwei, state, totalOk]; rfl
  have totalR : total = max inc
      (∑ i ∈ (Finset.range r.validators.data.size).filter (fun i => isActiveAt r e i = true),
        ((r.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) := by
    rw [← sumPR e fixedNow, show total = T.toNat by simp only [total, totalGweiEq],
      getTotalActiveBalance_toNat totalOk, activeBalanceTotal, epochP]
  have numR : num = max 1
      ((∑ i ∈ (Finset.range r.validators.data.size).filter
        (fun i => isActiveAt r (getPreviousEpoch r) i = true),
        ((r.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) / inc) := by
    rw [← sumPR _ fixedBefore]
    simp only [num, positions, before, effective, balanceAt, state, prevP]
  -- The positions active in an epoch up to the fixed one are the same at `R`, `P` and `z`.
  have filterP : ∀ ep ≤ activityFixedEpoch r,
      (Finset.range q.validators.data.size).filter (fun i => isActiveAt q ep i = true) =
        (Finset.range r.validators.data.size).filter (fun i => isActiveAt r ep i = true) :=
    fun ep le => activeFilter_eq (fun i => activeP ep le i) growsP
  have filterZ : ∀ ep ≤ activityFixedEpoch r,
      (Finset.range zs.validators.data.size).filter (fun i => isActiveAt zs ep i = true) =
        (Finset.range r.validators.data.size).filter (fun i => isActiveAt r ep i = true) :=
    fun ep le => activeFilter_eq (fun i => activeZ ep le i) growsZ
  -- The effective balances of the old positions read the same at `R`, `P` and `z`.
  have effPR : ∀ i < r.validators.data.size, effective i = effectiveAt ⟨F, r⟩ i :=
    fun i inside => keptP i inside
  have effZR : ∀ i < r.validators.data.size, effectiveAt ⟨F, zs⟩ i = effectiveAt ⟨F, r⟩ i :=
    fun i inside => keptZ i inside
  -- The state that the rewards read is the last state of the epoch, after justification.
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  have justifiedSame :=
    (show EpochStage.Edge config checks .justification cached justified from justifiedOk).records
      ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have Jvalidators : justified.validators = zs.validators := by rw [justifiedSame.1, cachedEq]
  have withinJ : justified.RegistryWithinLimit :=
    (congrArg (·.data.size) Jvalidators).trans_le withinZ
  have Jbalances : justified.balances = zs.balances := by rw [justifiedSame.2.1, cachedEq]
  have JEpoch : getCurrentEpoch justified = e := by
    rw [← epochZ]; simp only [getCurrentEpoch, justifiedSame.2.2.2.2, cachedEq]
  have JPrev : getPreviousEpoch justified = getPreviousEpoch r := by
    unfold getPreviousEpoch; rw [JEpoch, he]
  have sumJ : ∀ ep,
      ∑ i ∈ (Finset.range justified.validators.data.size).filter
          (fun i => isActiveAt justified ep i = true),
        ((justified.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ∑ i ∈ (Finset.range zs.validators.data.size).filter (fun i => isActiveAt zs ep i = true),
        ((zs.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 := by
    intro ep
    have same : ∀ i, isActiveAt justified ep i = isActiveAt zs ep i := fun i => by
      simp only [isActiveAt, Jvalidators]
    simp only [same, Jvalidators]
  have totalJ : max inc (∑ i ∈ (Finset.range justified.validators.data.size).filter
      (fun i => isActiveAt justified (getCurrentEpoch justified) i = true),
      ((justified.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) = total := by
    rw [sumJ, JEpoch, sumZR e fixedNow, totalR]
  have numJ : max 1 ((∑ i ∈ (Finset.range justified.validators.data.size).filter
      (fun i => isActiveAt justified (getPreviousEpoch justified) i = true),
      ((justified.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) / inc) = num := by
    rw [sumJ, JPrev, sumZR _ fixedBefore, numR]
  -- The rewards credit each old position at most its flag credit.
  obtain ⟨flagP, flagEq⟩ : ∃ fl : ℕ → ℕ, ∀ i, fl i = (if .altair ≤ F then
      base i * flagWeight * num / (WEIGHT_DENOMINATOR.toNat * den)
      else 3 * (base i * max num den / den) + base i) := ⟨_, fun _ => rfl⟩
  have creditEq : ∀ i, credit i = flagP i + slots * sync i := by
    intro i; rw [flagEq]
  have effJ : ∀ i < r.validators.data.size,
      ((justified.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 = effective i := by
    intro i inside
    rw [effPR i inside, ← effZR i inside]
    simp only [effectiveAt, Jvalidators]
  have balJ : ∀ i, ((justified.balances.data[i]?).map (·.toNat)).getD 0 =
      actualBalanceAt ⟨F, zs⟩ i := by
    intro i
    simp only [actualBalanceAt, Jbalances]
  -- A base reward read at the epoch end is the one read at `P`.
  have totalJZ : getTotalActiveBalance justified = getTotalActiveBalance zs := by
    unfold getTotalActiveBalance getActiveValidatorIndicesChecked getTotalBalance
    rw [show getCurrentEpoch justified = getCurrentEpoch zs by rw [JEpoch, epochZ]]
    simp only [Jvalidators]
  -- The states of the epoch hold the effective balances of `R`.
  have mapZP : ∀ i < r.validators.data.size, (q.validators.data[i]?).map (·.effectiveBalance) =
      (zs.validators.data[i]?).map (·.effectiveBalance) := by
    intro i inside
    have insideZ := Nat.lt_of_lt_of_le inside growsZ
    have insideP := Nat.lt_of_lt_of_le inside growsP
    have one := effPR i inside
    have two := effZR i inside
    simp only [effective, balanceAt, state, effectiveAt] at one two
    rw [Array.getElem?_eq_getElem insideZ, Array.getElem?_eq_getElem insideP]
    rw [Array.getElem?_eq_getElem insideZ] at two
    rw [Array.getElem?_eq_getElem insideP] at one
    simp only [Option.map_some, Option.getD_some] at one two ⊢
    exact congrArg some (UInt64.toNat_inj.mp (one.trans two.symm))
  have baseRead : ∀ i < r.validators.data.size, ∀ t reward,
      getTotalActiveBalance justified = .ok t →
      getBaseReward justified t i.toUInt64 = .ok reward → reward.toNat ≤ base i := by
    intro i inside t reward tOk read
    rw [totalJZ, totalZR, ← totalPR, totalOk, Except.ok.injEq] at tOk
    subst tOk
    have small := toNat_toUInt64_of_lt withinJ
      (show i < justified.validators.data.size by
        rw [Jvalidators]; exact Nat.lt_of_lt_of_le inside growsZ)
    have mapEq : (q.validators.data[i.toUInt64.toNat]?).map (·.effectiveBalance) =
        (justified.validators.data[i.toUInt64.toNat]?).map (·.effectiveBalance) := by
      rw [small, Jvalidators]
      exact mapZP i inside
    have insideP : i.toUInt64.toNat < q.validators.data.size := by
      rw [small]; exact Nat.lt_of_lt_of_le inside growsP
    rw [← getBaseReward_congr insideP mapEq] at read
    simp only [base, totalGweiEq, state, ← Nat.toUInt64_eq, read, Except.toOption,
      Option.getD_some, le_refl]
  -- The validators of `P` active in the next epoch are old, and active then at `R`, `z` and later.
  have fixedZ : activityFixedEpoch zs = activityFixedEpoch r := by
    simp only [activityFixedEpoch, epochZ, he]
  have upcomingR : ∀ i, upcoming i = isActiveAt r (e + 1) i := by
    intro i
    show isActiveAt q (getCurrentEpoch q + 1) i = _
    rw [epochP]
    exact activeP _ fixedNext i
  have upcomingZ : ∀ i, isActiveAt zs (e + 1) i = isActiveAt r (e + 1) i :=
    fun i => activeZ _ fixedNext i
  have upcomingReset : ∀ i, isActiveAt reset (e + 1) i = isActiveAt r (e + 1) i :=
    fun i => (resetActive _ (fixedZ ▸ fixedNext) i).trans (upcomingZ i)
  have insideU : ∀ i, upcoming i = true → i < r.validators.data.size := by
    intro i up
    rw [upcomingR] at up
    obtain ⟨v, found, -⟩ := isActiveAt_eq_true_iff.mp up
    exact (Array.getElem?_eq_some_iff.mp found).1
  -- Before Altair the rewards also pay includer shares, to the includers of the previous epoch.
  obtain ⟨ir, irKeys, rewardBound, irCard, irOff, irSum⟩ : ∃ (ir : ℕ → ℕ) (irKeys : Finset ℕ),
      (∀ i < r.validators.data.size, actualBalanceAt ⟨F, rewarded⟩ i ≤
        actualBalanceAt ⟨F, zs⟩ i + flagP i + ir i) ∧
      irKeys.card ≤ (if .altair ≤ F then 0 else 2 * slots) ∧ (∀ i ∉ irKeys, ir i = 0) ∧
      ∑ i ∈ positions with upcoming i, ir i ≤ includerCredit := by
    by_cases altair : .altair ≤ F
    · -- From Altair the flag rewards bound the credit, and no includer share is paid.
      refine ⟨fun _ => 0, ∅, fun i inside => ?_, by simp, fun _ _ => rfl, by simp⟩
      have insideJ : i < justified.validators.data.size := by
        rw [Jvalidators]; exact Nat.lt_of_lt_of_le inside growsZ
      have bound := (processRewardsAndPenalties_balance_le_of_inactivityUpdates altair
        withinJ (scoredOk altair) rewardedOk i insideJ (base := base i)
        (baseRead i inside)).1
      dsimp only at bound
      rw [totalJ, numJ, balJ] at bound
      simp only [flagEq, altair, ↓reduceIte, den, flagWeight, Nat.add_zero]
      exact bound
    · have preAltair : F < .altair := Nat.lt_of_not_le altair
      rw [scoredEarly preAltair] at rewardedOk
      -- The pending attestations of the state that the rewards read are those of `z`.
      -- They are well formed along the run.
      obtain ⟨wfJ, listsJ⟩ : PendingWellFormed justified ∧
          justified.previousEpochAttestations preAltair =
            zs.previousEpochAttestations preAltair := by
        have wfZ : PendingWellFormed zs :=
          pendingWellFormed_of_chainSteps inclusionDelay histZ.chainSteps genesis.pendingWellFormed
        obtain ⟨previousSame, currentSame, slotSame, validatorsSame⟩ :=
          pending_slotJustification cachedOk justifiedOk
        refine ⟨fun early' => ?_, by rw [previousSame]⟩
        obtain ⟨previous, current⟩ := wfZ early'
        have previousEq : getPreviousEpoch justified = getPreviousEpoch zs := by
          unfold getPreviousEpoch getCurrentEpoch; rw [slotSame]
        have currentEq : getCurrentEpoch justified = getCurrentEpoch zs := by
          unfold getCurrentEpoch; rw [slotSame]
        rw [previousSame, currentSame, previousEq, currentEq, validatorsSame]
        exact ⟨previous, current⟩
      -- A base reward that reads `P` at the old positions and the epoch end elsewhere.
      let base' (j : ℕ) := if j < r.validators.data.size then base j else
        ((getBaseReward justified T j.toUInt64).toOption.getD 0).toNat
      have based : ∀ j < justified.validators.data.size, ∀ t reward,
          getTotalActiveBalance justified = .ok t →
          getBaseReward justified t j.toUInt64 = .ok reward → reward.toNat ≤ base' j := by
        intro j _ t reward tOk read
        by_cases old : j < r.validators.data.size
        · simp only [base', old, ↓reduceIte]
          exact baseRead j old t reward tOk read
        · rw [totalJZ, totalZR, ← totalPR, totalOk, Except.ok.injEq] at tOk
          subst tOk
          simp only [base', old, ↓reduceIte, read, Except.toOption, Option.getD_some, le_refl]
      obtain ⟨includer, perKey, named, summed⟩ :=
        processRewardsAndPenalties_credit_le_of_lt_altair preAltair withinJ wfJ rewardedOk based
      refine ⟨includer, (((zs.previousEpochAttestations preAltair).data.toList.map
        (·.proposerIndex)).toFinset).image UInt64.toNat, fun i inside => ?_, ?_,
        fun i absent => ?_, ?_⟩
      · -- The per-key credit, read at `P`.
        have insideJ : i < justified.validators.data.size := by
          rw [Jvalidators]; exact Nat.lt_of_lt_of_le inside growsZ
        have bound := perKey i insideJ
        dsimp only at bound
        rw [totalJ, numJ, balJ] at bound
        have baseEq : base' i = base i := by simp only [base', inside, ↓reduceIte]
        rw [baseEq] at bound
        simp only [flagEq, altair, ↓reduceIte, den]
        exact bound
      · -- The includers of the previous epoch number at most two epochs of slots.
        simp only [altair, ↓reduceIte]
        refine Finset.card_image_le.trans ?_
        have card := Run.includers_card_le inclusionDelay genesis histZ preAltair false
        simpa only [recentPending, Bool.false_eq_true, ↓reduceIte] using card
      · -- Only an includer of the previous epoch has a share.
        by_contra nonzero
        obtain ⟨attestation, member, named'⟩ := named i nonzero
        rw [listsJ] at member
        exact absent (Finset.mem_image.mpr ⟨attestation.proposerIndex, List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨attestation, Array.mem_toList_iff.mpr member, rfl⟩), named'⟩)
      · -- The shares sum to at most the proposer share of the previous epoch's base rewards.
        have sub : positions.filter (fun i => upcoming i = true) ⊆
            Finset.range justified.validators.data.size := by
          intro i member
          have old := insideU i (Finset.mem_filter.mp member).2
          rw [Finset.mem_range, Jvalidators]
          exact Nat.lt_of_lt_of_le old growsZ
        refine (Finset.sum_le_sum_of_subset sub).trans (summed.trans (le_of_eq ?_))
        simp only [includerCredit, altair, ↓reduceIte]
        have setJ : (Finset.range justified.validators.data.size).filter
            (fun i => isActiveAt justified (getPreviousEpoch justified) i = true) =
            (Finset.range r.validators.data.size).filter
              (fun i => isActiveAt r (getPreviousEpoch r) i = true) := by
          have same : ∀ i, isActiveAt justified (getPreviousEpoch r) i =
              isActiveAt zs (getPreviousEpoch r) i := fun i => by
            simp only [isActiveAt, Jvalidators]
          rw [JPrev, ← filterZ _ fixedBefore, Jvalidators]
          simp only [same]
        have setQ : positions.filter (fun i => before i = true) =
            (Finset.range r.validators.data.size).filter
              (fun i => isActiveAt r (getPreviousEpoch r) i = true) := by
          simp only [positions, before, state, prevP]
          exact filterP _ fixedBefore
        rw [setJ, ← setQ]
        refine Finset.sum_congr rfl fun i member => ?_
        rw [setQ, Finset.mem_filter, Finset.mem_range] at member
        simp only [base', member.1, ↓reduceIte]
  -- The pending balances credit at most the churn and the due consolidations.
  obtain ⟨pd, cs, pdKeys, csKeys, pendingBound, pdCard, pdOff, csCard, csOff, pdSum, csSum⟩ :
      ∃ (pd cs : ℕ → ℕ) (pdKeys csKeys : Finset ℕ),
        (∀ i < r.validators.data.size, actualBalanceAt ⟨F, beforeState⟩ i ≤
          actualBalanceAt ⟨F, reset⟩ i + pd i + cs i) ∧
        pdKeys.card ≤ (if .pectra ≤ F then depositRecipients else 0) ∧
        (∀ i ∉ pdKeys, pd i = 0) ∧ csKeys.card ≤ due.length ∧ (∀ i ∉ csKeys, cs i = 0) ∧
        ∑ i ∈ positions with upcoming i, pd i ≤ depositCredit ∧
        ∑ i ∈ positions with upcoming i, cs i ≤ dueStake := by
    unfold processPendingBalances at pendingOk
    by_cases electra : .pectra ≤ F
    swap
    · -- Before Electra the pending balances do nothing.
      simp only [electra, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at pendingOk
      subst pendingOk
      refine ⟨fun _ => 0, fun _ => 0, ∅, ∅, fun i _ => by simp, by simp, fun _ _ => rfl,
        by simp, fun _ _ => rfl, by simp, by simp⟩
    simp only [electra, ↓reduceDIte] at pendingOk
    obtain ⟨deposited, depositedOk, consolidatedOk⟩ := bind_ok_iff.mp pendingOk
    have matchedReset := resetMatch invZ.balancesMatch
    obtain ⟨pd, pdKeys, pdCard, pdOff, pdBound, pdSumFn⟩ :=
      rise_pendingDeposits early depositedOk matchedReset
    obtain ⟨-, passed, _, _, pass, -, rfl⟩ := processPendingConsolidations_eq consolidatedOk
    obtain ⟨-, csBound⟩ := passConsolidations_gain pass
    have depositedSlot : deposited.slot = reset.slot :=
      (frame_processPendingDeposits depositedOk).slot
    have depositedEpoch : getCurrentEpoch deposited = e := by
      rw [← resetEpoch]; simp only [getCurrentEpoch, depositedSlot]
    have depositedQueue : deposited.pendingConsolidations electra =
        zs.pendingConsolidations electra := by
      rw [show deposited.pendingConsolidations = reset.pendingConsolidations from
        processPendingDeposits_pendingConsolidations depositedOk, resetQueue]
    have depositedRead := pendingDeposits_validators depositedOk
    -- Every entry of the queue at `z` that can pay is in the due list of `P`, with its value.
    have into : ∀ c ∈ (deposited.pendingConsolidations electra).data.toList,
        0 < consolidationGain deposited (getCurrentEpoch deposited + 1) c →
        c ∈ due ∧ consolidationGain deposited (getCurrentEpoch deposited + 1) c =
          effective c.sourceIndex.toNat := by
      intro c member positive
      have memberZ : c ∈ (zs.pendingConsolidations electra).data.toList := by
        rw [← depositedQueue]; exact member
      obtain ⟨vReset, readReset, -, ordered, -⟩ :=
        ((resetHolds holdsZ) electra).2 c (by rw [resetQueue]; exact memberZ)
      have insideReset := (Array.getElem?_eq_some_iff.mp readReset).1
      have readDep : deposited.validators.data[c.sourceIndex.toNat]? = some vReset := by
        rw [depositedRead _ insideReset]; exact readReset
      have gainEq : consolidationGain deposited (getCurrentEpoch deposited + 1) c =
          if vReset.slashed = false ∧ vReset.withdrawableEpoch ≤ getCurrentEpoch deposited + 1
          then vReset.effectiveBalance.toNat else 0 := by
        simp only [consolidationGain, readDep]
      rw [gainEq] at positive ⊢
      split at positive
      swap
      · exact absurd positive (Nat.lt_irrefl 0)
      rename_i cond
      obtain ⟨clear, dueReset⟩ := cond
      rw [depositedEpoch] at dueReset
      have dueNat := UInt64.le_iff_toNat_le.mp dueReset
      rw [nextNat] at dueNat
      have exitLe : vReset.exitEpoch.toNat ≤ e.toNat := by omega
      obtain ⟨vZ, readZ, -, -, assignedZ⟩ := (holdsZ electra).2 c memberZ
      -- The entry was already queued at `R`.
      have inR : c ∈ (r.pendingConsolidations electra).data.toList := by
        have queued := (queueZ (r.pendingConsolidations electra).data.toList
          (fun _ => ⟨fun _ h => h, fun _ h => .inl h⟩)) electra
        rcases queued.2 c memberZ with listed | ⟨w, readW, later⟩
        · exact listed
        · rw [readZ, Option.some.injEq] at readW
          subst readW
          obtain ⟨later', readLater, kept⟩ := resetLife.validators _ _ readZ
          rw [readReset, Option.some.injEq] at readLater
          subst later'
          have exitSame := kept.exitEpoch assignedZ
          rw [he] at later
          have := UInt64.lt_iff_toNat_lt.mp later
          rw [← exitSame] at this
          omega
      obtain ⟨vR, readR, -, -, assignedR⟩ := (holdsR electra).2 c inR
      -- The withdrawal epoch at `R` is due by the next epoch.
      obtain ⟨-, movedZ⟩ := wdZ _ vR vZ readR readZ assignedR
      have wdLe' := (resetWd _ vZ vReset readZ readReset assignedZ).1
      have clearZ : vZ.slashed = false := by
        cases flag : vZ.slashed
        · rfl
        · have := resetSlashed _ vZ vReset readZ readReset flag
          rw [this] at clear
          cases clear
      have wdR : vR.withdrawableEpoch ≤ e + 1 := by
        rcases movedZ with slashedZ | same
        · rw [slashedZ] at clearZ; cases clearZ
        · rw [← same]; exact UInt64.le_trans wdLe' dueReset
      -- At `P` the source is slashed or due.
      obtain ⟨wQ, readQ, -⟩ := (tailP.registryLifecycle (.inl early)).validators _ vR readR
      obtain ⟨-, movedQ⟩ := wdP _ vR wQ readR readQ assignedR
      have inQ := ((queueP (r.pendingConsolidations electra).data.toList
        (fun _ => ⟨fun _ h => h, fun _ h => .inl h⟩)) electra).1 c inR
      have insideR := (Array.getElem?_eq_some_iff.mp readR).1
      refine ⟨?_, ?_⟩
      · simp only [due, electra, dite_true, List.mem_filter]
        refine ⟨inQ, ?_⟩
        simp only [validator, state, readQ, Option.map_some, Option.getD_some, Bool.or_eq_true,
          decide_eq_true_eq]
        rcases movedQ with slashedQ | same
        · exact .inl slashedQ
        · right
          rw [same]
          show vR.withdrawableEpoch ≤ getCurrentEpoch q + 1
          rw [epochP]
          exact wdR
      · rw [ite_eq_left ⟨clear, by rw [depositedEpoch]; exact dueReset⟩]
        have one := resetKept _ (Nat.lt_of_lt_of_le insideR growsZ)
        simp only [effectiveAt, readReset, readZ, Option.map_some, Option.getD_some] at one
        rw [one, effPR _ insideR, ← effZR _ insideR]
        simp [effectiveAt, readZ]
    have nodupZ : (zs.pendingConsolidations electra).data.toList.Nodup :=
      List.Nodup.of_map _ (holdsZ electra).1
    have nodupList : (deposited.pendingConsolidations electra).data.toList.Nodup := by
      rw [depositedQueue]; exact nodupZ
    have nodupDue : due.Nodup := by
      simp only [due, electra, dite_true]
      exact (List.Nodup.of_map _ (holdsP electra).1).filter _
    obtain ⟨gainSum, keysCard⟩ := gain_sum_le (·.targetIndex.toNat) nodupList nodupDue into
    -- The churn of the pending deposits reads the total active balance of `P`.
    obtain ⟨churn, -, -, -, -, -, -, churned, -⟩ := pendingDeposits_pass depositedOk
    -- The churn reads only the total, which `P` reads too.
    have churnValue : churn.toNat = depositChurn := by
      have same : depositChurnLimitAtFork config q = depositChurnLimitAtFork config reset := by
        unfold depositChurnLimitAtFork getActivationChurnLimit getExitChurnLimit
          getActivationExitChurnLimit getBalanceChurnLimit
        rw [totalPR, ← totalZR, ← totalResetZ]
      simp only [depositChurn, state, same, churned, Except.toOption, Option.getD_some]
    have carry : (reset.depositBalanceToConsume electra).toNat =
        (q.depositBalanceToConsume electra).toNat := by
      rw [resetCarry, run_depositCarry toZ zEpoch electra electra,
        ← run_depositCarry tailP callEpoch electra electra]
    refine ⟨pd, fun i => ((deposited.pendingConsolidations electra).data.toList.map fun c =>
        if c.targetIndex.toNat = i then
          consolidationGain deposited (getCurrentEpoch deposited + 1) c else 0).sum, pdKeys,
      (((deposited.pendingConsolidations electra).data.toList.filter fun c =>
        0 < consolidationGain deposited (getCurrentEpoch deposited + 1) c).map
          (·.targetIndex.toNat)).toFinset, fun i inside => ?_,
      by simpa only [depositRecipients, electra, ↓reduceIte] using pdCard,
      pdOff, keysCard, fun i absent => ?_, ?_, ?_⟩
    · have one := csBound i
      have two := pdBound i (Nat.lt_of_lt_of_le inside (Nat.le_trans growsZ resetSize))
      dsimp only [actualBalanceAt] at one two ⊢
      omega
    · apply List.sum_eq_zero
      intro x member
      obtain ⟨c, cMem, rfl⟩ := List.mem_map.mp member
      split
      · rename_i hit
        by_contra nonzero
        apply absent
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨c, List.mem_filter.mpr ⟨cMem, decide_eq_true (Nat.pos_of_ne_zero nonzero)⟩, hit⟩
      · rfl
    · have bound := pdSumFn (positions.filter fun i => upcoming i = true) churn churned
        (fun i member => by
          have up := (Finset.mem_filter.mp member).2
          rw [upcomingR, ← upcomingReset] at up
          obtain ⟨v, found, active⟩ := isActiveAt_eq_true_iff.mp up
          refine ⟨v, found, ?_⟩
          have ordered := resetExits invZ.exitsOrdered v (Array.mem_of_getElem? found)
          simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
          rw [resetEpoch]
          exact UInt64.not_lt.mpr (UInt64.le_of_lt (UInt64.lt_of_lt_of_le active.2 ordered)))
      simp only [depositCredit, electra, dite_true]
      rw [← carry, ← churnValue]
      exact bound
    · have swap : ∀ l : List PendingConsolidation,
          ∑ i ∈ positions with upcoming i, (l.map fun c => if c.targetIndex.toNat = i then
            consolidationGain deposited (getCurrentEpoch deposited + 1) c else 0).sum ≤
          (l.map (consolidationGain deposited (getCurrentEpoch deposited + 1))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons c rest ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, Finset.sum_ite_eq]
          split <;> omega
      refine (swap _).trans (gainSum.trans (le_of_eq ?_))
      rfl
  -- The includer shares join the pending balances: both credit a bounded set of keys.
  obtain ⟨pd, pdKeys, pendingBound, pdCard, pdOff, pdSum⟩ : ∃ (pd : ℕ → ℕ) (pdKeys : Finset ℕ),
      (∀ i < r.validators.data.size, actualBalanceAt ⟨F, beforeState⟩ i ≤
        actualBalanceAt ⟨F, zs⟩ i + flagP i + (0 + pd i + cs i)) ∧
      pdKeys.card ≤ (if .altair ≤ F then 0 else 2 * slots) +
        (if .pectra ≤ F then depositRecipients else 0) ∧
      (∀ i ∉ pdKeys, pd i = 0) ∧
      ∑ i ∈ positions with upcoming i, pd i ≤ includerCredit + depositCredit := by
    refine ⟨fun i => ir i + pd i, irKeys ∪ pdKeys, fun i inside => ?_,
      (Finset.card_union_le _ _).trans (Nat.add_le_add irCard pdCard), fun i absent => ?_, ?_⟩
    · have a := pendingBound i inside
      have b := lower i
      have c := rewardBound i inside
      dsimp only at a b c ⊢
      omega
    · simp only [Finset.mem_union, not_or] at absent
      beta_reduce
      rw [irOff i absent.1, pdOff i absent.2]
    · simp only [Finset.sum_add_distrib]
      exact Nat.add_le_add irSum pdSum
  -- The corrections of the branch of `y` inside the epoch.
  have bc := Run.balanceCorrections_of_same_epoch toZ zEpoch invR.balancesMatch
    invR.exitsOrdered
  extract_lets stateZ pZ positionsZ validatorZ effectiveZ currentZ beforeZ recentZ
    slashedZ totalZ baseZ seatRewardZ seatsZ syncZ syncProposerZ
    proposerCreditZ whistleblowerZ slashBackZ blocksZ debitedZ blockDepositsZ creditedZ at bc
  obtain ⟨debS, creditedKeys, pc, dep, -, -, -, upS, -, -, -,
    ⟨slashedNow, slashedFacts, pcSlashed⟩, converted,
    ⟨proposerKeys, depositKeys, credSplit, propCard, depCard, pcOff, depOff⟩, -, -, -⟩ := bc
  -- The reads of the branch of `y` are those of `P`.
  have totalZeq : totalZ = totalGwei := by
    simp only [totalZ, stateZ, totalGwei, state, totalZR, totalPR]
  have rewardZP : syncParticipantReward zs = syncParticipantReward q := by
    unfold syncParticipantReward
    rw [totalZR, totalPR]
  have seatRewardZeq : seatRewardZ = seatReward := by
    simp only [seatRewardZ, seatReward, stateZ, state, rewardZP]
  have syncProposerZeq : syncProposerZ = syncProposer := by
    simp only [syncProposerZ, syncProposer, seatRewardZeq]
  have pubkeyZP : ∀ i < r.validators.data.size,
      (zs.validators.data[i]?).map (·.pubkey) = (q.validators.data[i]?).map (·.pubkey) := by
    intro i inside
    obtain ⟨vR, readR⟩ : ∃ v, r.validators.data[i]? = some v :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    obtain ⟨wZ, readZ, keyZ⟩ := validators_getElem?_of_validatorKeys_prefix keysZ readR
    obtain ⟨wP, readP, keyP⟩ := validators_getElem?_of_validatorKeys_prefix keysP readR
    simp only [readZ, readP, Option.map_some, keyZ, keyP]
  have syncZeq : ∀ i < r.validators.data.size, syncZ i = sync i := by
    intro i inside
    simp only [syncZ, sync, seatRewardZeq]
    congr 1
    simp only [seatsZ, seats]
    by_cases during : .altair ≤ F ∧ F < .pq
    · rw [dite_eq_left_of_eq_true (eq_true during), dite_eq_left_of_eq_true (eq_true during)]
      refine seats_eq during during ?_ (pubkeyZP i inside)
      rw [committeeZ during.1 during.1 during.2, committeeP during.1 during.1 during.2]
    · rw [dite_eq_right_of_eq_false (eq_false during), dite_eq_right_of_eq_false (eq_false during)]
  have baseZeq : ∀ i < r.validators.data.size, baseZ i = base i := by
    intro i inside
    have small : (UInt64.ofNat i).toNat = i := by
      rw [← Nat.toUInt64_eq]
      exact toNat_toUInt64_of_lt withinR inside
    simp only [baseZ, base, stateZ, state, totalZeq]
    have same : (q.validators.data[(UInt64.ofNat i).toNat]?).map (·.effectiveBalance) =
        (zs.validators.data[(UInt64.ofNat i).toNat]?).map (·.effectiveBalance) := by
      rw [small]; exact mapZP i inside
    have insideP : (UInt64.ofNat i).toNat < q.validators.data.size := by
      rw [small]; exact Nat.lt_of_lt_of_le inside growsP
    rw [← getBaseReward_congr insideP same]
  have setP : positions.filter (fun i => recent i = true) =
      (Finset.range r.validators.data.size).filter
        (fun i => isActiveAt r (getPreviousEpoch r) i = true) ∪
      (Finset.range r.validators.data.size).filter (fun i => isActiveAt r e i = true) := by
    simp only [positions, recent, before, current, state, epoch, Bool.or_eq_true,
      Finset.filter_or]
    rw [prevP, epochP, filterP _ fixedBefore, filterP _ fixedNow]
  have recentZeq : ∑ i ∈ positionsZ with recentZ i, baseZ i =
      ∑ i ∈ positions with recent i, base i := by
    have setZ : positionsZ.filter (fun i => recentZ i = true) =
        (Finset.range r.validators.data.size).filter
          (fun i => isActiveAt r (getPreviousEpoch r) i = true) ∪
        (Finset.range r.validators.data.size).filter (fun i => isActiveAt r e i = true) := by
      simp only [positionsZ, recentZ, beforeZ, currentZ, stateZ, Bool.or_eq_true,
        Finset.filter_or]
      rw [prevZ, epochZ, filterZ _ fixedBefore, filterZ _ fixedNow]
    rw [setZ, setP]
    refine Finset.sum_congr rfl fun i member => baseZeq i ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at member
    rcases member with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  -- The positions below the registry size are indices.
  have toIdx : ∀ i < r.validators.data.size, (UInt64.ofNat i).toNat = i := by
    intro i inside
    exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le inside
      (Nat.le_trans withinR (Nat.le_of_lt preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt)))
  have slotsPos : 0 < slots := by
    by_contra zero
    have zero : slots = 0 := by omega
    have epochY := getCurrentEpoch_toNat y.state
    have epochR := getCurrentEpoch_toNat r
    simp only [slots] at zero
    rw [zero, Nat.div_zero] at epochY epochR
    rw [he] at epochR
    omega
  -- The blocks of the epoch fit its slots.
  have blocksLe : toZ.blockCount ≤ slots := by
    simpa only [epochZ, ← he, Nat.add_sub_cancel_left, Nat.one_mul] using
      toZ.blockCount_le_epochs slotsPos
  -- The largest effective balances are at most the largest of the fork.
  have capLe : ∀ v : Validator, (maxEffectiveBalanceAtFork preset F v).toNat ≤ capMax := by
    intro v
    by_cases electra : .pectra ≤ F
    · simp only [capMax, electra, ↓reduceIte, maxEffectiveBalanceAtFork,
        getMaxEffectiveBalance]
      split
      · exact Nat.le_refl _
      · exact UInt64.le_iff_toNat_le.mp caps.compounding
    · simp only [capMax, electra, ↓reduceIte, maxEffectiveBalanceAtFork, Nat.le_refl]
  have cappedR := history.effectiveBalance_capped genesis caps
  -- The crossing of each validator.
  obtain ⟨cross, crossEq⟩ : ∃ f : ℕ → ℕ, ∀ i, f i = (if effective i < cap i then
      (if effective i + preset.upwardBand < actual i + slashBack i + syncP i + credit i then
        actual i + slashBack i + syncP i + credit i - effective i else 0)
      else (if preset.upwardBand < credit i then credit i else 0)) := ⟨_, fun _ => rfl⟩
  have crossingEq : crossing = ∑ i ∈ positions with upcoming i, cross i := by
    simp only [crossing, crossEq]
  -- The rise of each validator active in the next epoch.
  have each : ∀ i ∈ positions, upcoming i = true →
      effectiveAt y i - effective i ≤ capMax - effective i ∧
      -- The bounds below hold off the recipients of block deposits.
      (dep (UInt64.ofNat i) = 0 → UInt64.ofNat i ∉ debitedKeys →
        effectiveAt y i - effective i ≤ cross i +
        (if pc (UInt64.ofNat i) + (pd i + cs i) = 0 then 0
          else preset.upwardBand) + (pc (UInt64.ofNat i) + (pd i + cs i))) ∧
      (dep (UInt64.ofNat i) = 0 → UInt64.ofNat i ∈ debitedKeys →
        effectiveAt y i - effective i ≤ preset.upwardBand +
        credit i + (pc (UInt64.ofNat i) + (pd i + cs i))) := by
    intro i member up
    have inside := insideU i up
    have idx := toIdx i inside
    obtain ⟨vR, readR⟩ : ∃ v, r.validators.data[i]? = some v :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    obtain ⟨vZ, readZ⟩ : ∃ v, zs.validators.data[i]? = some v :=
      ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le inside growsZ)⟩
    have effR : effective i = vR.effectiveBalance.toNat := by
      rw [effPR i inside]; simp [effectiveAt, readR]
    have effZ : vZ.effectiveBalance.toNat = vR.effectiveBalance.toNat := by
      have := effZR i inside
      simpa [effectiveAt, readZ, readR] using this
    have insideZ' : i < z'.state.validators.data.size :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le inside growsZ)
        (Run.nil.snoc (.slot edge)).validators_size_le
    have yEff : effectiveAt y i = effectiveAt z' i :=
      fromZ'.effectiveKept_of_same_epoch z'Epoch.symm i insideZ'
    have upd := updateBound i vZ readZ
    rw [← yEff, effZ, ← effR] at upd
    -- The balance at the update.
    have balChain : actualBalanceAt ⟨F, beforeState⟩ i ≤
        actualBalanceAt ⟨F, zs⟩ i + flagP i + (0 + pd i + cs i) := pendingBound i inside
    -- The branch of `y` inside the epoch.
    have upI := upS (UInt64.ofNat i)
    rw [idx, syncZeq i inside] at upI
    have blocksI : blocksZ * sync i ≤ slots * sync i := Nat.mul_le_mul_right _ blocksLe
    have convI : (maxEffectiveBalanceAtFork preset F vZ).toNat ≠
        (maxEffectiveBalanceAtFork preset F vR).toNat →
        actualBalanceAt ⟨F, zs⟩ i ≤ preset.MIN_ACTIVATION_BALANCE.toNat + blocksZ * sync i +
          pc (UInt64.ofNat i) + dep (UInt64.ofNat i) := by
      intro differ
      have := converted (UInt64.ofNat i) vR vZ (by rw [idx]; exact readR) (by rw [idx]; exact readZ)
        (fun same => differ (by rw [same]))
      rw [idx, syncZeq i inside] at this
      exact this
    have actI : (maxEffectiveBalanceAtFork preset F vR).toNat ≤ effective i →
        (maxEffectiveBalanceAtFork preset F vZ).toNat ≠
          (maxEffectiveBalanceAtFork preset F vR).toNat →
        preset.MIN_ACTIVATION_BALANCE.toNat ≤ effective i := by
      intro le differ
      -- Before Electra the largest effective balance is the same for every validator.
      by_cases electra : .pectra ≤ F
      swap
      · simp only [maxEffectiveBalanceAtFork, electra, ↓reduceIte, ne_eq,
          not_true_eq_false] at differ
      have low : preset.MIN_ACTIVATION_BALANCE.toNat ≤
          (maxEffectiveBalanceAtFork preset F vR).toNat := by
        simp only [maxEffectiveBalanceAtFork, electra, ↓reduceIte, getMaxEffectiveBalance]
        split
        · exact UInt64.le_iff_toNat_le.mp caps.compounding
        · exact Nat.le_refl _
      omega
    have one := rise_one (EB := effective i) (effY := effectiveAt y i)
      (band := preset.upwardBand) (bal := actualBalanceAt ⟨F, beforeState⟩ i)
      (aZ := actualBalanceAt ⟨F, zs⟩ i) (aR := actualBalanceAt ⟨F, r⟩ i) (aP := actual i)
      (flag := flagP i) (extra := 0 + pd i + cs i) (blocksSync := blocksZ * sync i)
      (slotsSync := slots * sync i) (pc := pc (UInt64.ofNat i)) (dep := dep (UInt64.ofNat i))
      (slashBack := slashBack i) (nSync := syncP i)
      (capR := (maxEffectiveBalanceAtFork preset F vR).toNat)
      (capZ := (maxEffectiveBalanceAtFork preset F vZ).toNat) (capP := cap i)
      (minAct := preset.MIN_ACTIVATION_BALANCE.toNat) upd balChain upI blocksI convI actI
    have capRle : vR.effectiveBalance.toNat ≤ (maxEffectiveBalanceAtFork preset F vR).toNat :=
      UInt64.le_iff_toNat_le.mp (cappedR vR (Array.mem_of_getElem? readR))
    refine ⟨?_, ?_, ?_⟩
    · have := capLe vZ
      have := capLe vR
      dsimp only at upd
      rw [effR] at upd
      apply Nat.sub_le_sub_right
      rcases upd with low | ⟨-, -, high⟩ <;> omega
    · intro noDep absent
      rw [noDep] at one
      have nondebited := offDebited (UInt64.ofNat i) absent
      rw [idx] at nondebited
      obtain ⟨later, readP, sameCap⟩ :=
        capsKept (UInt64.ofNat i) vR absent (by rw [idx]; exact readR)
      rw [idx] at readP
      have capEq : (maxEffectiveBalanceAtFork preset F vR).toNat = cap i := by
        simp only [cap, validator, state, readP, Option.map_some, Option.getD_some]
        rw [sameCap]
      have bound := one.1 nondebited capEq
      rw [crossEq, creditEq]
      simp only [Nat.zero_add, Nat.add_zero] at bound ⊢
      exact bound
    · intro noDep present
      rw [noDep] at one
      have debitedI : effective i < (maxEffectiveBalanceAtFork preset F vR).toNat →
          actualBalanceAt ⟨F, r⟩ i ≤ effective i + preset.upwardBand := by
        intro below
        obtain ⟨balance, readBal⟩ : ∃ b, r.balances.data[i]? = some b :=
          ⟨_, Array.getElem?_eq_getElem (by rw [invR.balancesMatch]; exact inside)⟩
        have hys := hysteresis.up i vR balance readR readBal
          (UInt64.lt_iff_toNat_lt.mpr (by rw [← effR]; exact below))
        simp only [actualBalanceAt, readBal, Option.map_some, Option.getD_some]
        rw [effR]
        exact hys
      have bound := one.2 debitedI
      rw [creditEq]
      simp only [Nat.zero_add, Nat.add_zero] at bound ⊢
      exact bound
  -- The recipients of the proposer credits fit the proposers.
  have inKeys : ∀ i, 0 < pc (UInt64.ofNat i) → UInt64.ofNat i ∈ proposerKeys := by
    intro i positive
    by_contra absent
    rw [pcOff _ absent] at positive
    exact Nat.lt_irrefl 0 positive
  have recipsCard : (proposerKeys.image UInt64.toNat).card ≤ slots := by
    have card := Finset.card_image_le (s := proposerKeys) (f := UInt64.toNat)
    have blocksBound : proposerKeys.card ≤ blocksZ := propCard.trans (by split <;> omega)
    simp only [blocksZ] at blocksBound
    omega
  -- The validators slashed on the branch of `y` are among those that `P` can slash.
  have farE : e.toNat < FAR_FUTURE_EPOCH.toNat := by
    have farNat : FAR_FUTURE_EPOCH.toNat = 18446744073709551615 := rfl
    omega
  have wbLe : (∑ v ∈ slashedNow, effectiveZ v.toNat) / pZ.WHISTLEBLOWER_REWARD_QUOTIENT.toNat ≤
      whistleblower := by
    apply Nat.div_le_div_right
    have inR : ∀ v ∈ slashedNow, v.toNat < r.validators.data.size := by
      intro v member
      obtain ⟨-, -, vR, readR, -⟩ := slashedFacts v member
      exact (Array.getElem?_eq_some_iff.mp readR).1
    calc ∑ v ∈ slashedNow, effectiveZ v.toNat = ∑ v ∈ slashedNow, effective v.toNat := by
          refine Finset.sum_congr rfl fun v member => ?_
          simp only [effectiveZ, stateZ]
          rw [show balanceAt zs v.toNat = effectiveAt ⟨F, zs⟩ v.toNat from rfl,
            effZR _ (inR v member), ← effPR _ (inR v member)]
      _ = ∑ i ∈ slashedNow.image UInt64.toNat, effective i :=
          (Finset.sum_image fun a _ b _ same => UInt64.toNat_inj.mp same).symm
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset
          intro i member
          obtain ⟨v, vMem, rfl⟩ := Finset.mem_image.mp member
          obtain ⟨-, -, vR, readR, activated, live⟩ := slashedFacts v vMem
          have insideR := (Array.getElem?_eq_some_iff.mp readR).1
          obtain ⟨wq, readQ, life⟩ := (tailP.registryLifecycle (.inl early)).validators _ vR readR
          have activatedNat := UInt64.le_iff_toNat_le.mp activated
          rw [he] at activatedNat
          have activationSame : wq.activationEpoch = vR.activationEpoch :=
            life.activationEpoch (fun far => by
              rw [far] at activatedNat
              omega)
          have wdLater : e < wq.withdrawableEpoch := by
            rw [he] at live
            by_cases exited : vR.exitEpoch = FAR_FUTURE_EPOCH
            · have activeR : isActiveAt r e v.toNat = true := by
                apply isActiveAt_eq_true_iff.mpr
                refine ⟨vR, readR, ?_⟩
                simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨by rw [← he]; exact activated, ?_⟩
                rw [exited]
                exact UInt64.lt_iff_toNat_lt.mpr farE
              rw [← activeP e fixedNow] at activeR
              obtain ⟨w', read', active'⟩ := isActiveAt_eq_true_iff.mp activeR
              rw [readQ, Option.some.injEq] at read'
              subst w'
              simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active'
              exact UInt64.lt_of_lt_of_le active'.2
                (invP.exitsOrdered wq (Array.mem_of_getElem? readQ))
            · exact UInt64.lt_of_lt_of_le live (wdP _ vR wq readR readQ exited).1
          simp only [Finset.mem_filter, positions, Finset.mem_range, validator, state, readQ,
            Option.any_some, Bool.and_eq_true, decide_eq_true_eq, epoch, epochP]
          refine ⟨Nat.lt_of_lt_of_le insideR growsP, ?_, wdLater⟩
          rw [activationSame, ← he]
          exact activated
  -- The proposer credits of the upcoming validators are among those of the credited keys.
  have pcSum : ∑ i ∈ positions with upcoming i, pc (UInt64.ofNat i) ≤
      ∑ v ∈ creditedKeys, pc v := by
    rw [← Finset.sum_image (f := pc) (fun a member b member' same => by
      have ia := toIdx a (insideU a (Finset.mem_filter.mp member).2)
      have ib := toIdx b (insideU b (Finset.mem_filter.mp member').2)
      rw [← ia, ← ib, same])]
    apply Finset.sum_le_sum_of_ne_zero
    intro v _ nonzero
    rw [credSplit]
    apply Finset.mem_union_left
    by_contra absent
    exact nonzero (pcOff v absent)
  -- The transfers of the upcoming validators.
  have transferLe : ∑ i ∈ positions with upcoming i,
      (pc (UInt64.ofNat i) + (pd i + cs i)) ≤ transfers := by
    simp only [Finset.sum_add_distrib]
    have pcBound := pcSum.trans pcSlashed
    rw [recentZeq, syncProposerZeq] at pcBound
    have := wbLe
    simp only [transfers, proposerCredit]
    omega
  -- Put the rises together.
  have eachSum : ∀ i ∈ positions.filter (fun i => upcoming i = true),
      i ∉ depositKeys.image UInt64.toNat →
      effectiveAt y i - effective i ≤ cross i +
        (if i ∈ (positions.filter (fun i => upcoming i = true)).filter
            (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i))
          then preset.upwardBand else 0) +
        (if i ∈ debitedKeys.image UInt64.toNat then preset.upwardBand + creditMax else 0) +
        (pc (UInt64.ofNat i) + (pd i + cs i)) := by
    intro i memberU notDeposited
    obtain ⟨member, up⟩ := Finset.mem_filter.mp memberU
    have idx := toIdx i (insideU i up)
    have noDep : dep (UInt64.ofNat i) = 0 :=
      depOff _ fun inKeys => notDeposited (Finset.mem_image.mpr ⟨_, inKeys, idx⟩)
    obtain ⟨-, offBound', onBound'⟩ := each i member up
    have offBound := offBound' noDep
    have onBound := onBound' noDep
    by_cases debitedI : UInt64.ofNat i ∈ debitedKeys
    · have inD : i ∈ debitedKeys.image UInt64.toNat := Finset.mem_image.mpr ⟨_, debitedI, idx⟩
      have creditLe : credit i ≤ creditMax := by
        have := Finset.le_sup (f := fun i => if upcoming i = true then credit i else 0) member
        simp only [up, ↓reduceIte] at this
        exact this
      have := onBound debitedI
      simp only [inD, ↓reduceIte]
      split <;> omega
    · have := offBound debitedI
      by_cases zero : pc (UInt64.ofNat i) + (pd i + cs i) = 0
      · simp only [zero, Nat.add_zero, ↓reduceIte] at this
        split <;> split <;> omega
      · have inA : i ∈ (positions.filter (fun i => upcoming i = true)).filter
            (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i)) :=
          Finset.mem_filter.mpr ⟨memberU, Nat.pos_of_ne_zero zero⟩
        simp only [zero, ↓reduceIte, inA] at this ⊢
        split <;> omega
  have sumBound := rise_sum (capMax := capMax) eachSum fun i memberU _ =>
    ((each i (Finset.mem_filter.mp memberU).1 (Finset.mem_filter.mp memberU).2).1).trans
      (Nat.sub_le _ _)
  -- The recipients of transfers and the debited validators.
  have cardA : (positions.filter (fun i => upcoming i = true) ∩
      (positions.filter (fun i => upcoming i = true)).filter
        (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i))).card ≤ recipients := by
    have sub : positions.filter (fun i => upcoming i = true) ∩
        (positions.filter (fun i => upcoming i = true)).filter
          (fun i => 0 < pc (UInt64.ofNat i) + (pd i + cs i)) ⊆
        proposerKeys.image UInt64.toNat ∪ pdKeys ∪ csKeys := by
      intro i member
      obtain ⟨memberU, memberA⟩ := Finset.mem_inter.mp member
      obtain ⟨member', up⟩ := Finset.mem_filter.mp memberU
      have positive := (Finset.mem_filter.mp memberA).2
      simp only [Finset.mem_union]
      by_cases first : 0 < pc (UInt64.ofNat i)
      · exact .inl (.inl (Finset.mem_image.mpr ⟨_, inKeys i first, toIdx i (insideU i up)⟩))
      · by_cases second : 0 < pd i
        · left; right
          by_contra absent
          rw [pdOff i absent] at second
          exact Nat.lt_irrefl 0 second
        · right
          by_contra absent
          rw [csOff i absent] at positive
          omega
    refine (Finset.card_le_card sub).trans ?_
    have union := Finset.card_union_le (proposerKeys.image UInt64.toNat ∪ pdKeys) csKeys
    have union' := Finset.card_union_le (proposerKeys.image UInt64.toNat) pdKeys
    -- The proposers cover the blocks of the epoch, and before Altair the includers.
    by_cases altair : .altair ≤ F <;>
      simp only [recipients, proposers, altair, ↓reduceIte] at pdCard ⊢ <;> omega
  have cardD : (positions.filter (fun i => upcoming i = true) ∩
      debitedKeys.image UInt64.toNat).card ≤ debited :=
    (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_image_le.trans debitedCard)
  -- The recipients of block deposits fit the deposits of the blocks, none from Electra.
  have cardB : (positions.filter (fun i => upcoming i = true) ∩
      depositKeys.image UInt64.toNat).card * capMax ≤ depositGain := by
    have card : (positions.filter (fun i => upcoming i = true) ∩
        depositKeys.image UInt64.toNat).card ≤ depositKeys.card :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
    by_cases electra : .pectra ≤ F
    · have zero : blockDepositsZ = 0 := by
        simp only [blockDepositsZ, electra, ↓reduceIte]
        split <;> rfl
      have : depositKeys.card = 0 := by omega
      simp only [depositGain, electra, ↓reduceIte]
      rw [Nat.le_zero, Nat.mul_eq_zero]
      exact .inl (by omega)
    · have few : blockDepositsZ ≤ slots * preset.MAX_DEPOSITS.toNat := by
        simp only [blockDepositsZ, electra, ↓reduceIte]
        split
        · refine (Nat.min_le_left _ _).trans ?_
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_right _ blocksLe
        · exact Nat.zero_le _
      simp only [depositGain, depositRecipients, electra, ↓reduceIte]
      exact Nat.mul_le_mul_right _ (by omega)
  refine le_min ?_ ?_
  · exact Finset.sum_le_sum fun i memberU =>
      (each i (Finset.mem_filter.mp memberU).1 (Finset.mem_filter.mp memberU).2).1
  · refine sumBound.trans ?_
    rw [crossingEq]
    have one := Nat.mul_le_mul_right preset.upwardBand cardA
    have two := Nat.mul_le_mul_right preset.upwardBand cardD
    have three := Nat.mul_le_mul_right creditMax cardD
    rw [Nat.mul_add, Nat.add_mul]
    omega

end EthLib.Consensus
