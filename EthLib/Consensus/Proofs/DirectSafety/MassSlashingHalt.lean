module

public import EthLib.Consensus.Proofs.DirectSafety.Fields
public import EthLib.Consensus.Proofs.DirectSafety.IntervalBounds
public import EthLib.Consensus.Proofs.DirectSafety.MassSlashing
public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.Trace
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Transition.BalanceCappedBlock
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.Transition.EpochReads
import EthLib.Consensus.Proofs.Transition.FfgJustification
import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.RegistryOutcomes
import EthLib.Consensus.Proofs.Transition.SlashedExit
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.TargetUpgrades
import Mathlib.Tactic.Linarith

/-!
# Mass slashing justification halt

On Electra and Fulu, a mass slashing keeps mainnet from justifying a new checkpoint for a week.

Slashed validators stay in the active balance until exit, while [EIP-7251] caps exits at 256 ETH.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#specification
-/

set_option autoImplicit false

namespace EthLib.Consensus.DirectSafety

section PartialWithdrawalReset
open EthLib EthLib.Base EthLib.Consensus

variable {preset : Preset}

/-- An amount that leaves the activation balance in the balance left keeps it in the balance.

The withdrawal leaves the total of a validator unchanged, or it leaves its balance at least that.
-/
private theorem appendWithdrawal_reset {fork : Fork} {state : BeaconState preset fork}
    {index : ValidatorIndex} {balance : Nat}
    -- The balance of the validator at `index` is `balance`, or 0 when it has none.
    (found : ((state.balances.data[index.toNat]?).map (·.toNat)).getD 0 = balance)
    {prior withdrawals after : Array Withdrawal} {next next' : WithdrawalIndex}
    {target : ValidatorIndex} {address : ExecutionAddress} {amount left : Gwei}
    -- Remaining balance of `target` after prior and current withdrawals.
    (leftOk : getBalanceAfterWithdrawals state target (prior ++ withdrawals) = .ok left)
    -- The appended amount leaves at least `MIN_ACTIVATION_BALANCE`.
    (small : amount.toNat + preset.MIN_ACTIVATION_BALANCE.toNat ≤ left.toNat)
    -- Appending the withdrawal succeeds.
    (computed : appendWithdrawal withdrawals next target address amount = .ok (after, next')) :
    -- The total withdrawn from `index` is unchanged, or leaves at least `MIN_ACTIVATION_BALANCE`.
    withdrawnFrom (prior ++ after) index = withdrawnFrom (prior ++ withdrawals) index ∨
      preset.MIN_ACTIVATION_BALANCE.toNat + withdrawnFrom (prior ++ after) index ≤
        balance := by
  simp only [appendWithdrawal, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at computed
  obtain ⟨_, _, rfl, rfl⟩ := computed
  rw [Array.append_push, withdrawnFrom_push]
  split
  · rename_i same
    subst same
    obtain ⟨_, read, sum⟩ := getBalanceAfterWithdrawals_ok leftOk
    rw [read, Option.map_some, Option.getD_some] at found
    subst found
    refine .inr ?_
    dsimp only
    omega
  · exact .inl (by simp)

/-- The loop of the queued partial withdrawals leaves the activation balance to a validator it pays.

The total of the validator stays at that of the prior withdrawals.

Otherwise the balance less the total stays at least `MIN_ACTIVATION_BALANCE`. -/
private theorem getPendingPartialWithdrawals_loop_reset {fork : Fork}
    {state : BeaconState preset fork} {prior : Array Withdrawal} {epoch : Epoch} {limit : Nat}
    {index : ValidatorIndex} {balance : Nat}
    -- The balance of the validator at `index` is `balance`, or 0 when it has none.
    (found : ((state.balances.data[index.toNat]?).map (·.toNat)).getD 0 = balance) :
    -- For each rest of the queue, withdrawals so far, next index and count of processed entries:
    ∀ (queue : List PendingPartialWithdrawal) (withdrawals : Array Withdrawal)
      (next : WithdrawalIndex) (processed : Nat)
      {result : WithdrawalsPart},
    -- The withdrawals so far pay it nothing, or leave it at least `MIN_ACTIVATION_BALANCE`.
    (withdrawnFrom (prior ++ withdrawals) index = withdrawnFrom prior index ∨
      preset.MIN_ACTIVATION_BALANCE.toNat + withdrawnFrom (prior ++ withdrawals) index ≤
        balance) →
    -- The loop gives `result`.
    getPendingPartialWithdrawals.loop state prior epoch limit queue withdrawals next processed =
      .ok result →
    -- The result pays it nothing more, or leaves it at least `MIN_ACTIVATION_BALANCE`.
    withdrawnFrom (prior ++ result.withdrawals) index = withdrawnFrom prior index ∨
      preset.MIN_ACTIVATION_BALANCE.toNat + withdrawnFrom (prior ++ result.withdrawals) index ≤
        balance
  | [], _, _, _, _, holds, computed => by
    simp only [getPendingPartialWithdrawals.loop, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds
  | pending :: rest, _, _, _, _, holds, computed => by
    simp only [getPendingPartialWithdrawals.loop] at computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact holds
    · simp only [bind_ok_iff] at computed
      obtain ⟨_, _, left, leftOk, computed⟩ := computed
      split at computed
      · rename_i eligible
        simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨⟨appended, following⟩, appendedOk, rest'⟩ := computed
        simp only [isEligibleForPartialWithdrawals, Bool.and_eq_true, decide_eq_true_eq]
          at eligible
        -- The amount is at most the balance left less `MIN_ACTIVATION_BALANCE`.
        have small : (min (left - preset.MIN_ACTIVATION_BALANCE) pending.amount).toNat +
            preset.MIN_ACTIVATION_BALANCE.toNat ≤ left.toNat := by
          have lt := UInt64.lt_iff_toNat_lt.mp eligible.2
          have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt eligible.2)
          have le : (min (left - preset.MIN_ACTIVATION_BALANCE) pending.amount).toNat ≤
              (left - preset.MIN_ACTIVATION_BALANCE).toNat := by
            rw [UInt64.min_def]
            split
            · exact Nat.le_refl _
            · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp ‹_›))
          omega
        refine getPendingPartialWithdrawals_loop_reset found rest _ _ _ ?_ rest'
        rcases appendWithdrawal_reset found (liftAccessor_ok.mp leftOk) small appendedOk with
          same | reset
        · rwa [same]
        · exact .inr reset
      · exact getPendingPartialWithdrawals_loop_reset found rest _ _ _ holds computed

/-- A validator that the queued partial withdrawals pay keeps `MIN_ACTIVATION_BALANCE`.

The prior withdrawals do not pay the validator.

Either the queue pays it nothing, or its balance less what the queue pays is at least that. -/
private theorem getPendingPartialWithdrawals_reset {fork : Fork} {state : BeaconState preset fork}
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {next : WithdrawalIndex} {prior : Array Withdrawal} {result : WithdrawalsPart}
    -- The queue, after the withdrawals `prior`, gives `result`.
    (computed : getPendingPartialWithdrawals state electra next prior = .ok result)
    {index : ValidatorIndex} {balance : Nat}
    -- The balance of the validator at `index` is `balance`, or 0 when it has none.
    (found : ((state.balances.data[index.toNat]?).map (·.toNat)).getD 0 = balance)
    -- The withdrawals `prior` pay it nothing.
    (apart : withdrawnFrom prior index = 0) :
    -- The result pays it nothing, or leaves it at least `MIN_ACTIVATION_BALANCE`.
    withdrawnFrom result.withdrawals index = 0 ∨
      preset.MIN_ACTIVATION_BALANCE.toNat + withdrawnFrom result.withdrawals index ≤ balance := by
  unfold getPendingPartialWithdrawals at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  have holds := getPendingPartialWithdrawals_loop_reset (prior := prior) found _ _ _ _
    (.inl (by simp)) computed
  -- The prior withdrawals pay nothing to the validator.
  have split : ∀ r : Array Withdrawal,
      withdrawnFrom (prior ++ r) index = withdrawnFrom r index := by
    intro r
    unfold withdrawnFrom at apart ⊢
    simp only [Array.toList_append, List.filter_append, List.map_append, List.sum_append]
    omega
  rw [split, apart] at holds
  exact holds


end PartialWithdrawalReset

namespace Floor

section
open EthLib EthLib.Base EthLib.Consensus BlockLedger EpochStage
open EthLib.Consensus renaming ValidatorIndex → VI, EffectiveKept → EK, actualBalanceAt → bAt,
  effectiveAt → eAt, getCurrentEpoch → ce, BalancesMatch → BM, slashedFlagAt → sF, parameters → pm,
  effectiveKept_data → eD, slashingsSum → sS, activeBalanceTotal → aT, BalanceNotLowered → NL
open EthLib.Base renaming bind_ok_iff → bk
open UInt64 renaming le_iff_toNat_le → leN, lt_iff_toNat_lt → ltN
open Array renaming getElem?_eq_some_iff → gS, getElem?_eq_getElem → gG

private abbrev BS := BeaconState .mainnet
private abbrev FS := ForkedBeaconState .mainnet

variable {config : Config} {checks : SignatureChecks} {fork : Fork}
  {s t u : BS fork} {n : VI} {i : ℕ} {v : Validator}

private abbrev bal (s : BS fork) (n : VI) := bAt ⟨fork, s⟩ n.toNat
private abbrev top := Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat
private def J (s : BS fork) (n : VI) : ℕ :=
  if sF s n.toNat = some true then 0 else
    eAt ⟨fork, s⟩ n.toNat / (pm .mainnet fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat

/-- The balance up to `MIN_ACTIVATION_BALANCE` falls by at most one initial penalty. -/
private def R (n : VI) (s t : BS fork) : Prop :=
  n.toNat < s.validators.data.size → BM s → n.toNat < t.validators.data.size ∧ BM t ∧
    J t n ≤ J s n ∧ min (bal s n) top + J t n ≤ bal t n + J s n

private theorem R.refl (s : BS fork) : R n s s := fun a b => ⟨a, b, le_rfl, by omega⟩

private theorem R.trans (x : R n s t) (y : R n t u) : R n s u := fun a b => by
  obtain ⟨a, b, c, d⟩ := x a b
  obtain ⟨a, b, e, f⟩ := y a b
  exact ⟨a, b, by omega, by omega⟩

private theorem R.mk (f : Frame s t) (e : EK s t) (h : BM s → n.toNat < s.validators.data.size →
    min (bal s n) top ≤ bal t n ∨ J t n = 0 ∧
      min (bal s n) top ≤ bal t n + J s n) : R n s t := fun a b => by
  have l := a.trans_le f.registryGrows
  have c : J t n ≤ J s n := by
    have g := f.slashed n.toNat _ _ (gG a) (gG l)
    simp only [J, sF, gG a, gG l, e _ a, Option.map_some, Option.some.injEq]
    split <;> simp_all
  exact ⟨l, f.balancesMatch b, c, by have := h b a; omega⟩

private theorem low {c : Finset VI} {o z : VI → ℕ} (l : Ledger s t ∅ c 0 o z) :
    min (bal s n) top ≤ bal t n + z n := by
  by_cases c : n ∈ c
  · simpa using l.lowered n c (by simp)
  · exact (min_le_left _ _).trans (l.down n (by simp) c)

private theorem lg {c : Finset VI} {o : VI → ℕ}
    (f : Frame s t) (e : EK s t) (l : Ledger s t ∅ c 0 o 0) :
    R n s t := .mk f e fun _ _ => .inl (low l)

private theorem ops {b : BeaconBlockBody .mainnet fork} {p : Slot}
    (ok : processOperations config checks s b p = .ok t) : R n s t := by
  obtain ⟨_, x, y⟩ := processOperations_parts_of (R n) (R n) R.refl R.trans
    (fun ok => .mk (frame_processProposerSlashing ok).toFrame (effectiveKept_proposerSlashing ok)
      fun _ _ => by
        obtain ⟨_, i, v, -, f, g, ⟨w, k, m⟩, l, -⟩ := ledger_processProposerSlashing ok
        have l := low (n := n) l
        by_cases c : n = i
        · subst c
          exact .inr ⟨by simp [J, sF, k, m], by simpa [J, sF, eAt, f, g] using l⟩
        · exact .inl (by simpa [c] using l))
    (fun ok => .mk (frame_processAttesterSlashing ok).toFrame (effectiveKept_attesterSlashing ok)
      fun _ _ => by
        obtain ⟨_, i, -, h, -, l⟩ := ledger_processAttesterSlashing ok
        have l := low (n := n) l
        by_cases c : n ∈ i
        · obtain ⟨v, w, f, g, k, m⟩ := h n c
          exact .inr ⟨by simp [J, sF, k, m], by simpa [J, sF, eAt, c, f, g] using l⟩
        · exact .inl (by simpa [c] using l))
    (fun ok => .mk (frame_processAttestation ok)
        (eD (congrArg (·.data) (processAttestation_registry ok).1)) fun m i => by
      obtain ⟨w, k, l⟩ := balanceRises_processAttestation ok n.toNat _ (gG (m ▸ i))
      exact .inl ((min_le_left _ _).trans (by simpa [bAt, k, gG (m ▸ i)] using leN.mp l)))
    R.refl R.trans
    (fun ok a m => lg (frame_processDeposit ok).toFrame (effectiveKept_processDeposit ok)
      (ledger_processDeposit m ok).choose_spec.choose_spec.1 a m)
    (fun ok => lg (frame_processVoluntaryExit ok).toFrame (effectiveKept_voluntaryExit ok)
      (ledger_processVoluntaryExit ok))
    (fun ok => lg (frame_processBlsToExecutionChange ok).toFrame (effectiveKept_blsChange ok)
      (ledger_processBlsToExecutionChange ok))
    (fun ok => lg (frame_processExecutionRequests ok).toFrame (effectiveKept_requests ok)
      (ledger_processExecutionRequests ok).choose_spec.1) ok
  exact x.trans y

private def A (n : VI) (s : BS fork) : Prop :=
  s.validators.data.size ≤ 2 ^ 40 ∧
    ∀ v, s.validators.data[n.toNat]? = some v → ce s < v.withdrawableEpoch

private theorem paid (el : .pectra ≤ fork) {be : .bellatrix ≤ fork}
    {e : ExecutionEngine .mainnet fork} {b : BeaconBlockBody .mainnet fork}
    (ok : processBlockExecution config checks e s b be = .ok t) (a : A n s) : R n s t := by
  refine .mk (frame_processBlockExecution ok).toFrame
    (eD (congrArg (·.data) (processBlockExecution_validators ok))) fun m i => .inl ?_
  obtain ⟨run, rfl⟩ := processBlockExecution_ok ok
  change _ ≤ bal run.withdrawn n
  rcases processWithdrawals_balance_any_fork (run.withdrawnOk (Nat.le_trans (by decide) el)) with
    ⟨-, e⟩ | ⟨x, xO, h⟩
  · rw [e]; exact min_le_left _ _
  generalize run.withdrawn = t at h ⊢
  obtain ⟨v, f⟩ : ∃ v, s.validators.data[n.toNat]? = some v := ⟨_, gG i⟩
  obtain ⟨z, g⟩ : ∃ z, s.balances.data[n.toNat]? = some z := ⟨_, gG (m ▸ i)⟩
  have nb := isBuilderIndex_eq_false_of_lt (i.trans_le a.1)
  obtain ⟨-, h⟩ := h (.inr nb) g
  have cap : top ≤ (maxEffectiveBalanceAtFork .mainnet fork v).toNat := by
    simp only [maxEffectiveBalanceAtFork, el, ↓reduceIte, getMaxEffectiveBalance]
    split
    exacts [leN.mp CapOrder.mainnet.compounding, le_rfl]
  suffices q : ∃ q, (withdrawnFrom q n = 0 ∨ top + withdrawnFrom q n ≤ z.toNat) ∧
      min (z.toNat - withdrawnFrom q n) (maxEffectiveBalanceAtFork .mainnet fork v).toNat ≤
        z.toNat - withdrawnFrom x.withdrawals n by
    obtain ⟨q, w, l⟩ := q
    cases k : t.balances.data[n.toNat]? <;> simp [k] at h
    simp only [bAt, g, k, Option.map_some, Option.getD_some, h]
    omega
  by_cases gl : .glamsterdam ≤ fork
  · obtain ⟨b, _, _, q, _, _, bO, qO, l⟩ :=
      getExpectedWithdrawals_sweep_floor_builders gl xO a.1 f (a.2 _ f) g
    refine ⟨q, getPendingPartialWithdrawals_reset qO (by simp [g]) (withdrawnFrom_of_allBuilders
      (fun w k => ?_) nb), l⟩
    obtain ⟨_, -, e, -⟩ := getBuilderWithdrawals_pays bO w k
    rw [e, isBuilderIndex_convertBuilderIndexToValidatorIndex]
  · obtain ⟨q, _, qO, l⟩ :=
      getExpectedWithdrawals_sweep_floor (Nat.lt_of_not_le gl) xO f (a.2 _ f) g
    simp only [el, ↓reduceDIte] at qO
    exact ⟨q, getPendingPartialWithdrawals_reset qO (by simp [g]) (by simp [withdrawnFrom]), l⟩
end

section
open EthLib EthLib.Base EthLib.Consensus BlockLedger EpochStage
open EthLib.Consensus renaming ValidatorIndex → VI, EffectiveKept → EK, actualBalanceAt → bAt,
  effectiveAt → eAt, getCurrentEpoch → ce, BalancesMatch → BM, slashedFlagAt → sF, parameters → pm,
  effectiveKept_data → eD, slashingsSum → sS, activeBalanceTotal → aT, BalanceNotLowered → NL
open EthLib.Base renaming bind_ok_iff → bk
open UInt64 renaming le_iff_toNat_le → leN, lt_iff_toNat_lt → ltN
open Array renaming getElem?_eq_some_iff → gS, getElem?_eq_getElem → gG
variable {checks : SignatureChecks} {fork : Fork}
  {s t u : BS fork} {n : VI} {i : ℕ} {v : Validator} {b x : UInt64}

private theorem score {al : .altair ≤ fork} (hx : (s.inactivityScores al).data[i]? = some x)
    (ok : processInactivityUpdates .mainnet s al = .ok t) :
    ∃ y, (t.inactivityScores al).data[i]? = some y ∧ y.toNat ≤ x.toNat + 4 := by
  by_cases g : ce s = GENESIS_EPOCH
  · rw [processInactivityUpdates_genesis al g] at ok
    cases ok
    exact ⟨x, hx, by omega⟩
  obtain ⟨l, -, keep, upd⟩ := processInactivityUpdates_scores g ok
  by_cases m : ∃ j ∈ l, j.toNat = i
  · obtain ⟨j, m, rfl⟩ := m
    obtain ⟨_, k, a, y, _, kO, rd, rd', val⟩ := upd j m
    cases rd.symm.trans hx
    refine ⟨y, rd', ?_⟩
    rw [val]
    have : Config.mainnet.INACTIVITY_SCORE_BIAS.toNat = 4 := rfl
    split <;> omega
  · exact ⟨x, by rwa [keep i fun j h e => m ⟨j, h, e⟩], by omega⟩

/-- With 1 million ETH active: 40,480 Gwei for the votes, and the leak penalty of the score. -/
private theorem rewards {al : .altair ≤ fork} (el : .bellatrix ≤ fork) (ix : s.RegistryIndexable)
    (fv : s.validators.data[i]? = some v) (hb : s.balances.data[i]? = some b)
    (sc : (s.inactivityScores al).data[i]? = some x) (li : v.effectiveBalance.toNat ≤ 32000000000)
    (st : 1000000000000000 ≤ aT s) (ok : processRewardsAndPenalties .mainnet s = .ok t) :
    ∃ r, t.balances.data[i]? = some r ∧
      b.toNat ≤ r.toNat + 40480 + 32000000000 * x.toNat / 67108864 := by
  by_cases g : ce s = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis .mainnet g] at ok
    cases ok
    exact ⟨b, hb, by omega⟩
  obtain ⟨ins, atV⟩ := Array.getElem?_eq_some_iff.mp fv
  obtain ⟨fl, n, r, flO, nO, atR, eq⟩ :=
    processRewardsAndPenalties_balance_unpaid_of_altair al g ins hb ok
  rw [show List.finRange PARTICIPATION_FLAG_WEIGHTS.length =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] by decide] at flO
  simp only [List.mapM_cons, List.mapM_nil, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at flO
  obtain ⟨x', xO, _, ⟨y, yO, _, ⟨z, zO, _, rfl, rfl⟩, rfl⟩, rfl⟩ := flO
  obtain ⟨_, _, T, _, _, tO, -⟩ :=
    getFlagIndexDeltas_getD ix (rewards := x'.1) (penalties := x'.2) xO
  refine ⟨r, atR, ?_⟩
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil] at eq
  rcases penaltyEntries_le al ix tO xO yO zO nO ins with h | ⟨b', -, bO, h⟩
  · omega
  have m := toNat_getBaseReward_le al bO (by rwa [toNat_toUInt64_of_indexable ix ins])
  rw [← getTotalActiveBalance_toNat tO] at st
  have q := m.trans (Nat.mul_le_mul (Nat.div_le_div_right li)
    (Nat.div_le_div_left (Nat.le_sqrt.mpr (by omega : 31622776 * 31622776 ≤ _)) (by decide)))
  change _ ≤ 32 * 2023 at q
  rw [sc] at h
  have w : TIMELY_SOURCE_WEIGHT.toNat + TIMELY_TARGET_WEIGHT.toNat = 40 := rfl
  have w' : WEIGHT_DENOMINATOR.toNat = 64 := rfl
  simp only [w, w', Option.map_some, Option.getD_some] at h
  subst atV
  have d := Nat.div_le_div_right (c := 67108864) (Nat.mul_le_mul_right x.toNat li)
  have e : ∀ q, q = 67108864 → s.validators.data[i].effectiveBalance.toNat * x.toNat / q ≤
      32000000000 * x.toNat / 67108864 := fun q h => h ▸ d
  have h := h.trans (Nat.add_le_add_left
    (e _ ((scoreBias_mul_inactivityPenaltyQuotient_mainnet al).trans (by simp [el]))) _)
  omega

/-- After an epoch the effective balance is at most 1.25 ETH under the balance (up to 32 ETH). -/
private theorem near (el : .pectra ≤ fork) (ok : processEffectiveBalanceUpdates s = .ok t)
    (fv : t.validators.data[i]? = some v) (hb : t.balances.data[i]? = some b) :
    min b.toNat 32000000000 ≤ v.effectiveBalance.toNat + 1250000000 := by
  have h := (processEffectiveBalanceUpdates_hysteresis (by decide) ok).up i v b fv hb
  have cap : 32000000000 ≤ (maxEffectiveBalanceAtFork .mainnet fork v).toNat := by
    simp only [maxEffectiveBalanceAtFork, el, ↓reduceIte, getMaxEffectiveBalance]
    split <;> decide
  have band : Preset.mainnet.upwardBand = 1250000000 := by decide
  by_cases c : v.effectiveBalance < maxEffectiveBalanceAtFork .mainnet fork v
  · have := h c; omega
  · have := UInt64.not_lt.mp c
    have := UInt64.le_iff_toNat_le.mp this
    omega

private abbrev ep (x : FS) : ℕ := (ce x.state).toNat
private abbrev G (n : VI) (W : Epoch) (z : FS) : Prop :=
  Invariant z.state ∧ .pectra ≤ z.fork ∧ ∃ v, z.state.validators.data[n.toNat]? = some v ∧
    v.slashed = true ∧ v.withdrawableEpoch = W ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
    v.effectiveBalance.toNat ≤ 32000000000

/-- One epoch: the score rises by 4 at most, and the balance pays the votes and that score. -/
private theorem epoch {W : Epoch} {x : UInt64} {al}
    -- The epoch transition succeeds.
    (ok : processEpoch .mainnet checks s = .ok t)
    -- Total active balance is at least 1,000,000 ETH.
    (st : 1000000000000000 ≤ aT s)
    -- The validator is slashed with bounded effective balance and withdrawable epoch `W`.
    (h : G n W ⟨fork, s⟩)
    -- The withdrawable epoch is more than half a slashings window away.
    (ey : ep ⟨fork, s⟩ + 4096 < W.toNat)
    -- The validator's inactivity score before the epoch is `x`.
    (hx : (s.inactivityScores al).data[n.toNat]? = some x) :
    -- The score rises by at most 4, balance pays vote and leak costs, and effective balance holds.
    ∃ y, (t.inactivityScores al).data[n.toNat]? = some y ∧ y.toNat ≤ x.toNat + 4 ∧
      bAt ⟨fork, s⟩ n.toNat ≤ bAt ⟨fork, t⟩ n.toNat + 40480 + 32000000000 * y.toNat / 67108864 ∧
      min (bAt ⟨fork, t⟩ n.toNat) 32000000000 ≤ eAt ⟨fork, t⟩ n.toNat + 1250000000 := by
  obtain ⟨inv, el, v, fv, sv, rfl, xv, li⟩ := h
  dsimp only at *
  generalize n.toNat = i at *
  have ins := (gS.mp fv).1
  have A := ok
  rw [processEpoch_of_altair al] at A
  obtain ⟨j, z, jO, zO, kz⟩ := scoreKept_processEpochAltair A ins
  rw [processEpochAltair_eq_run] at A
  obtain ⟨⟨j', jO', z', zO', w, wO, r, rO, p, pO, h, hO, d, dO, c, cO, q, qO, a, aO, u, uO,
    lO⟩⟩ := (EpochTrace.run_ok_iff.mp A).through_payments
  obtain rfl : j' = j := Except.ok.inj (jO'.symm.trans jO)
  have zE := action_cases.mp zO'
  simp [Edge, al] at zE
  obtain rfl : z' = z := Except.ok.inj (zE.symm.trans zO)
  rw [action_cases] at wO rO pO hO dO cO qO uO
  simp only [Edge, el, ↓reduceDIte] at wO rO pO hO dO cO qO uO
  have je := processJustificationAndFinalization_eq jO
  have zf := processInactivityUpdates_frame zO
  have zs : z'.slot = s.slot := by rw [zf, je]
  have zv : z'.validators = s.validators := by rw [zf, je]
  have zb : z'.balances = s.balances := by rw [zf, je]
  have wf := processRewardsAndPenalties_frame wO
  have wv : w.validators = s.validators := by rw [wf, zf, je]
  have ws : w.slot = s.slot := by rw [wf, zf, je]
  have ix {o : BS fork} (e : o.validators.data.size = s.validators.data.size) :
      o.RegistryIndexable := by
    rw [BeaconState.RegistryIndexable, e]; exact inv.registryIndexable
  obtain ⟨sy, hy, sle⟩ := score (x := x) (by rw [je]; exact hx) zO
  have fw : w.validators.data[i]? = some v := wv ▸ fv
  obtain ⟨b, hb⟩ : ∃ b, z'.balances.data[i]? = some b :=
    ⟨_, gG (by rw [zb, inv.balancesMatch]; exact ins)⟩
  obtain ⟨b1, hb1, le1⟩ := rewards (al := al) (Nat.le_trans (by decide) el) 
    (ix (by rw [zv])) (by rw [zv]; exact fv) hb hy li
    (by unfold aT isActiveAt ce at st ⊢; rwa [zv, zs]) wO
  obtain ⟨rk, -⟩ := processRegistryUpdates_kept rO
  have sk := stepKeeps_processRegistryUpdates rO
  have re : ce r = ce s := by rw [ce, sk.2.1, ws]; rfl
  obtain ⟨v1, f1, same⟩ := rk i v fw
  have pf := processSlashings_frame pO
  have rw1 : v1.withdrawableEpoch = v.withdrawableEpoch := by
    obtain ⟨_, -, h⟩ := processRegistryUpdates_cases_of_electra el rO
    obtain ⟨w, hw, o⟩ := h i v fw
    cases f1.symm.trans hw
    obtain ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, c, _⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, _, rfl⟩ := o
    any_goals rfl
    exact absurd c xv
  obtain ⟨T, S, tO, sO, -, each⟩ := processSlashings_balances_toNat_of_electra el
    (ix (by rw [(sameSizes_processRegistryUpdates rO).1, wv])) pO
  obtain ⟨o, k, eq⟩ := (each i).1 (gS.mp f1).1
  cases f1.symm.trans k
  rw [re, same.2.1, processRegistryUpdates_balances rO, hb1] at eq
  cases hp : p.balances.data[i]? <;> simp only [hp, Option.map_none, Option.map_some,
    Option.some.injEq, reduceCtorEq] at eq
  rename_i b2
  have hk : h.validators = p.validators ∧ h.balances = p.balances :=
    processEth1DataReset_frame hO ▸ ⟨rfl, rfl⟩
  have kh := rk.trans (.of_eq (hk.1.trans (by rw [pf])))
  obtain ⟨dv, db, -⟩ := processPendingDeposits_balanceNotLowered dO
    (gS.mp (kh i v fw).choose_spec.1).1
  obtain ⟨v2, f2, -, -, -, s4⟩ := kh.trans dv i v fw
  have ck : NL i d c := fun e h => by
    obtain ⟨o, g, l⟩ := balance_processPendingConsolidations cO f2 (.inl (s4.trans sv)) h
    exact ⟨o, g, leN.mpr l⟩
  have qk : q.balances = c.balances := by
    split at qO
    exacts [processBuilderPendingPayments_eq qO ▸ rfl, qO ▸ rfl]
  obtain ⟨b3, hb3, le3⟩ := ((NL.of_balances hk.2 i).trans <| db.trans <| ck.trans
    (.of_balances ((sameBalancesRegistryScores_between aO).1.trans qk) i)) b2 hp
  have kb := (sameBalancesRegistryScores_tail al lO)
  have ub := processEffectiveBalanceUpdates_balances uO
  have bt : bAt ⟨fork, t⟩ i = b3.toNat := by
    simp only [bAt, kb.1, ub, hb3, Option.map_some, Option.getD_some]
  have bs : bAt ⟨fork, s⟩ i = b.toNat := by
    simp only [bAt, ← zb, hb, Option.map_some, Option.getD_some]
  have h : (Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat = 4096 := rfl
  have h : ¬ SlashingPenaltyDue Preset.mainnet (ce s) v1 := by
    rintro ⟨-, d⟩
    rw [rw1, ← UInt64.toNat_inj, UInt64.toNat_add, h] at d
    have := v.withdrawableEpoch.toNat_lt
    simp only [ep] at *
    omega
  rw [ite_eq_right h] at eq
  have := leN.mp le3
  refine ⟨sy, (kz al).trans hy, sle, by omega, ?_⟩
  obtain ⟨v3, f3⟩ : ∃ v3, u.validators.data[i]? = some v3 := by
    have k := (gS.mp (kb.1 ▸ ub ▸ hb3 : t.balances.data[i]? = some b3)).1
    rw [(processEpoch_invariant inv ok).2.1, kb.2.1] at k
    exact ⟨_, gG k⟩
  have := near el uO f3 (by rw [ub]; exact hb3)
  rw [bt]
  simpa only [eAt, kb.2.1, f3, Option.map_some, Option.getD_some] using this
end

section
open EthLib EthLib.Base EthLib.Consensus BlockLedger EpochStage
open EthLib.Consensus renaming ValidatorIndex → VI, EffectiveKept → EK, actualBalanceAt → bAt,
  effectiveAt → eAt, getCurrentEpoch → ce, BalancesMatch → BM, slashedFlagAt → sF, parameters → pm,
  effectiveKept_data → eD, slashingsSum → sS, activeBalanceTotal → aT, BalanceNotLowered → NL
open EthLib.Base renaming bind_ok_iff → bk
open UInt64 renaming le_iff_toNat_le → leN, lt_iff_toNat_lt → ltN
open Array renaming getElem?_eq_some_iff → gS, getElem?_eq_getElem → gG
variable {checks : SignatureChecks} {fork : Fork}
  {s t : BS fork} {n : VI} {i : ℕ} {v : Validator} {x y : FS} {W : Epoch} {B e : ℕ}

/-- A block costs a validator without a sync committee seat at most one initial penalty. -/
private theorem block {e : ExecutionEngine .mainnet fork} {b : BeaconBlock .mainnet fork}
    (ok : processBlock .mainnet checks e s b = .ok t) (el : .pectra ≤ fork)
    (seat : ∀ h, syncSeats t h n.toNat = 0) (a : A n s) (o : n.toNat < s.validators.data.size)
    (inv : Invariant s) :
    min (bAt ⟨fork, s⟩ n.toNat) 32000000000 ≤ bAt ⟨fork, t⟩ n.toNat + J s n := by
  have q {s t : BS fork} (r : R n s t) (e : t.validators = s.validators)
      (f : t.slot = s.slot) (a : A n s) : R n s t ∧ A n t :=
    ⟨r, by rw [e]; exact a.1, by rw [e, ce, f]; exact a.2⟩
  have k {s t : BS fork} (f : BlockFrame s t) (e : t.validators = s.validators)
      (l : Ledger s t ∅ ∅ 0 0 0) : A n s → R n s t ∧ A n t :=
    q (lg f.toFrame (eD (congrArg (·.data) e)) l) e f.slot
  obtain ⟨x, y, -, -, sy, i, j, -⟩ := processBlock_parts_of
    (fun s t => A n s → R n s t ∧ A n t) (R n) (fun _ _ => True)
    (fun st => st.step_of _ (fun s a => ⟨.refl s, a⟩)
      (fun x y a => ⟨(x a).1.trans (y (x a).2).1, (y (x a).2).2⟩)
      (fun gl ok a => by
        have f := (frame_processParentExecutionPayload ok).toFrame
        have e := effectiveKept_parentPayload ok
        refine ⟨lg f e.1 (ledger_processParentExecutionPayload ok).choose_spec.1,
          e.2 ▸ a.1, fun w h => ?_⟩
        have g := e.2 ▸ (gS.mp h).1
        obtain ⟨w', h', c⟩ := processParentExecutionPayload_withdrawableLate ok _ _ (gG g)
        cases h.symm.trans h'
        rw [ce, f.slot]
        exact c.elim (· ▸ a.2 _ (gG g)) id)
      (fun ok => k (frame_processBlockHeader ok)
        (by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok; rfl) (ledger_processBlockHeader ok))
      (fun _ ok a => q (paid el ok a) (processBlockExecution_validators ok)
        (frame_processBlockExecution ok).slot a)
      (fun ok => k (frame_processRandao ok)
        (by obtain ⟨_, rfl⟩ := processRandao_eq ok; rfl) (ledger_processRandao ok))
      (fun ok => k (frame_processEth1Data ok)
        (by obtain ⟨_, _, r⟩ := processEth1Data_eq ok; exact r ▸ rfl) (ledger_processEth1Data ok)))
    ops (fun _ => trivial) (fun _ => trivial) ok
  have r : R n y t := by
    split at sy
    · rename_i h
      obtain ⟨_, _, _, c, -, -, -, d, l⟩ := ledger_processSyncAggregate sy
      refine .mk (frame_processSyncAggregate sy).toFrame
        (eD (congrArg (·.data) (processSyncAggregate_kept sy).1)) fun _ _ => .inl ?_
      have d := d n
      have l := l.down n (by simp) (by simp)
      rw [seat h, Nat.zero_mul] at d
      change bal y n ≤ bal t n + c n + 0 at l
      omega
    · cases sy
      exact .refl _
  obtain ⟨-, -, -, r⟩ := ((i a).1.trans j).trans r o inv.balancesMatch
  have t : top = 32000000000 := rfl
  simp only [bal, t] at r
  omega

/-- What a slashed validator keeps in the epochs after `e`.

Its balance falls by the initial penalty, votes, and leak, and effective balance stays >= 27 ETH.
-/
private def P (n : VI) (B e : ℕ) (y : FS) : Prop :=
  e ≤ ep y ∧ (∀ h, ∃ q, (y.state.inactivityScores h).data[n.toNat]? = some q ∧
    q.toNat ≤ 100 + 4 * (ep y - e)) ∧
  B * 67108864 ≤ (bAt y n.toNat + 7812500 + 40480 * (ep y - e)) * 67108864 +
    32000000000 * (102 * (ep y - e) + 2 * (ep y - e) * (ep y - e)) ∧
  27000000000 ≤ eAt y n.toNat

private theorem P.of (h : P n B e x) (el : .altair ≤ x.fork) (a : y.state.slot = x.state.slot)
    (b : y.state.balances.data = x.state.balances.data)
    (c : y.state.validators.data = x.state.validators.data) (d : ∀ k l,
      (y.state.inactivityScores k).data = (x.state.inactivityScores l).data) : P n B e y := by
  unfold P ep ce bAt eAt at *
  rw [a, b, c]
  exact ⟨h.1, fun k => d k el ▸ h.2.1 _, h.2.2⟩

private theorem upgrade {z : {z : FS // x.fork < z.fork}} (el : .pectra ≤ x.fork)
    (g : z.val.fork < .glamsterdam)
    (ok : upgradeNext .mainnet checks x = .ok z) (h : P n B e x) : P n B e z.val := by
  obtain ⟨f, s⟩ := x
  cases f <;> first
    | exact absurd (show Fork.pectra ≤ _ from el) (by dsimp only; decide)
    | obtain ⟨u, uO, ⟨⟩⟩ := bk.mp ok
    | cases ok
  · simp only [upgradeToFulu, bk, pure, Except.pure, Except.ok.injEq] at uO
    obtain ⟨_, _, rfl⟩ := uO
    exact h.of (Nat.le_trans (by decide) el) rfl rfl rfl fun _ l => by
      simp [carryFields, carryList, l]
  · exact absurd g (by dsimp only; decide)

private theorem slot (ok : advanceSlotAcross .mainnet checks x = .ok y)
    (st : 1000000000000000 ≤ aT x.state)
    (h : G n W x) (g : y.fork < .glamsterdam) (ey : ep x + 4096 < W.toNat)
    (big : 31000000000 ≤ B) (cap : B ≤ 32000000000)
    (near : ep y ≤ e + 1575) (p : P n B e x) : P n B e y := by
  obtain ⟨f, s⟩ := x
  obtain ⟨t, sO, uO⟩ := bk.mp ok
  refine (processUpgrades_induction (property := fun z => z.fork < .glamsterdam →
      .pectra ≤ z.fork ∧ (ep z ≤ e + 1575 → P n B e z))
    (fun {z q} w ok g => ?_)
    (forked := ⟨f, t⟩) (fun _ => ⟨h.2.1, ?_⟩) uO g).2 near
  · have w := w (Nat.lt_trans q.property g)
    have a : ep q.val = ep z := by
      unfold ep ce; rw [(upgradeFrame_upgradeNext ok).slot]
    exact ⟨Nat.le_trans w.1 (Nat.le_of_lt q.property),
      fun k => upgrade w.1 g ok (w.2 (a ▸ k))⟩
  intro near
  obtain ⟨run, rfl⟩ := advanceSlot_steps sO
  have a := getCurrentEpoch_toNat run.result
  change ep ⟨f, run.result⟩ = run.next.toNat / _ at a
  rw [run.next_toNat, Nat.succ_div, ← run.next_toNat, ← getCurrentEpoch_toNat] at a
  change _ = ep ⟨f, s⟩ + _ at a
  obtain ⟨_, cE⟩ := processSlot_ok run.cachedOk
  obtain ⟨p1, hx, p2, p3⟩ := p
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨d, eO⟩ | ⟨d, eO⟩
  · rw [ite_eq_left (Nat.dvd_of_mod_eq_zero (by simpa using congrArg UInt64.toNat d))] at a
    have hc := (frame_processSlot run.cachedOk).invariant h.1
    rw [cE] at eO hc
    obtain ⟨q, hq, lq⟩ := hx (Nat.le_trans (by decide) h.2.1)
    obtain ⟨r, hr, lr, h1, h2⟩ := epoch eO st ⟨hc, h.2⟩ ey hq
    change bAt ⟨f, s⟩ _ ≤ bAt ⟨f, run.result⟩ _ + _ + _ at h1
    change min (bAt ⟨f, run.result⟩ _) _ ≤ eAt ⟨f, run.result⟩ _ + _ at h2
    have k : ep ⟨f, run.result⟩ - e = ep ⟨f, s⟩ - e + 1 := by omega
    have kb : ep ⟨f, s⟩ - e + 1 ≤ 1575 := by omega
    have q3 : B * 67108864 ≤ (bAt ⟨f, run.result⟩ n.toNat + 7812500 +
        40480 * (ep ⟨f, s⟩ - e + 1)) * 67108864 + 32000000000 * (102 * (ep ⟨f, s⟩ - e + 1) +
          2 * (ep ⟨f, s⟩ - e + 1) * (ep ⟨f, s⟩ - e + 1)) := by
      have d := Nat.div_mul_le_self (32000000000 * r.toNat) 67108864
      generalize 32000000000 * r.toNat / 67108864 = z at *
      generalize ep ⟨f, s⟩ - e = k at *
      nlinarith
    have g0 : e ≤ ep ⟨f, run.result⟩ := by omega
    have g1 : r.toNat ≤ 100 + 4 * (ep ⟨f, run.result⟩ - e) := by omega
    refine ⟨g0, fun _ => ⟨r, hr, g1⟩, by rw [k]; exact q3, ?_⟩
    clear p2 hx lq lr hr hq
    have sq : (ep ⟨f, s⟩ - e + 1) * (ep ⟨f, s⟩ - e + 1) ≤ 1575 * 1575 := Nat.mul_le_mul kb kb
    rw [Nat.mul_assoc 2] at q3
    generalize (ep ⟨f, s⟩ - e + 1) * (ep ⟨f, s⟩ - e + 1) = Q at q3 sq
    clear g1 h1
    have w : 28400000000 ≤ bAt ⟨f, run.result⟩ n.toNat := by omega
    omega
  · rw [cE] at eO
    rw [ite_eq_right (fun k => d (by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod]; exact Nat.mod_eq_zero_of_dvd k))] at a
    have a : ep ⟨f, run.result⟩ = ep ⟨f, s⟩ := a
    have b : bAt ⟨f, run.result⟩ n.toNat = bAt ⟨f, s⟩ n.toNat ∧
        eAt ⟨f, run.result⟩ n.toNat = eAt ⟨f, s⟩ n.toNat := by
      change bAt ⟨f, run.epoched⟩ _ = _ ∧ eAt ⟨f, run.epoched⟩ _ = _
      rw [eO]; exact ⟨rfl, rfl⟩
    unfold P
    rw [a, b.1, b.2]
    refine ⟨p1, fun k => ?_, p2, p3⟩
    change ∃ q, (run.epoched.inactivityScores k).data[n.toNat]? = _ ∧ _
    rw [eO]
    exact hx k

/-- A block that finds the validator slashed keeps all of it. -/
private theorem kept {e' : ExecutionEngine .mainnet fork} {b : BeaconBlock .mainnet fork}
    (ok : processBlock .mainnet checks e' s b = .ok t) (h : G n W ⟨fork, s⟩)
    (seat : ∀ h, syncSeats t h n.toNat = 0) (a : A n s) (cap : B ≤ 32000000000)
    (p : P n B e ⟨fork, s⟩) : P n B e ⟨fork, t⟩ := by
  obtain ⟨inv, el, v, hv, sv, wv, -⟩ := h
  have o : J s n = 0 := by simp [J, sF, hv, sv]
  have i := (gS.mp hv).1
  have r := block ok el seat a i inv
  have a : ep ⟨fork, t⟩ = ep ⟨fork, s⟩ := by rw [ep, ce, (frame_processBlock ok).slot]; rfl
  have q : eAt ⟨fork, t⟩ n.toNat = eAt ⟨fork, s⟩ n.toNat := effectiveKept_processBlock ok _ i
  obtain ⟨p1, hx, p2, p3⟩ := p
  unfold P
  rw [a, q]
  refine ⟨p1, fun k => scoreKept_processBlock ok i k ▸ hx k, ?_, p3⟩
  have c : bAt ⟨fork, s⟩ n.toNat ≤ bAt ⟨fork, t⟩ n.toNat ∨ B ≤ bAt ⟨fork, t⟩ n.toNat := by omega
  rcases c with c | c
  · exact p2.trans (by gcongr)
  · exact (Nat.mul_le_mul_right _ (c.trans (by
      rw [Nat.add_assoc]; exact Nat.le_add_right _ _))).trans
      (Nat.le_add_right _ _)
end

section
open EthLib EthLib.Base EthLib.Consensus BlockLedger EpochStage
open EthLib.Consensus renaming ValidatorIndex → VI, EffectiveKept → EK, actualBalanceAt → bAt,
  effectiveAt → eAt, getCurrentEpoch → ce, BalancesMatch → BM, slashedFlagAt → sF, parameters → pm,
  effectiveKept_data → eD, slashingsSum → sS, activeBalanceTotal → aT, BalanceNotLowered → NL
open EthLib.Base renaming bind_ok_iff → bk
open UInt64 renaming le_iff_toNat_le → leN, lt_iff_toNat_lt → ltN
open Array renaming getElem?_eq_some_iff → gS, getElem?_eq_getElem → gG
variable {checks : SignatureChecks} {n : VI} {W : Epoch} {B e : ℕ} {g x y z : FS} {v w : Validator}

/-- The step from `y` to `z` slashes the active validator `n`, with 32 ETH and no exit before. -/
private def Slashed (y z : FS) (n : VI) : Prop := ∃ v w : Validator,
  y.state.validators.data[n.toNat]? = some v ∧ v.slashed = false ∧
  v.exitEpoch = FAR_FUTURE_EPOCH ∧ isActiveValidator v (ce y.state) = true ∧
  31000000000 ≤ bAt y n.toNat ∧ 32000000000 ≤ v.effectiveBalance.toNat ∧
  (∀ h, ∃ q, (y.state.inactivityScores h).data[n.toNat]? = some q ∧ q.toNat ≤ 100) ∧
  z.state.validators.data[n.toNat]? = some w ∧ w.slashed = true ∧
  hasCompoundingWithdrawalCredential w = false

/-- What is known of the validator at each later state `z`; `o` is the first epoch of the run. -/
private def Held (o : ℕ) (n : VI) (z : FS) : Prop :=
  ∃ B e W, 31000000000 ≤ B ∧ B ≤ 32000000000 ∧ o ≤ e ∧
  e + 8192 ≤ W.toNat ∧ G n W z ∧ P n B e z ∧
  ∃ v, z.state.validators.data[n.toNat]? = some v ∧ v.activationEpoch.toNat ≤ ep z ∧
    hasCompoundingWithdrawalCredential v = false

private theorem small (k : z.fork < .glamsterdam) : z.state.validators.data.size ≤ 2 ^ 40 :=
  z.state.validators.size_le k

private theorem not_far {a : Epoch} {y : FS} (h : a.toNat ≤ ep y) :
    a ≠ FAR_FUTURE_EPOCH := fun q => by
  have e : ep y = _ := getCurrentEpoch_toNat y.state
  have l := y.state.slot.toNat_lt
  have f : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  have p : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := rfl
  rw [q, f, e, p] at h
  omega

/-- The facts on the registry entry pass through a step. -/
private theorem entry (genesis : Genesis .mainnet checks g) (r : Run .mainnet checks g y)
    (st : Step .mainnet checks y z) (h : G n W y)
    (a : ∃ v, y.state.validators.data[n.toNat]? = some v ∧ v.activationEpoch.toNat ≤ ep y ∧
      hasCompoundingWithdrawalCredential v = false) :
    G n W z ∧ ∃ v, z.state.validators.data[n.toNat]? = some v ∧ v.activationEpoch.toNat ≤ ep z ∧
      hasCompoundingWithdrawalCredential v = false := by
  have caps := CapOrder.mainnet
  obtain ⟨-, el, v, now, flagged, wv, ex, -⟩ := h
  obtain ⟨v', q, act, plain⟩ := a
  cases q.symm.trans now
  have x := (Internal.CapStep.run (Run.nil.snoc st) caps).1
  obtain ⟨w, h, -⟩ := x.monotone n.toNat v now
  obtain ⟨h1, h2⟩ := (Run.nil.snoc st).slashed_withdrawable_eq caps _ _ _ now h flagged ex
  obtain ⟨h3, h4⟩ := x.frozen _ _ _ now h ex
  have f : .pectra ≤ z.fork := Nat.le_trans el st.chainStep.fork_le
  have l := leN.mp ((Internal.CapStep.run (r.snoc st) caps).1.capped
    genesis.effectiveBalance_capped _ (Array.mem_of_getElem? h))
  have c := Bool.eq_false_iff.mpr (mt h4 (by simp [plain]))
  simp [maxEffectiveBalanceAtFork, f, getMaxEffectiveBalance, c] at l
  refine ⟨⟨(r.snoc st).invariant genesis.invariant, f, _, h, h1, h2.trans wv, h3 ▸ ex,
    l.trans (by decide +kernel)⟩, _, h, ?_, c⟩
  obtain ⟨_, h', lc⟩ := (Run.nil.snoc st).registryLifecycle.validators n.toNat _ now
  cases h.symm.trans h'
  rw [lc.activationEpoch (not_far act)]
  exact act.trans (leN.mp x.forward)

/-- A step keeps `Held` for a week when the validator has no seat in the sync committee after it. -/
private theorem held (genesis : Genesis .mainnet checks g) (r : Run .mainnet checks g y)
    (st : Step .mainnet checks y z) (k : z.fork < .glamsterdam) {o : ℕ} (near : ep z ≤ o + 1575)
    (alive : 1000000000000000 ≤ aT y.state) (seat : ∀ h, syncSeats z.state h n.toNat = 0)
    (h : Held o n y) : Held o n z := by
  obtain ⟨B, e, W, b1, b2, oe, ew, hG, p, a⟩ := h
  have q := entry genesis r st hG a
  have x := (Internal.CapStep.run (Run.nil.snoc st) CapOrder.mainnet).1
  have sz : y.state.validators.data.size ≤ z.state.validators.data.size :=
    Nat.le_of_not_lt fun lt => by
      obtain ⟨_, hw, -⟩ := x.monotone z.state.validators.data.size _ (gG lt)
      exact absurd (gS.mp hw).1 (Nat.lt_irrefl _)
  have f : ep y ≤ ep z := leN.mp x.forward
  refine ⟨B, e, W, b1, b2, oe, ew, q.1, ?_, q.2⟩
  cases st with
  | slot ok => exact slot ok alive hG k (by unfold ep at *; omega) b1 b2 (by omega) p
  | @block k' s' _ engine signed due ok =>
    obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
    refine kept br.processedOk hG seat ⟨sz.trans
        (small (z := ⟨k', br.result⟩) k), fun u h => ?_⟩ b2 p
    obtain ⟨-, -, v, hv, -, wv, -⟩ := hG
    cases h.symm.trans hv
    exact wv ▸ ltN.mpr (show ep ⟨k', s'⟩ < W.toNat by omega)

/-- The step that slashes the validator starts it. -/
private theorem start (genesis : Genesis .mainnet checks g) (r : Run .mainnet checks g y)
    (st : Step .mainnet checks y z) (el : .pectra ≤ y.fork) (k : z.fork < .glamsterdam) {o : ℕ}
    (after : o ≤ ep y) (seat : ∀ h, syncSeats z.state h n.toNat = 0) (h : Slashed y z n) :
    Held o n z := by
  obtain ⟨v, w, found, clean, far, act, b1, ev, score, now, flagged, plain⟩ := h
  have caps := CapOrder.mainnet
  have x := (Internal.CapStep.run (Run.nil.snoc st) caps).1
  obtain ⟨ex, wait⟩ := (x.withdrawal _ _ _ found now).2 (by decide) clean flagged
  have inv := r.invariant genesis.invariant
  have i := (gS.mp found).1
  have wait : ep y + 8192 ≤ w.withdrawableEpoch.toNat := wait
  have fz : .pectra ≤ z.fork := Nat.le_trans el st.chainStep.fork_le
  have l := leN.mp ((Internal.CapStep.run (r.snoc st) caps).1.capped
    genesis.effectiveBalance_capped _ (Array.mem_of_getElem? now))
  simp [maxEffectiveBalanceAtFork, fz, getMaxEffectiveBalance, plain] at l
  have l : w.effectiveBalance.toNat ≤ 32000000000 := l.trans (by decide +kernel)
  have act' : v.activationEpoch.toNat ≤ ep y := by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at act
    exact leN.mp act.1
  have hG : G n w.withdrawableEpoch z :=
    ⟨(r.snoc st).invariant genesis.invariant, fz, w, now, flagged, rfl, ex, l⟩
  obtain ⟨_, h', lc⟩ := (Run.nil.snoc st).registryLifecycle.validators n.toNat _ found
  cases now.symm.trans h'
  have av : w.activationEpoch.toNat ≤ ep z := by
    rw [lc.activationEpoch (not_far act')]
    exact act'.trans (leN.mp x.forward)
  have sz : y.state.validators.data.size ≤ z.state.validators.data.size :=
    Nat.le_of_not_lt fun lt => by
      obtain ⟨_, hw, -⟩ := x.monotone z.state.validators.data.size _ (gG lt)
      exact absurd (gS.mp hw).1 (Nat.lt_irrefl _)
  refine ⟨min (bAt y n.toNat) 32000000000, ep y, _, by omega, by omega, after, wait, hG, ?_,
    w, now, av, plain⟩
  cases st with
  | slot ok =>
    have := slashedFlagAt_advanceSlotAcross ok n.toNat
    simp [sF, found, now, clean, flagged] at this
  | @block f s _ engine signed due ok =>
    have sm := small k
    obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
    have b := block br.processedOk el seat ⟨sz.trans sm,
        fun u h => by
        cases h.symm.trans found
        by_contra l
        have l := UInt64.not_lt.mp l
        simpa [flagged] using (x.retired _ _ _ found now (UInt64.le_trans (inv.exitsOrdered _
          (Array.mem_of_getElem? found)) l) clean l).1⟩ i inv
    have e : eAt ⟨f, br.result⟩ n.toNat = eAt ⟨f, s⟩ n.toNat :=
      effectiveKept_processBlock br.processedOk _ i
    have e1 : eAt ⟨f, s⟩ n.toNat = v.effectiveBalance.toNat := by simp [eAt, found]
    have e2 : eAt ⟨f, br.result⟩ n.toNat = w.effectiveBalance.toNat := by simp [eAt, now]
    have o : J s n ≤ 7812500 := by
      have q : (pm .mainnet f).MIN_SLASHING_PENALTY_QUOTIENT.toNat = 4096 := by
        simp [pm, show Fork.pectra ≤ f from el]; rfl
      simp only [J, q]
      split <;> omega
    have a : ep ⟨f, br.result⟩ = ep ⟨f, s⟩ := by
      rw [ep, ce, (frame_processBlock br.processedOk).slot]; rfl
    unfold P
    rw [a, Nat.sub_self]
    refine ⟨le_rfl, fun k => scoreKept_processBlock br.processedOk i k ▸ score k, ?_, by omega⟩
    have b := b.trans (Nat.add_le_add_left o _)
    rw [show 32000000000 * (102 * 0 + 2 * 0 * 0) = 0 from rfl, Nat.add_zero, Nat.add_zero]
    generalize min (bAt ⟨f, s⟩ n.toNat) 32000000000 = p at b ⊢
    exact Nat.mul_le_mul_right _ b
end
end Floor

namespace Seats
open EthLib EthLib.Base EthLib.Consensus
private abbrev FS := ForkedBeaconState .mainnet
private abbrev ep (x : FS) : ℕ := (getCurrentEpoch x.state).toNat
variable {checks : SignatureChecks} {g x y z : FS}

private theorem epoch_le_of_step {checks : SignatureChecks} {a b : ForkedBeaconState .mainnet}
    (st : Step .mainnet checks a b) :
    (getCurrentEpoch a.state).toNat ≤ (getCurrentEpoch b.state).toNat := by
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
  exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp st.chainStep.slot_le)

private theorem epoch_le_of_run {checks : SignatureChecks} {a b : ForkedBeaconState .mainnet}
    (r : Run .mainnet checks a b) :
    (getCurrentEpoch a.state).toNat ≤ (getCurrentEpoch b.state).toNat := by
  induction r with
  | nil => exact le_rfl
  | snoc _ st ih => exact ih.trans (epoch_le_of_step st)

private theorem last_mem (r : Run .mainnet checks x y) : y ∈ r.states := by
  cases r <;> simp [Run.states]

/-- The keys of all sync committees of a run, counted by the periods that it meets. -/
private theorem keys (el : .altair ≤ x.fork) (r : Run .mainnet checks x y) :
    ∃ K : Finset Cryptography.Bls.BLSPubkey, K.card ≤ 512 * (ep y / 256 - ep x / 256 + 1) ∧
      ∀ z ∈ r.states, (∀ h, ∀ q ∈ (z.state.currentSyncCommittee h).value.pubkeys.toList, q ∈ K) ∧
        validatorKeys z.state <+: validatorKeys y.state := by
  classical
  induction r with
  | nil =>
    refine ⟨(x.state.currentSyncCommittee el).value.pubkeys.toList.toFinset, ?_, ?_⟩
    · exact (List.toFinset_card_le _).trans (by simp; decide)
    · intro z m
      obtain rfl := List.mem_singleton.mp m
      exact ⟨fun h q m => List.mem_toFinset.mpr m, List.prefix_refl _⟩
  | @snoc m n r st ih =>
    have f := st.chainStep.fork_le
    obtain ⟨K, c, a⟩ := ih
    have em : .altair ≤ m.fork := Nat.le_trans el (fork_le_of_chainSteps r.chainSteps)
    have en : .altair ≤ n.fork := Nat.le_trans em f
    have t : ep m ≤ ep n := epoch_le_of_step st
    have t0 : ep x ≤ ep m := epoch_le_of_run r
    have pre : validatorKeys m.state <+: validatorKeys n.state :=
      (validatorKeys_prefix_and_distinct_of_chainSteps (.single st.chainStep)).1
    by_cases same : ep n / 256 = ep m / 256
    · have e := (Run.nil.snoc st).currentSyncCommittee_eq_of_same_period same en em
      refine ⟨K, by rw [same]; exact c, fun z h => ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact ⟨(a z h).1, (a z h).2.trans pre⟩
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨fun _ q h => (a m (last_mem r)).1 em q (e ▸ h), List.prefix_refl _⟩
    · refine ⟨K ∪ (n.state.currentSyncCommittee en).value.pubkeys.toList.toFinset, ?_,
        fun z h => ?_⟩
      · refine (Finset.card_union_le _ _).trans ?_
        have l : (n.state.currentSyncCommittee en).value.pubkeys.toList.toFinset.card ≤ 512 :=
          (List.toFinset_card_le _).trans (by simp; decide)
        omega
      · rcases List.mem_append.mp h with h | h
        · exact ⟨fun h' q m => Finset.mem_union_left _ ((a z h).1 h' q m), (a z h).2.trans pre⟩
        · obtain rfl := List.mem_singleton.mp h
          exact ⟨fun _ q h => Finset.mem_union_right _ (List.mem_toFinset.mpr h),
            List.prefix_refl _⟩

/-- The validators that hold a seat at some state of the run. -/
private theorem holders (genesis : Genesis .mainnet checks g) (before : Run .mainnet checks g x)
    (el : .altair ≤ x.fork) (r : Run .mainnet checks x y) (S : Finset ℕ) :
    (S.filter fun i => ∃ z ∈ r.states, ∃ h, syncSeats z.state h i ≠ 0).card ≤
      512 * (ep y / 256 - ep x / 256 + 1) := by
  classical
  obtain ⟨K, c, a⟩ := keys el r
  refine le_trans ?_ c
  have u := (before.append r).pubkeysDistinct genesis
  have at_ : ∀ i ∈ S.filter fun i => ∃ z ∈ r.states, ∃ h, syncSeats z.state h i ≠ 0,
      ∃ q ∈ K, (validatorKeys y.state)[i]? = some q := by
    intro i m
    obtain ⟨-, z, hz, h, n⟩ := Finset.mem_filter.mp m
    obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero n)
    obtain ⟨m, e⟩ := List.mem_filter.mp hq
    refine ⟨q, (a z hz).1 h q m, ?_⟩
    obtain ⟨v, hv, e⟩ := (Option.any_eq_true _ _).mp e
    obtain ⟨t, ht⟩ := (a z hz).2
    have w : (validatorKeys z.state)[i]? = some q := by
      simp only [validatorKeys, List.getElem?_map, Array.getElem?_toList, hv, Option.map_some]
      rw [beq_iff_eq.mp e]
    rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp w).1, w]
  refine Finset.card_le_card_of_injOn (fun i => ((validatorKeys y.state)[i]?).getD default) ?_ ?_
  · intro i m
    obtain ⟨q, hq, e⟩ := at_ i m
    simpa [e] using hq
  · intro i m j m' e
    obtain ⟨q, -, h⟩ := at_ i m
    obtain ⟨q', -, h'⟩ := at_ j m'
    simp only [h, h', Option.getD_some] at e
    subst e
    obtain ⟨l, h⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨l', h'⟩ := List.getElem?_eq_some_iff.mp h'
    exact (List.Nodup.getElem_inj_iff u).mp (h.trans h'.symm)
end Seats

section
open EthLib EthLib.Base EthLib.Consensus
variable {fork : Fork} {s t : BeaconState .mainnet fork}

private def eff (s : BeaconState .mainnet fork) (i : ℕ) : ℕ :=
  ((s.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0
/-- Unslashed stake active in the current or the previous epoch: all that a test can count. -/
private def voting (s : BeaconState .mainnet fork) : ℕ :=
  ∑ i ∈ (Finset.range s.validators.data.size).filter (fun i => slashedFlagAt s i = some false ∧
    (isActiveAt s (getCurrentEpoch s) i = true ∨ isActiveAt s (getPreviousEpoch s) i = true)),
      eff s i

private theorem part {al : .altair ≤ fork} {f : UInt64} {e_ : Epoch} {l : List ValidatorIndex}
    {b : Gwei}
    (he : e_ = getCurrentEpoch s ∨ e_ = getPreviousEpoch s)
    (ok : getUnslashedParticipatingIndices s al f e_ = .ok l) (bo : getTotalBalance s l = .ok b) :
    b.toNat ≤ max 1000000000 (voting s) := by
  obtain ⟨-, lt, rfl⟩ := getTotalBalance_ok_iff.mp bo
  have mem := mem_getUnslashedParticipatingIndices ok
  have sum : sumMarked s.validators.data (markIndices s.validators.data.size l) ≤ voting s := by
    rw [sumMarked_eq_sum, voting, Finset.sum_filter, Finset.sum_eq_multiset_sum, Finset.range_val,
      ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]
    refine List.sum_le_sum fun j hj => ?_
    have inside := List.mem_range.mp hj
    rw [getElem?_markIndices]
    simp only [inside, ↓reduceIte, Option.getD_some]
    split
    · rename_i a
      obtain ⟨x, hx, e⟩ := List.any_eq_true.mp a
      rw [beq_iff_eq] at e
      obtain ⟨act, ⟨v, vO, vs⟩, -⟩ := mem x hx
      obtain ⟨v', hv, av⟩ := (mem_iff_of_getActiveValidatorIndicesChecked_ok
        (getActiveValidatorIndicesChecked_of_getUnslashedParticipatingIndices ok)).mp act
      rw [e] at hv
      have fl : slashedFlagAt s j = some false := by
        have := getValidator_eq_ok_iff.mp vO
        rw [e, hv] at this
        cases this
        simp [slashedFlagAt, hv, vs]
      have ac : isActiveAt s e_ j = true := isActiveAt_eq_true_iff.mpr ⟨v', hv, av⟩
      rw [ite_eq_left ⟨fl, by rcases he with h | h <;> subst h <;> simp [ac]⟩]
      exact le_rfl
    · exact Nat.zero_le _
  change (max Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT
    (sumMarked s.validators.data (markIndices s.validators.data.size l)).toUInt64).toNat ≤ _
  rw [UInt64.toNat_max, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' lt]
  exact max_le_max le_rfl sum

private theorem stuck (al : .altair ≤ fork) (ok : processJustificationAndFinalization s = .ok t)
    (h : 3 * max 1000000000 (voting s) < 2 * activeBalanceTotal s) :
    t.currentJustifiedCheckpoint = s.currentJustifiedCheckpoint := by
  simp only [processJustificationAndFinalization, al, ↓reduceDIte,
    processJustificationAndFinalizationAltair] at ok
  split at ok
  · cases ok; rfl
  simp only [bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨p, pO, c, cO, T, tO, pb, pbO, cb, cbO, ok⟩ := ok
  have hp := part (.inr rfl) pO pbO
  have hc := part (.inl rfl) cO cbO
  have hT := getTotalActiveBalance_toNat tO
  rcases weighJustificationAndFinalization_currentJustified ok with
    ⟨e, -⟩ | ⟨cur, th, w, thO, wO, le, -⟩
  · exact e
  have a := (Uint64.mulChecked_ok_iff.mp thO).2
  have b := (Uint64.mulChecked_ok_iff.mp wO).2
  have le := UInt64.le_iff_toNat_le.mp le
  cases cur <;> simp at a b le <;> omega
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {fork : Fork} {s t : BeaconState .mainnet fork}
private abbrev now (s : BeaconState .mainnet fork) (i : ℕ) :=
  isActiveAt s (getCurrentEpoch s) i = true
/-- Unslashed stake that was active in the previous epoch and is not active any more. -/
private def left (s : BeaconState .mainnet fork) : ℕ :=
  ∑ i ∈ (Finset.range s.validators.data.size).filter (fun i => slashedFlagAt s i = some false ∧
    isActiveAt s (getPreviousEpoch s) i = true ∧ ¬ now s i), eff s i

/-- Unslashed stake that is active now. -/
private def cur (s : BeaconState .mainnet fork) : ℕ :=
  ∑ i ∈ (Finset.range s.validators.data.size).filter (fun i => slashedFlagAt s i = some false ∧
    now s i), eff s i

/-- When the unslashed stake is less than twice what the offenders hold, neither test passes. -/
private theorem halt (al : .altair ≤ fork) (ok : processJustificationAndFinalization s = .ok t)
    (S : Finset ℕ) (g : ℕ) (gone : (S.filter fun i => ¬ now s i).card ≤ g)
    (sl : ∀ i ∈ S, slashedFlagAt s i = some true) (floor : ∀ i ∈ S, 27000000000 ≤ eff s i)
    (few : cur s + 3 * left s < 54000000000 * (S.card - g)) :
    t.currentJustifiedCheckpoint = s.currentJustifiedCheckpoint := by
  classical
  have c := Finset.card_filter_add_card_filter_not (s := S) (fun i => now s i)
  have H : (S.filter fun i => now s i).card * 27000000000 ≤
      ∑ i ∈ S.filter (fun i => now s i), eff s i := by
    simpa using Finset.card_nsmul_le_sum _ (eff s) 27000000000 fun i h =>
      floor i (Finset.mem_filter.mp h).1
  have T : ∑ i ∈ S.filter (fun i => now s i), eff s i + cur s ≤ activeBalanceTotal s := by
    refine le_trans ?_ (le_max_right _ _)
    have d : Disjoint (S.filter fun i => now s i) ((Finset.range s.validators.data.size).filter
        fun i => slashedFlagAt s i = some false ∧ now s i) := by
      rw [Finset.disjoint_left]
      intro i a b
      have := sl i (Finset.mem_filter.mp a).1
      simp [this] at b
    unfold cur
    rw [← Finset.sum_union d]
    refine Finset.sum_le_sum_of_subset fun i h => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at h ⊢
    rcases h with ⟨-, h⟩ | ⟨a, -, h⟩
    · obtain ⟨v, f, -⟩ := isActiveAt_eq_true_iff.mp h
      exact ⟨(Array.getElem?_eq_some_iff.mp f).1, h⟩
    · exact ⟨a, h⟩
  have v : voting s ≤ cur s + left s := by
    unfold voting left cur
    refine le_trans (Finset.sum_le_sum_of_subset ?_)
      (Finset.sum_union_inter (f := eff s) ▸ Nat.le_add_right _ _)
    intro i h
    simp only [Finset.mem_union, Finset.mem_filter, now] at h ⊢
    tauto
  refine stuck al ok ?_
  omega
end

section ExitedCount
open EthLib EthLib.Base EthLib.Consensus

/-- Newly slashed validators with at least 32 ETH exit at most 8 per epoch from Electra to Fulu. -/
private theorem exited_card_le {checks : SignatureChecks} {g x y : ForkedBeaconState .mainnet}
    -- Genesis predicate, prefix run, and slashing tail run.
    (genesis : Genesis .mainnet checks g) (before : Run .mainnet checks g x)
    (tail : Run .mainnet checks x y)
    -- The tail runs from Electra to before Gloas.
    (electra : .pectra ≤ x.fork) (beforeGloas : y.fork < .glamsterdam)
    -- Validators newly slashed during the tail and their effective balances then.
    (slashedSet : Finset ℕ) (weight : ℕ → ℕ)
    -- Each selected validator is newly slashed during the tail with no prior exit.
    (hit : ∀ i ∈ slashedSet, FirstSlashingWithoutExit tail i (weight i))
    -- Each selected validator has at least 32 ETH effective balance when slashed.
    (big : ∀ i ∈ slashedSet, 32000000000 ≤ weight i) :
    -- At most 8 validators per elapsed epoch have exited by the end of the tail.
    (slashedSet.filter fun i =>
      ∃ v, y.state.validators.data[i]? = some v ∧
        v.exitEpoch.toNat ≤ (getCurrentEpoch y.state).toNat).card ≤
      8 * ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) := by
  classical
  have bound := newlySlashedStake_exitBy_le genesis before tail electra beforeGloas
    slashedSet weight hit (getCurrentEpoch y.state).toNat
  set exited := slashedSet.filter fun i =>
    ∃ v, y.state.validators.data[i]? = some v ∧
      v.exitEpoch.toNat ≤ (getCurrentEpoch y.state).toNat
  have lower : exited.card * 32000000000 ≤ ∑ i ∈ exited, weight i := by
    simpa using Finset.card_nsmul_le_sum exited weight 32000000000
      fun i h => big i (Finset.mem_filter.mp h).1
  omega

end ExitedCount

section
open EthLib EthLib.Base EthLib.Consensus Floor
variable {checks : SignatureChecks} {n : ValidatorIndex} {g x y z m : FS}

private theorem contains_append (r : Run .mainnet checks x m) (q : Run .mainnet checks m y)
    {u v : FS} {st : Step .mainnet checks u v} (h : r.Contains st) : (r.append q).Contains st := by
  induction q with
  | nil => exact h
  | snoc q st' ih => exact .earlier ih st'

/-- Every offender without a seat in the run holds what `Held` says at the end of the run. -/
private theorem holds (genesis : Genesis .mainnet checks g) (before : Run .mainnet checks g x)
    (el : .pectra ≤ x.fork) (r : Run .mainnet checks x y) (k : y.fork < .glamsterdam)
    (near : ep y ≤ ep x + 1575)
    (alive : ∀ z ∈ r.states, 1000000000000000 ≤ activeBalanceTotal z.state)
    (seat : ∀ z ∈ r.states, ∀ h, syncSeats z.state h n.toNat = 0)
    (hit : ∃ (u v : FS) (st : Step .mainnet checks u v), r.Contains st ∧ Slashed u v n) :
    Held (ep x) n y := by
  induction r with
  | nil => obtain ⟨_, _, _, c, _⟩ := hit; cases c
  | @snoc a b r st ih =>
    have f : ep a ≤ ep b := Seats.epoch_le_of_step st
    have f0 : ep x ≤ ep a := Seats.epoch_le_of_run r
    have ka := Nat.lt_of_le_of_lt st.chainStep.fork_le k
    have ea := Nat.le_trans el (fork_le_of_chainSteps r.chainSteps)
    have s1 := seat b (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨u, v, st', c, h⟩ := hit
    cases c with
    | last => exact start genesis (before.append r) st ea k f0 s1 h
    | earlier c =>
      exact held genesis (before.append r) st k near
        (alive a (List.mem_append_left _ (Seats.last_mem r))) s1
        (ih ka (by omega) (fun z h => alive z (List.mem_append_left _ h))
          (fun z h => seat z (List.mem_append_left _ h)) ⟨u, v, st', c, h⟩)
end

section
open EthLib EthLib.Base EthLib.Consensus Floor
variable {checks : SignatureChecks} {n : ValidatorIndex} {g x y z m : FS}

/-- A step keeps the current justified checkpoint when the offenders outweigh the voters. -/
private theorem frozen (el : .altair ≤ y.fork) (st : Step .mainnet checks y z)
    (S : Finset ℕ) (c : ℕ)
    (gone : (S.filter fun i => ¬ now y.state i).card ≤ c)
    (sl : ∀ i ∈ S, slashedFlagAt y.state i = some true)
    (floor : ∀ i ∈ S, 27000000000 ≤ eff y.state i)
    (few : cur y.state + 3 * left y.state < 54000000000 * (S.card - c)) :
    z.state.currentJustifiedCheckpoint = y.state.currentJustifiedCheckpoint := by
  cases st with
  | block engine signed due ok =>
    obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
    exact (frame_processBlock br.processedOk).currentJustified
  | slot ok =>
    obtain ⟨t, sO, uO⟩ := bind_ok_iff.mp ok
    rw [(processUpgrades_justified uO).2]
    obtain ⟨run, rfl⟩ := advanceSlot_steps sO
    change run.epoched.currentJustifiedCheckpoint = _
    have fc := frame_processSlot run.cachedOk
    obtain ⟨_, cE⟩ := processSlot_ok run.cachedOk
    rcases processEpochIfLastSlot_cases run.epochedOk with ⟨-, eO⟩ | ⟨-, eO⟩
    · obtain ⟨j, jO, fr⟩ := processEpoch_frame eO
      rw [fr.currentJustified, ← fc.currentJustified]
      rw [cE] at jO ⊢
      exact halt el jO S c gone sl floor few
    · rw [eO, fc.currentJustified]

/-- The offenders of `S` that `Held` covers: all are slashed with 27 ETH, and few have left. -/
private theorem count (genesis : Genesis .mainnet checks g) (before : Run .mainnet checks g x)
    (el : .pectra ≤ x.fork) (r : Run .mainnet checks x z) (k : z.fork < .glamsterdam)
    (S : Finset ℕ) (h : ∀ i ∈ S, ∃ n : ValidatorIndex, n.toNat = i ∧ Held (ep x) n z ∧
      ∃ (u v : FS) (st : Step .mainnet checks u v), r.Contains st ∧ Slashed u v n) :
    (S.filter fun i => ¬ now z.state i).card ≤ 8 * (ep z - ep x) ∧
      (∀ i ∈ S, slashedFlagAt z.state i = some true) ∧
      ∀ i ∈ S, 27000000000 ≤ eff z.state i := by
  classical
  refine ⟨?_, fun i m => ?_, fun i m => ?_⟩
  · have w : ∀ i ∈ S, ∃ w, FirstSlashingWithoutExit r i w ∧ 32000000000 ≤ w := by
      intro i m
      obtain ⟨n, rfl, -, u, v, st, c, a, b, ha, clean, far, -, -, e32, -, hb, sb, -⟩ := h i m
      exact ⟨a.effectiveBalance.toNat,
        ⟨u, v, st, a, c, ha, clean, far, rfl, by simp [slashedFlagAt, hb, sb]⟩, e32⟩
    choose! W hW using w
    refine (Finset.card_le_card fun i m => ?_).trans
      (exited_card_le genesis before r el k S W (fun i m => (hW i m).1) (fun i m => (hW i m).2))
    obtain ⟨m, off⟩ := Finset.mem_filter.mp m
    refine Finset.mem_filter.mpr ⟨m, ?_⟩
    obtain ⟨n, rfl, ⟨_, _, _, -, -, -, -, -, -, v, hv, act, -⟩, -⟩ := h i m
    refine ⟨v, hv, ?_⟩
    by_contra l
    refine off (isActiveAt_eq_true_iff.mpr ⟨v, hv, ?_⟩)
    simp only [not_le] at l
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨UInt64.le_iff_toNat_le.mpr act, UInt64.lt_iff_toNat_lt.mpr l⟩
  · obtain ⟨n, rfl, ⟨_, _, _, -, -, -, -, ⟨-, -, v, hv, sv, -⟩, -⟩, -⟩ := h i m
    simp [slashedFlagAt, hv, sv]
  · obtain ⟨n, rfl, ⟨_, _, _, -, -, -, -, -, p, -⟩, -⟩ := h i m
    exact p.2.2.2

/-- The checkpoint stays from `m` on. -/
private theorem stays (genesis : Genesis .mainnet checks g) (before : Run .mainnet checks g x)
    -- The attack starts at Electra and runs from `x` to `m`, followed by `after` to `y`.
    (el : .pectra ≤ x.fork) (attack : Run .mainnet checks x m) (after : Run .mainnet checks m y)
    -- The suffix ends before Gloas within one week of `x`.
    (k : y.fork < .glamsterdam) (near : ep y ≤ ep x + 1575)
    -- Total active balance stays at least 1,000,000 ETH throughout.
    (alive : ∀ z ∈ (attack.append after).states, 1000000000000000 ≤ activeBalanceTotal z.state)
    -- Set of unseated offenders.
    (S : Finset ℕ)
    -- No offender in `S` holds a sync-committee seat during the attack or suffix.
    (seat : ∀ i ∈ S, ∀ z ∈ (attack.append after).states, ∀ h, syncSeats z.state h i = 0)
    -- Every member of `S` is slashed during the attack run.
    (hit : ∀ i ∈ S, ∃ n : ValidatorIndex, n.toNat = i ∧
      ∃ (u v : FS) (st : Step .mainnet checks u v), attack.Contains st ∧ Slashed u v n)
    -- Unslashed voting stake stays below 54 ETH per remaining offender.
    (few : ∀ z ∈ after.states,
      cur z.state + 3 * left z.state < 54000000000 * (S.card - 8 * (ep z - ep x))) :
    -- The current justified checkpoint stays unchanged from `m` on.
    y.state.currentJustifiedCheckpoint = m.state.currentJustifiedCheckpoint := by
  induction after with
  | nil => rfl
  | @snoc a b r st ih =>
    have f : ep a ≤ ep b := Seats.epoch_le_of_step st
    have ka := Nat.lt_of_le_of_lt st.chainStep.fork_le k
    have p : ∀ z ∈ (attack.append r).states, z ∈ (attack.append (r.snoc st)).states :=
      fun z h => List.mem_append_left _ h
    refine Eq.trans ?_ (ih ka (by omega) (fun z h => alive z (p z h))
      (fun i m z h => seat i m z (p z h)) (fun z h => few z (List.mem_append_left _ h)))
    have c := count genesis before el (attack.append r) ka S fun i m => by
      obtain ⟨n, rfl, u, v, st', c, h⟩ := hit i m
      have h : ∃ (u v : FS) (st : Step .mainnet checks u v),
        (attack.append r).Contains st ∧ Slashed u v n := ⟨u, v, st', contains_append _ _ c, h⟩
      exact ⟨n, rfl, holds genesis before el (attack.append r) ka (by omega)
        (fun z h => alive z (p z h)) (fun z h => seat _ m z (p z h)) h, h⟩
    refine frozen (Nat.le_trans (Nat.le_trans (by decide) el)
      (fork_le_of_chainSteps (attack.append r).chainSteps)) st S _ c.1 c.2.1 c.2.2
      (few a (List.mem_append_left _ (Seats.last_mem r)))


end

section PublicTheorems
open EthLib EthLib.Base EthLib.Consensus

open Classical in
/-- Effective balance of unslashed validators able to vote in justification.

Validators active only in the previous epoch count three times because they vote outside the total.
-/
def unslashedVotingStake (state : ForkedBeaconState .mainnet) : ℕ :=
  let now (i : ℕ) := isActiveAt state.state (getCurrentEpoch state.state) i = true
  let prevOnly (i : ℕ) :=
    isActiveAt state.state (getPreviousEpoch state.state) i = true ∧ ¬ now i
  (∑ i ∈ Finset.range state.state.validators.data.size with
      slashedFlagAt state.state i = some false ∧ now i, effectiveAt state i) +
    3 * (∑ i ∈ Finset.range state.state.validators.data.size with
      slashedFlagAt state.state i = some false ∧ prevOnly i, effectiveAt state i)

/-- A validator slashed during an attack run with active non-compounding stake and bounded score. -/
def MassSlashingOffender {checks : SignatureChecks}
    {windowStart windowEnd : ForkedBeaconState .mainnet}
    (attack : Run .mainnet checks windowStart windowEnd) (index : ValidatorIndex) : Prop :=
  ∃ (pre post : ForkedBeaconState .mainnet) (step : Step .mainnet checks pre post)
    (old new : Validator),
    -- The slashing step occurs during the attack run.
    attack.Contains step ∧
    -- The validator is unslashed, active, and has no exit epoch before the step.
    pre.state.validators.data[index.toNat]? = some old ∧
    old.slashed = false ∧
    old.exitEpoch = FAR_FUTURE_EPOCH ∧
    isActiveValidator old (getCurrentEpoch pre.state) = true ∧
    -- Before the step its balance is at least 31 ETH and its effective balance at least 32 ETH.
    31 * 1000000000 ≤ actualBalanceAt pre index.toNat ∧
    32 * 1000000000 ≤ old.effectiveBalance.toNat ∧
    -- Its inactivity score before the step is at most 100.
    (∀ altair, ∃ score,
      (pre.state.inactivityScores altair).data[index.toNat]? = some score ∧
        score.toNat ≤ 100) ∧
    -- After the step it is marked slashed and does not have compounding credentials.
    post.state.validators.data[index.toNat]? = some new ∧
    new.slashed = true ∧
    hasCompoundingWithdrawalCredential new = false

/-- After a mass slashing on mainnet Electra or Fulu, no new checkpoint is justified for a week.

Slashed validators stay in the active balance until exit while exits cap at 256 ETH per epoch.

With unslashed voting stake below 54 ETH per remaining unseated offender, justification halts. -/
theorem massSlashing_halts_justification {checks : SignatureChecks}
    -- The genesis state, attack start, attack end, and final state.
    {genesisState windowStart windowEnd finalState : ForkedBeaconState .mainnet}
    -- The genesis state satisfies the mainnet genesis predicate.
    (genesis : Genesis .mainnet checks genesisState)
    -- Prefix run from genesis to the start of the attack.
    (before : Run .mainnet checks genesisState windowStart)
    -- Attack run during which the offenders are slashed.
    (attack : Run .mainnet checks windowStart windowEnd)
    -- Suffix run after the attack.
    (after : Run .mainnet checks windowEnd finalState)
    -- The attack starts at or after Electra.
    (electra : .pectra ≤ windowStart.fork)
    -- The suffix ends before Gloas.
    (beforeGloas : finalState.fork < .glamsterdam)
    -- The final state is at most one week (1,575 epochs) after the start of the attack.
    (withinWeek : (getCurrentEpoch finalState.state).toNat ≤
      (getCurrentEpoch windowStart.state).toNat + 1575)
    -- Total active balance stays at least 1,000,000 ETH throughout the attack and suffix.
    (activeFloor : ∀ state ∈ (attack.append after).states,
      1000000 * 1000000000 ≤ activeBalanceTotal state.state)
    -- The set of validators slashed during the attack.
    (offenders : Finset ValidatorIndex)
    -- Every offender meets the slashing, balance, inactivity-score, and credential conditions.
    (slashed : ∀ index ∈ offenders, MassSlashingOffender attack index)
    -- Unslashed voting stake stays below 54 ETH per unseated, unexited offender.
    (unslashedBound : ∀ state ∈ after.states,
      unslashedVotingStake state <
        54 * 1000000000 *
          (offenders.card - 4096 -
            8 * ((getCurrentEpoch state.state).toNat -
              (getCurrentEpoch windowStart.state).toNat))) :
    -- The current justified checkpoint stays unchanged from the end of the attack.
    finalState.state.currentJustifiedCheckpoint =
      windowEnd.state.currentJustifiedCheckpoint := by
  classical
  let all : Finset ℕ := offenders.image (·.toNat)
  have ca : all.card = offenders.card :=
    Finset.card_image_of_injective _ fun _ _ h => UInt64.toNat_inj.mp h
  let seated := fun i => ∃ z ∈ (attack.append after).states, ∃ h, syncSeats z.state h i ≠ 0
  have cs := Seats.holders genesis before (Nat.le_trans (by decide) electra)
    (attack.append after) all
  have split := Finset.card_filter_add_card_filter_not (s := all) seated
  refine stays genesis before electra attack after beforeGloas withinWeek activeFloor
    (all.filter fun i => ¬ seated i) (fun i m z h k => ?_) (fun i m => ?_) (fun z h => ?_)
  · by_contra n
    exact (Finset.mem_filter.mp m).2 ⟨z, h, k, n⟩
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp m).1
    obtain ⟨u, v, st, a, b, c, h⟩ := slashed n hn
    exact ⟨n, rfl, u, v, st, c, a, b, h⟩
  · have e : cur z.state + 3 * left z.state = unslashedVotingStake z := by
      unfold cur left unslashedVotingStake
      congr!
    refine e ▸ Nat.lt_of_lt_of_le (unslashedBound z h) (Nat.mul_le_mul_left _ ?_)
    change _ ≤ _ - 8 * ((getCurrentEpoch z.state).toNat - (getCurrentEpoch windowStart.state).toNat)
    change (all.filter seated).card ≤
      512 * ((getCurrentEpoch finalState.state).toNat / 256 -
        (getCurrentEpoch windowStart.state).toNat / 256 + 1) at cs
    omega

/-- Under the same mass-slashing conditions, no later checkpoint is finalized during the week. -/
theorem massSlashing_halts_finalization {checks : SignatureChecks}
    -- The genesis state, attack start, attack end, and final state.
    {genesisState windowStart windowEnd finalState : ForkedBeaconState .mainnet}
    -- The genesis state satisfies the mainnet genesis predicate.
    (genesis : Genesis .mainnet checks genesisState)
    -- Prefix run from genesis to the start of the attack.
    (before : Run .mainnet checks genesisState windowStart)
    -- Attack run during which the offenders are slashed.
    (attack : Run .mainnet checks windowStart windowEnd)
    -- Suffix run after the attack.
    (after : Run .mainnet checks windowEnd finalState)
    -- The attack starts at or after Electra.
    (electra : .pectra ≤ windowStart.fork)
    -- The suffix ends before Gloas.
    (beforeGloas : finalState.fork < .glamsterdam)
    -- The final state is at most one week (1,575 epochs) after the start of the attack.
    (withinWeek : (getCurrentEpoch finalState.state).toNat ≤
      (getCurrentEpoch windowStart.state).toNat + 1575)
    -- Total active balance stays at least 1,000,000 ETH throughout the attack and suffix.
    (activeFloor : ∀ state ∈ (attack.append after).states,
      1000000 * 1000000000 ≤ activeBalanceTotal state.state)
    -- The set of validators slashed during the attack.
    (offenders : Finset ValidatorIndex)
    -- Every offender meets the slashing, balance, inactivity-score, and credential conditions.
    (slashed : ∀ index ∈ offenders, MassSlashingOffender attack index)
    -- Unslashed voting stake stays below 54 ETH per unseated, unexited offender.
    (unslashedBound : ∀ state ∈ after.states,
      unslashedVotingStake state <
        54 * 1000000000 *
          (offenders.card - 4096 -
            8 * ((getCurrentEpoch state.state).toNat -
              (getCurrentEpoch windowStart.state).toNat))) :
    -- The finalized epoch stays at or before the justified epoch at attack end.
    finalState.state.finalizedCheckpoint.epoch ≤
      windowEnd.state.currentJustifiedCheckpoint.epoch := by
  have halted := massSlashing_halts_justification genesis before attack after electra beforeGloas
    withinWeek activeFloor offenders slashed unslashedBound
  have order := ((((before.append attack).append after).invariant genesis.invariant).ordered)
  unfold CheckpointsOrdered at order
  exact halted ▸ UInt64.le_trans order.1 order.2

/-- With 450,000 slashed offenders on mainnet, 23.3 million ETH cannot justify for a week. -/
theorem massSlashing_halts_justification_mainnet {checks : SignatureChecks}
    -- The genesis state, attack start, attack end, and final state.
    {genesisState windowStart windowEnd finalState : ForkedBeaconState .mainnet}
    -- The genesis state satisfies the mainnet genesis predicate.
    (genesis : Genesis .mainnet checks genesisState)
    -- Prefix run from genesis to the start of the attack.
    (before : Run .mainnet checks genesisState windowStart)
    -- Attack run during which the offenders are slashed.
    (attack : Run .mainnet checks windowStart windowEnd)
    -- Suffix run after the attack.
    (after : Run .mainnet checks windowEnd finalState)
    -- The attack starts at or after Electra.
    (electra : .pectra ≤ windowStart.fork)
    -- The suffix ends before Gloas.
    (beforeGloas : finalState.fork < .glamsterdam)
    -- The final state is at most one week (1,575 epochs) after the start of the attack.
    (withinWeek : (getCurrentEpoch finalState.state).toNat ≤
      (getCurrentEpoch windowStart.state).toNat + 1575)
    -- Total active balance stays at least 1,000,000 ETH throughout the attack and suffix.
    (activeFloor : ∀ state ∈ (attack.append after).states,
      1000000 * 1000000000 ≤ activeBalanceTotal state.state)
    -- The set of validators slashed during the attack.
    (offenders : Finset ValidatorIndex)
    -- At least 450,000 validators are slashed during the attack.
    (manyOffenders : 450000 ≤ offenders.card)
    -- Every offender meets the slashing, balance, inactivity-score, and credential conditions.
    (slashed : ∀ index ∈ offenders, MassSlashingOffender attack index)
    -- Unslashed voting stake stays at most 23.3 million ETH after the attack.
    (unslashedBound : ∀ state ∈ after.states,
      unslashedVotingStake state ≤ 23300000 * 1000000000) :
    -- The current justified checkpoint stays unchanged from the end of the attack.
    finalState.state.currentJustifiedCheckpoint =
      windowEnd.state.currentJustifiedCheckpoint := by
  have mono : ∀ state ∈ after.states,
      (getCurrentEpoch state.state).toNat ≤ (getCurrentEpoch finalState.state).toNat := by
    intro state mem
    clear activeFloor slashed withinWeek manyOffenders unslashedBound
    induction after with
    | nil =>
      obtain rfl := List.mem_singleton.mp mem
      exact le_rfl
    | @snoc a b r st ih =>
      rcases List.mem_append.mp mem with mem | mem
      · exact (ih (Nat.lt_of_le_of_lt st.chainStep.fork_le beforeGloas) mem).trans
          (Seats.epoch_le_of_step st)
      · obtain rfl := List.mem_singleton.mp mem
        exact le_rfl
  refine massSlashing_halts_justification genesis before attack after electra beforeGloas
    withinWeek activeFloor offenders slashed fun state mem => ?_
  have bound := unslashedBound state mem
  have epLe := mono state mem
  omega

end PublicTheorems

end EthLib.Consensus.DirectSafety
