module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.EpochReads
public import EthLib.Consensus.Proofs.Transition.Trace

import EthLib.Consensus.Proofs.AccountablePq.PqEntryCohortFloor
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Transition.BalanceCappedBlock
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.ExitStep
import EthLib.Consensus.Proofs.Transition.RegistryOutcomes
import EthLib.Consensus.Proofs.Transition.SlashedFlags

/-!
# Proofs: mainnet slashing cost from Electra through PQ

Bounds the loss on the first 32 ETH of a slashed non-compounding validator until it may withdraw.

The bound assumes no inactivity leak, no sync committee seat, and 30 million ETH active.

Then with at most 512 ETH slashed, its first 8,192 epochs cost at most 69,907,860 Gwei.

[EIP-2982 §Parameters][eip-2982] sets the base reward factor `2^6` that the vote penalty uses.

[eip-2982]: https://eips.ethereum.org/EIPS/eip-2982#parameters
-/

namespace EthLib.Consensus

open _root_.EthLib _root_.EthLib.Base BlockLedger EpochStage

private abbrev MainnetState := BeaconState .mainnet
private abbrev MainnetForkedState := ForkedBeaconState .mainnet

variable {config : Config} {checks : SignatureChecks} {fork : Base.Fork}
  {s t u : MainnetState fork} {n : ValidatorIndex} {i : ℕ} {v : Validator}

private abbrev balanceOf (s : MainnetState fork) (n : ValidatorIndex) :=
  actualBalanceAt ⟨fork, s⟩ n.toNat
private abbrev activationBalance := Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat

/-- The initial penalty that slashing the validator would still charge: zero once it is slashed. -/
private def initialPenaltyDue (s : MainnetState fork) (n : ValidatorIndex) : ℕ :=
  if slashedFlagAt s n.toNat = some true then 0 else
    effectiveAt ⟨fork, s⟩ n.toNat / (parameters .mainnet fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat

/-- The balance up to `MIN_ACTIVATION_BALANCE` falls by at most one initial penalty. -/
private def CappedLoss (n : ValidatorIndex) (s t : MainnetState fork) : Prop :=
  n.toNat < s.validators.data.size → BalancesMatch s →
    n.toNat < t.validators.data.size ∧ BalancesMatch t ∧
    initialPenaltyDue t n ≤ initialPenaltyDue s n ∧
    min (balanceOf s n) activationBalance + initialPenaltyDue t n ≤
      balanceOf t n + initialPenaltyDue s n

private theorem CappedLoss.refl (s : MainnetState fork) : CappedLoss n s s :=
  fun a b => ⟨a, b, le_rfl, by omega⟩

private theorem CappedLoss.trans (x : CappedLoss n s t) (y : CappedLoss n t u) :
    CappedLoss n s u := fun a b => by
  obtain ⟨a, b, c, d⟩ := x a b
  obtain ⟨a, b, e, f⟩ := y a b
  exact ⟨a, b, by omega, by omega⟩

private theorem CappedLoss.mk (f : Frame s t) (e : EffectiveKept s t)
    (h : BalancesMatch s → n.toNat < s.validators.data.size →
      min (balanceOf s n) activationBalance ≤ balanceOf t n ∨ initialPenaltyDue t n = 0 ∧
        min (balanceOf s n) activationBalance ≤ balanceOf t n + initialPenaltyDue s n) :
    CappedLoss n s t := fun a b => by
  have l := a.trans_le f.registryGrows
  have c : initialPenaltyDue t n ≤ initialPenaltyDue s n := by
    have g := f.slashed n.toNat _ _ (Array.getElem?_eq_getElem a) (Array.getElem?_eq_getElem l)
    simp only [initialPenaltyDue, slashedFlagAt, Array.getElem?_eq_getElem a,
      Array.getElem?_eq_getElem l, e _ a, Option.map_some, Option.some.injEq]
    split <;> simp_all
  exact ⟨l, f.balancesMatch b, c, by have := h b a; omega⟩

private theorem cappedBalance_le_of_ledger {c : Finset ValidatorIndex} {o z : ValidatorIndex → ℕ}
    (l : Ledger s t ∅ c 0 o z) :
    min (balanceOf s n) activationBalance ≤ balanceOf t n + z n := by
  by_cases c : n ∈ c
  · simpa using l.lowered n c (by simp)
  · exact (min_le_left _ _).trans (l.down n (by simp) c)

private theorem CappedLoss.of_ledger {c : Finset ValidatorIndex} {o : ValidatorIndex → ℕ}
    (f : Frame s t) (e : EffectiveKept s t) (l : Ledger s t ∅ c 0 o 0) : CappedLoss n s t :=
  .mk f e fun _ _ => .inl (cappedBalance_le_of_ledger l)

private theorem cappedLoss_processOperations {b : BeaconBlockBody .mainnet fork} {p : Slot}
    (ok : processOperations config checks s b p = .ok t) : CappedLoss n s t := by
  obtain ⟨_, x, y⟩ := processOperations_parts_of (CappedLoss n) (CappedLoss n) CappedLoss.refl
    CappedLoss.trans
    (fun ok => .mk (frame_processProposerSlashing ok).toFrame (effectiveKept_proposerSlashing ok)
      fun _ _ => by
        obtain ⟨_, i, v, -, f, g, ⟨w, k, m⟩, l, -⟩ := ledger_processProposerSlashing ok
        have l := cappedBalance_le_of_ledger (n := n) l
        by_cases c : n = i
        · subst c
          exact .inr ⟨by simp [initialPenaltyDue, slashedFlagAt, k, m],
            by simpa [initialPenaltyDue, slashedFlagAt, effectiveAt, f, g] using l⟩
        · exact .inl (by simpa [c] using l))
    (fun ok => .mk (frame_processAttesterSlashing ok).toFrame (effectiveKept_attesterSlashing ok)
      fun _ _ => by
        obtain ⟨_, i, -, h, -, l⟩ := ledger_processAttesterSlashing ok
        have l := cappedBalance_le_of_ledger (n := n) l
        by_cases c : n ∈ i
        · obtain ⟨v, w, f, g, k, m⟩ := h n c
          exact .inr ⟨by simp [initialPenaltyDue, slashedFlagAt, k, m],
            by simpa [initialPenaltyDue, slashedFlagAt, effectiveAt, c, f, g] using l⟩
        · exact .inl (by simpa [c] using l))
    (fun ok => .mk (frame_processAttestation ok)
        (effectiveKept_data (congrArg (·.data) (processAttestation_registry ok).1)) fun m i => by
      have g := Array.getElem?_eq_getElem (m ▸ i)
      obtain ⟨w, k, l⟩ := balanceRises_processAttestation ok n.toNat _ g
      exact .inl ((min_le_left _ _).trans
        (by simpa [actualBalanceAt, k, g] using UInt64.le_iff_toNat_le.mp l)))
    CappedLoss.refl CappedLoss.trans
    (fun ok a m => CappedLoss.of_ledger (frame_processDeposit ok).toFrame
      (effectiveKept_processDeposit ok)
      (ledger_processDeposit m ok).choose_spec.choose_spec.1 a m)
    (fun ok => CappedLoss.of_ledger (frame_processVoluntaryExit ok).toFrame
      (effectiveKept_voluntaryExit ok)
      (ledger_processVoluntaryExit ok))
    (fun ok => CappedLoss.of_ledger (frame_processBlsToExecutionChange ok).toFrame
      (effectiveKept_blsChange ok)
      (ledger_processBlsToExecutionChange ok))
    (fun ok => CappedLoss.of_ledger (frame_processExecutionRequests ok).toFrame
      (effectiveKept_requests ok)
      (ledger_processExecutionRequests ok).choose_spec.1) ok
  exact x.trans y

/-- The registry is within its limit and the validator cannot withdraw yet. -/
private def WithdrawableLater (n : ValidatorIndex) (s : MainnetState fork) : Prop :=
  s.validators.data.size ≤ 2 ^ 40 ∧
    ∀ v, s.validators.data[n.toNat]? = some v → getCurrentEpoch s < v.withdrawableEpoch

private theorem cappedLoss_processBlockExecution (el : .pectra ≤ fork) {be : .bellatrix ≤ fork}
    {e : ExecutionEngine .mainnet fork} {b : BeaconBlockBody .mainnet fork}
    (ok : processBlockExecution config checks e s b be = .ok t) (a : WithdrawableLater n s) :
    CappedLoss n s t := by
  refine .mk (frame_processBlockExecution ok).toFrame
    (effectiveKept_data (congrArg (·.data) (processBlockExecution_validators ok)))
    fun m i => .inl ?_
  obtain ⟨run, rfl⟩ := processBlockExecution_ok ok
  change _ ≤ balanceOf run.withdrawn n
  rcases processWithdrawals_balance_any_fork (run.withdrawnOk (Nat.le_trans (by decide) el)) with
    ⟨-, e⟩ | ⟨x, xO, h⟩
  · rw [e]; exact min_le_left _ _
  generalize run.withdrawn = t at h ⊢
  obtain ⟨v, f⟩ : ∃ v, s.validators.data[n.toNat]? = some v := ⟨_, Array.getElem?_eq_getElem i⟩
  obtain ⟨z, g⟩ : ∃ z, s.balances.data[n.toNat]? = some z := ⟨_, Array.getElem?_eq_getElem (m ▸ i)⟩
  have nb := isBuilderIndex_eq_false_of_lt (i.trans_le a.1)
  obtain ⟨-, h⟩ := h (.inr nb) g
  have cap : activationBalance ≤ (maxEffectiveBalanceAtFork .mainnet fork v).toNat := by
    simp only [maxEffectiveBalanceAtFork, el, ↓reduceIte, getMaxEffectiveBalance]
    split
    exacts [UInt64.le_iff_toNat_le.mp CapOrder.mainnet.compounding, le_rfl]
  suffices q : ∃ q, (withdrawnFrom q n = 0 ∨ activationBalance + withdrawnFrom q n ≤ z.toNat) ∧
      min (z.toNat - withdrawnFrom q n) (maxEffectiveBalanceAtFork .mainnet fork v).toNat ≤
        z.toNat - withdrawnFrom x.withdrawals n by
    obtain ⟨q, w, l⟩ := q
    cases k : t.balances.data[n.toNat]? <;> simp [k] at h
    simp only [actualBalanceAt, g, k, Option.map_some, Option.getD_some, h]
    omega
  by_cases gl : .glamsterdam ≤ fork
  · obtain ⟨b, _, _, q, _, _, bO, qO, l⟩ :=
      getExpectedWithdrawals_sweep_floor_builders gl xO a.1 f (a.2 _ f) g
    refine ⟨q, DirectSafety.getPendingPartialWithdrawals_reset qO (by simp [g])
      (withdrawnFrom_of_allBuilders (fun w k => ?_) nb), l⟩
    obtain ⟨_, -, e, -⟩ := getBuilderWithdrawals_pays bO w k
    rw [e, isBuilderIndex_convertBuilderIndexToValidatorIndex]
  · obtain ⟨q, _, qO, l⟩ :=
      getExpectedWithdrawals_sweep_floor (Nat.lt_of_not_le gl) xO f (a.2 _ f) g
    simp only [el, ↓reduceDIte] at qO
    exact ⟨q, DirectSafety.getPendingPartialWithdrawals_reset qO (by simp [g])
      (by simp [withdrawnFrom]), l⟩

/-- With 30 million ETH active and a zero score, rewards take at most 7,380 Gwei from 32 ETH. -/
private theorem balance_le_add_processRewardsAndPenalties {al : .altair ≤ fork}
    (ix : s.RegistryIndexable) (fv : s.validators.data[i]? = some v)
    {b : Gwei} (hb : s.balances.data[i]? = some b)
    (sc : (s.inactivityScores al).data[i]? = some 0) (li : v.effectiveBalance.toNat ≤ 32000000000)
    (st : 30000000000000000 ≤ activeBalanceTotal s)
    (ok : processRewardsAndPenalties config s = .ok t) :
    ∃ r, t.balances.data[i]? = some r ∧ b.toNat ≤ r.toNat + 7380 := by
  by_cases g : getCurrentEpoch s = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config g] at ok
    cases ok
    exact ⟨b, hb, by omega⟩
  obtain ⟨ins, atV⟩ := Array.getElem?_eq_some_iff.mp fv
  obtain ⟨fl, n, r, flO, nO, atR, eq⟩ :=
    processRewardsAndPenalties_balance_unpaid_of_altair al g ins hb ok
  rw [show List.finRange PARTICIPATION_FLAG_WEIGHTS.length =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] by decide] at flO
  simp only [List.mapM_cons, List.mapM_nil, Base.bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at flO
  obtain ⟨x, xO, _, ⟨y, yO, _, ⟨z, zO, _, rfl, rfl⟩, rfl⟩, rfl⟩ := flO
  obtain ⟨_, _, T, _, _, tO, -⟩ :=
    getFlagIndexDeltas_getD ix (rewards := x.1) (penalties := x.2) xO
  refine ⟨r, atR, ?_⟩
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil] at eq
  rcases penaltyEntries_le al ix tO xO yO zO nO ins with h | ⟨b, -, bO, h⟩
  · omega
  have m := toNat_getBaseReward_le al bO (by rwa [toNat_toUInt64_of_indexable ix ins])
  rw [← getTotalActiveBalance_toNat tO] at st
  -- One ETH earns `2^6 · 10^9` Gwei over the root of the total: at most 369 at 30 million ETH.
  have q := m.trans (Nat.mul_le_mul (Nat.div_le_div_right li)
    (Nat.div_le_div_left (Nat.le_sqrt.mpr (by omega : 173205080 * 173205080 ≤ _)) (by decide)))
  change _ ≤ 32 * 369 at q
  rw [sc] at h
  -- Missed source and target votes cost 14/64 and 26/64 of the base reward; head votes cost none.
  have w : TIMELY_SOURCE_WEIGHT.toNat + TIMELY_TARGET_WEIGHT.toNat = 40 := rfl
  have w' : WEIGHT_DENOMINATOR.toNat = 64 := rfl
  simp only [w, w', Option.map_some, Option.getD_some, UInt64.toNat_zero, Nat.mul_zero,
    Nat.zero_div] at h
  omega

/-- The correlation penalty of 32 ETH with at most `m` Gwei slashed and 30 million ETH active. -/
-- From Electra, each ETH pays 3 times the slashed balance, at most the total, over the total ETH.
private abbrev correlationBound (m : ℕ) : ℕ := 3 * m / 30000000 * 32
private abbrev epochNat (x : MainnetForkedState) : ℕ := (getCurrentEpoch x.state).toNat
private abbrev ZeroScore (n : ValidatorIndex) (x : MainnetForkedState) : Prop :=
  ∀ h, (x.state.inactivityScores h).data[n.toNat]? = some 0

/-- No leak, no sync committee seat, 30 million ETH active, and at most `m` Gwei slashed. -/
private abbrev QuietWindow (n : ValidatorIndex) (m : ℕ) (z : MainnetForkedState) : Prop :=
  isInInactivityLeak z.state ≠ .ok true ∧ (∀ h, syncSeats z.state h n.toNat = 0) ∧
    30000000000000000 ≤ activeBalanceTotal z.state ∧
    ∀ S, slashingsSum z.state = .ok S → S.toNat ≤ m

/-- The validator is slashed, exiting, withdrawable at `W`, with at most 32 ETH effective. -/
private abbrev SlashedExiting (n : ValidatorIndex) (W : Epoch) (z : MainnetForkedState) : Prop :=
  Invariant z.state ∧ .pectra ≤ z.fork ∧ ∃ v, z.state.validators.data[n.toNat]? = some v ∧
    v.slashed = true ∧ v.withdrawableEpoch = W ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
    v.effectiveBalance.toNat ≤ 32000000000

variable (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤
    config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
include recovers

/-- Outside an inactivity leak, a zero inactivity score stays zero. -/
private theorem zeroScore_processInactivityUpdates {al : .altair ≤ fork}
    (ins : i < s.validators.data.size) (calm : isInInactivityLeak s ≠ .ok true)
    (hx : (s.inactivityScores al).data[i]? = some 0)
    (ok : processInactivityUpdates config s al = .ok t) :
    (t.inactivityScores al).data[i]? = some 0 := by
  by_cases g : getCurrentEpoch s = GENESIS_EPOCH
  · rw [processInactivityUpdates_genesis al g] at ok
    cases ok
    exact hx
  obtain ⟨l, -, keep, upd⟩ := processInactivityUpdates_scores g ok
  by_cases m : ∃ j ∈ l, j.toNat = i
  · obtain ⟨j, m, rfl⟩ := m
    obtain ⟨_, k, a, y, _, kO, rd, rd', val⟩ := upd j m
    cases k
    · cases rd.symm.trans hx
      rw [rd', Option.some.injEq, ← UInt64.toNat_inj, val]
      split <;> simp
      omega
    · exact absurd kO calm
  · rwa [keep i fun j h e => m ⟨j, h, e⟩]

/-- An epoch costs at most 7,380 Gwei plus the correlation penalty, at most 32 ETH effective. -/
private theorem balance_le_add_processEpoch {W : Epoch} {m : ℕ} {al}
    (ok : processEpoch config checks s = .ok t) (q : QuietWindow n m ⟨fork, s⟩)
    (h : SlashedExiting n W ⟨fork, s⟩)
    (ey : epochNat ⟨fork, s⟩ < W.toNat) (hx : (s.inactivityScores al).data[n.toNat]? = some 0) :
    actualBalanceAt ⟨fork, s⟩ n.toNat ≤ actualBalanceAt ⟨fork, t⟩ n.toNat + 7380 +
        (if W.toNat = epochNat ⟨fork, s⟩ + 4096 then correlationBound m else 0) ∧
      (t.inactivityScores al).data[n.toNat]? = some 0 := by
  obtain ⟨calm, -, st, hS⟩ := q
  obtain ⟨inv, el, v, fv, sv, rfl, xv, li⟩ := h
  dsimp only at *
  generalize n.toNat = i at *
  have ins := (Array.getElem?_eq_some_iff.mp fv).1
  have altairRun := ok
  rw [processEpoch_of_altair al] at altairRun
  obtain ⟨j, z, jO, zO, kz⟩ := scoreKept_processEpochAltair altairRun ins
  rw [processEpochAltair_eq_run] at altairRun
  obtain ⟨⟨j', jO', z', zO', w, wO, r, rO, p, pO, h, hO, d, dO, c, cO, q, qO, a, aO, u, uO,
    lO⟩⟩ := (EpochTrace.run_ok_iff.mp altairRun).through_payments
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
  have cj : isInInactivityLeak j' ≠ .ok true := fun lk => by
    obtain ⟨o, oO, fr⟩ := processEpoch_frame ok
    cases oO.symm.trans jO
    have up := (processEpoch_invariant inv ok).2.2.2.2.1
    rw [fr.finalized] at up
    exact calm (isInInactivityLeak_of_slot_le lk (by rw [je]) up)
  have ix {o : MainnetState fork} (e : o.validators.data.size = s.validators.data.size) :
      o.RegistryIndexable := by
    rw [BeaconState.RegistryIndexable, e]; exact inv.registryIndexable
  have hy := zeroScore_processInactivityUpdates recovers (by rw [je]; exact ins) cj
    (by rw [je]; exact hx) zO
  have fw : w.validators.data[i]? = some v := wv ▸ fv
  obtain ⟨b, hb⟩ : ∃ b, z'.balances.data[i]? = some b :=
    ⟨_, Array.getElem?_eq_getElem (by rw [zb, inv.balancesMatch]; exact ins)⟩
  obtain ⟨b1, hb1, le1⟩ := balance_le_add_processRewardsAndPenalties (al := al) (ix (by rw [zv]))
    (by rw [zv]; exact fv) hb hy li
    (by unfold activeBalanceTotal isActiveAt getCurrentEpoch at st ⊢; rwa [zv, zs]) wO
  obtain ⟨rk, -⟩ := processRegistryUpdates_kept rO
  have sk := stepKeeps_processRegistryUpdates rO
  have re : getCurrentEpoch r = getCurrentEpoch s := by rw [getCurrentEpoch, sk.2.1, ws]; rfl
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
  have hS := hS S
    (by rw [← sO, slashingsSum, slashingsSum, (processRegistryUpdates_fields rO).1, wf, zf, je])
  have hT : activeBalanceTotal s = T.toNat := by
    have e : activeBalanceTotal s = activeBalanceTotal w := by
      unfold activeBalanceTotal isActiveAt getCurrentEpoch; rw [wv, ws]
    rw [getTotalActiveBalance_toNat tO, e]
    exact (activeBalanceTotal_eq (by rw [getCurrentEpoch, sk.2.1]; rfl) sk.2.2
      (effectiveKept_registry rO) sk.1).symm
  have three : (parameters .mainnet fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat = 3 := by
    simp [parameters, show Fork.bellatrix ≤ fork from Nat.le_trans (by decide) el]; rfl
  have inc : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 1000000000 := rfl
  have lim : min (S.toNat * 3) T.toNat / (T.toNat / 1000000000) *
      (v.effectiveBalance.toNat / 1000000000) ≤ correlationBound m :=
    Nat.mul_le_mul (Nat.div_le_div ((min_le_left _ _).trans (by omega)) (by omega) (by decide))
      (by omega)
  obtain ⟨o, k, eq⟩ := (each i).1 (Array.getElem?_eq_some_iff.mp f1).1
  cases f1.symm.trans k
  rw [re, same.2.1, processRegistryUpdates_balances rO, hb1] at eq
  cases hp : p.balances.data[i]? <;> simp only [hp, Option.map_none, Option.map_some,
    Option.some.injEq, reduceCtorEq] at eq
  rename_i b2
  have hk : h.validators = p.validators ∧ h.balances = p.balances := by
    split at hO
    exacts [processEth1DataReset_frame hO ▸ ⟨rfl, rfl⟩, hO ▸ ⟨rfl, rfl⟩]
  have kh := rk.trans (.of_eq (hk.1.trans (by rw [pf])))
  obtain ⟨dv, db, -⟩ := processPendingDeposits_balanceNotLowered dO
    (Array.getElem?_eq_some_iff.mp (kh i v fw).choose_spec.1).1
  obtain ⟨v2, f2, -, -, -, s4⟩ := kh.trans dv i v fw
  have ck : BalanceNotLowered i d c := fun e h => by
    obtain ⟨o, g, l⟩ := balance_processPendingConsolidations cO f2 (.inl (s4.trans sv)) h
    exact ⟨o, g, UInt64.le_iff_toNat_le.mpr l⟩
  have qk : q.balances = c.balances := by
    split at qO
    exacts [processBuilderPendingPayments_eq qO ▸ rfl, qO ▸ rfl]
  obtain ⟨b3, hb3, le3⟩ := ((BalanceNotLowered.of_balances hk.2 i).trans <| db.trans <| ck.trans
    (.of_balances ((sameBalancesRegistryScores_between aO).1.trans qk) i)) b2 hp
  refine ⟨?_, (kz al).trans hy⟩
  have := UInt64.le_iff_toNat_le.mp le3
  simp only [SlashingPenaltyDue, rw1, same.2.2.2, three, inc] at eq ⊢
  simp only [actualBalanceAt, (sameBalancesRegistryScores_tail al lO).1,
    processEffectiveBalanceUpdates_balances uO, hb3, ← zb, hb, Option.map_some, Option.getD_some]
  have h : (Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat = 4096 := rfl
  have h : v.slashed = true ∧ getCurrentEpoch s + Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR / 2 =
      v.withdrawableEpoch ↔ v.withdrawableEpoch.toNat = epochNat ⟨fork, s⟩ + 4096 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_add, h]
    have := v.withdrawableEpoch.toNat_lt
    simp only [sv, true_and, epochNat] at *
    omega
  simp only [h] at eq
  split at eq <;> simp only [*, ↓reduceIte] <;> omega

omit recovers

/-- Since epoch `e`, the first 32 ETH of `X` lost at most `c`, the votes, and the correlation. -/
private def CostBound (c : ℕ) (W : Epoch) (n : ValidatorIndex) (m X e : ℕ)
    (y : MainnetForkedState) : Prop :=
  e ≤ epochNat y ∧ ZeroScore n y ∧
    min X 32000000000 ≤ actualBalanceAt y n.toNat + c + (epochNat y - e) * 7380 +
      if W.toNat < epochNat y + 4096 then correlationBound m else 0

variable {b x y : MainnetForkedState} {W : Epoch} {c m X e E : ℕ}

private theorem CostBound.of (h : CostBound c W n m X e x) (el : .pectra ≤ x.fork)
    (a : y.state.slot = x.state.slot) (b : y.state.balances.data = x.state.balances.data)
    (d : ∀ k l, (y.state.inactivityScores k).data = (x.state.inactivityScores l).data) :
    CostBound c W n m X e y := by
  unfold CostBound epochNat getCurrentEpoch actualBalanceAt at *
  rw [a, b]
  exact ⟨h.1, fun k => d k (Nat.le_trans (by decide) el) ▸ h.2.1 _, h.2.2⟩

private theorem costBound_upgradeNext {z : {z : MainnetForkedState // x.fork < z.fork}}
    (el : .pectra ≤ x.fork) (ok : upgradeNext config checks x = .ok z)
    (h : CostBound c W n m X e x) : CostBound c W n m X e z.val := by
  obtain ⟨f, s⟩ := x
  cases f <;> first
    | exact absurd (show Fork.pectra ≤ _ from el) (by dsimp only; decide)
    | obtain ⟨u, uO, ⟨⟩⟩ := Base.bind_ok_iff.mp ok
    | cases ok
  · simp only [upgradeToFulu, Base.bind_ok_iff, pure, Except.pure, Except.ok.injEq] at uO
    obtain ⟨_, _, rfl⟩ := uO
    exact h.of el rfl rfl fun _ l => by simp [carryFields, carryList, l]
  · unfold upgradeToGloas at uO
    obtain ⟨_, -, uO⟩ := Base.bind_ok_iff.mp uO
    obtain ⟨_, -, uO⟩ := Base.bind_ok_iff.mp uO
    obtain ⟨⟨_, _, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec uO
    exact h.of el rfl rfl fun _ _ => rfl
  · cases upgradeToHeze_ok_iff.mp uO
    exact h.of el rfl rfl fun _ _ => rfl
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, rfl⟩ := upgradeToPq_ok_iff.mp uO
    exact h.of el rfl rfl fun _ _ => rfl

include recovers

private theorem costBound_advanceSlotAcross (ok : advanceSlotAcross config checks x = .ok y)
    (q : QuietWindow n m x) (h : SlashedExiting n W x)
    (ey : epochNat x < W.toNat) (p : CostBound c W n m X e x) : CostBound c W n m X e y := by
  obtain ⟨f, s⟩ := x
  obtain ⟨t, sO, uO⟩ := Base.bind_ok_iff.mp ok
  refine (processUpgrades_induction
    (property := fun z => .pectra ≤ z.fork ∧ CostBound c W n m X e z)
    (fun {_ q} w ok => ⟨Nat.le_trans w.1 q.property.le, costBound_upgradeNext w.1 ok w.2⟩)
    (forked := ⟨f, t⟩) ⟨h.2.1, ?_⟩ uO).2
  obtain ⟨run, rfl⟩ := advanceSlot_steps sO
  have a := getCurrentEpoch_toNat run.result
  change epochNat ⟨f, run.result⟩ = run.next.toNat / _ at a
  rw [run.next_toNat, Nat.succ_div, ← run.next_toNat, ← getCurrentEpoch_toNat] at a
  change _ = epochNat ⟨f, s⟩ + _ at a
  obtain ⟨_, cE⟩ := processSlot_ok run.cachedOk
  obtain ⟨p1, hx, p2⟩ := p
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨d, eO⟩ | ⟨d, eO⟩
  · rw [ite_eq_left (Nat.dvd_of_mod_eq_zero (by simpa using congrArg UInt64.toNat d))] at a
    have hc := (frame_processSlot run.cachedOk).invariant h.1
    rw [cE] at eO hc
    obtain ⟨h1, h2⟩ := balance_le_add_processEpoch recovers eO q ⟨hc, h.2⟩ ey
      (hx (Nat.le_trans (by decide) h.2.1))
    change actualBalanceAt ⟨f, s⟩ _ ≤ actualBalanceAt ⟨f, run.result⟩ _ + _ +
      if _ = epochNat ⟨f, s⟩ + _ then _ else _ at h1
    refine ⟨by omega, fun _ => h2, ?_⟩
    split at h1 <;> split at p2 <;> split <;> omega
  · rw [cE] at eO
    refine ⟨by omega, fun k => ?_, ?_⟩
    · change (run.epoched.inactivityScores k).data[n.toNat]? = _
      rw [eO]
      exact hx k
    · have b : actualBalanceAt ⟨f, run.result⟩ n.toNat = actualBalanceAt ⟨f, s⟩ n.toNat := by
        change actualBalanceAt ⟨f, run.epoched⟩ _ = _
        rw [eO]; rfl
      split at p2 <;> split <;> omega

omit recovers

/-- A block costs a validator without a sync committee seat at most one initial penalty. -/
private theorem costBound_processBlock {e : ExecutionEngine .mainnet fork}
    {b : BeaconBlock .mainnet fork} (ok : processBlock config checks e s b = .ok t)
    (el : .pectra ≤ fork) (seat : ∀ h, syncSeats t h n.toNat = 0) (a : WithdrawableLater n s)
    (o : n.toNat < s.validators.data.size) (inv : Invariant s)
    (h : CostBound c W n m X E ⟨fork, s⟩) :
    CostBound (c + initialPenaltyDue s n) W n m X E ⟨fork, t⟩ := by
  have q {s t : MainnetState fork} (r : CappedLoss n s t) (e : t.validators = s.validators)
      (f : t.slot = s.slot) (a : WithdrawableLater n s) :
      CappedLoss n s t ∧ WithdrawableLater n t :=
    ⟨r, by rw [e]; exact a.1, by rw [e, getCurrentEpoch, f]; exact a.2⟩
  have k {s t : MainnetState fork} (f : BlockFrame s t) (e : t.validators = s.validators)
      (l : Ledger s t ∅ ∅ 0 0 0) :
      WithdrawableLater n s → CappedLoss n s t ∧ WithdrawableLater n t :=
    q (CappedLoss.of_ledger f.toFrame (effectiveKept_data (congrArg (·.data) e)) l) e f.slot
  obtain ⟨x, y, -, -, sy, i, j, -⟩ := processBlock_parts_of
    (fun s t => WithdrawableLater n s → CappedLoss n s t ∧ WithdrawableLater n t)
    (CappedLoss n) (fun _ _ => True)
    (fun st => st.step_of _ (fun s a => ⟨.refl s, a⟩)
      (fun x y a => ⟨(x a).1.trans (y (x a).2).1, (y (x a).2).2⟩)
      (fun gl ok a => by
        have f := (frame_processParentExecutionPayload ok).toFrame
        have e := effectiveKept_parentPayload ok
        refine ⟨CappedLoss.of_ledger f e.1 (ledger_processParentExecutionPayload ok).choose_spec.1,
          e.2 ▸ a.1, fun w h => ?_⟩
        have g := e.2 ▸ (Array.getElem?_eq_some_iff.mp h).1
        obtain ⟨w', h', c⟩ := processParentExecutionPayload_withdrawableLate ok _ _
          (Array.getElem?_eq_getElem g)
        cases h.symm.trans h'
        rw [getCurrentEpoch, f.slot]
        exact c.elim (· ▸ a.2 _ (Array.getElem?_eq_getElem g)) id)
      (fun ok => k (frame_processBlockHeader ok)
        (by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok; rfl) (ledger_processBlockHeader ok))
      (fun _ ok a => q (cappedLoss_processBlockExecution el ok a)
        (processBlockExecution_validators ok) (frame_processBlockExecution ok).slot a)
      (fun ok => k (frame_processRandao ok)
        (by obtain ⟨_, rfl⟩ := processRandao_eq ok; rfl) (ledger_processRandao ok))
      (fun _ ok => k (frame_processEth1Data ok)
        (by obtain ⟨_, _, r⟩ := processEth1Data_eq ok; exact r ▸ rfl) (ledger_processEth1Data ok)))
    cappedLoss_processOperations (fun _ => trivial) (fun _ => trivial) ok
  have r : CappedLoss n y t := by
    split at sy
    · rename_i h
      obtain ⟨_, _, _, c, -, -, -, d, l⟩ := ledger_processSyncAggregate sy
      refine .mk (frame_processSyncAggregate sy).toFrame
        (effectiveKept_data (congrArg (·.data) (processSyncAggregate_kept sy).1)) fun _ _ => .inl ?_
      have d := d n
      have l := l.down n (by simp) (by simp)
      rw [seat h, Nat.zero_mul] at d
      change balanceOf y n ≤ balanceOf t n + c n + 0 at l
      omega
    · cases sy
      exact .refl _
  obtain ⟨-, -, -, r⟩ := ((i a).1.trans j).trans r o inv.balancesMatch
  have a : epochNat ⟨fork, t⟩ = epochNat ⟨fork, s⟩ := by
    rw [epochNat, getCurrentEpoch, (frame_processBlock ok).slot]; rfl
  have t : activationBalance = 32000000000 := rfl
  have := h.2.2
  refine ⟨a ▸ h.1, fun k => scoreKept_processBlock ok o k ▸ h.2.1 k, ?_⟩
  rw [a]
  simp only [balanceOf, t] at r
  omega

include recovers

private theorem costBound_of_run (r : Run config checks b y)
    (I : ∀ {z}, Run config checks b z → SlashedExiting n W z) (h : CostBound c W n m X e b)
    (ey : epochNat y < W.toNat) (small : y.state.validators.data.size ≤ 2 ^ 40)
    (q : ∀ z, Run config checks b z → Run config checks z y → QuietWindow n m z) :
    CostBound c W n m X e y := by
  have caps := CapOrder.mainnet
  induction r with
  | nil => exact h
  | @snoc z y r st ih =>
    have x := st.exitStep caps
    have f : epochNat z ≤ epochNat y := UInt64.le_iff_toNat_le.mp x.forward
    have ih := ih (by omega) (x.size.trans small) fun z' r' r'' => q z' r' (r''.snoc st)
    cases st with
    | slot ok =>
      exact costBound_advanceSlotAcross recovers ok (q _ r (.snoc .nil (.slot ok))) (I r)
        (by omega) ih
    | @block k s' _ engine signed due ok =>
      have qy := q _ (r.snoc (.block engine signed due ok)) .nil
      obtain ⟨inv, el', v, hv, sv, wv, -⟩ := I r
      obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
      have o : initialPenaltyDue s' n = 0 := by simp [initialPenaltyDue, slashedFlagAt, hv, sv]
      have later : WithdrawableLater n s' := ⟨x.size.trans small, fun u h => by
        cases h.symm.trans hv
        exact wv ▸ UInt64.lt_iff_toNat_lt.mpr (f.trans_lt ey)⟩
      have := costBound_processBlock br.processedOk el' qy.2.1 later
        (Array.getElem?_eq_some_iff.mp hv).1 inv ih
      rwa [o] at this

omit recovers

public section

/-- Bounds the loss on the first 32 ETH of a slashed validator, from Electra until withdrawal. -/
theorem slashingCost_le_of_run {config : Config} {checks : SignatureChecks}
    {genesis before slashing last final : ForkedBeaconState .mainnet}
    -- The chain starts from a valid genesis state.
    (started : Genesis config checks genesis)
    -- A run from genesis reaches the state before the slashing.
    (reached : Run config checks genesis before)
    -- The state before the slashing is at Electra or a later fork.
    (electra : .pectra ≤ before.fork)
    -- The configured minimum withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- One step slashes the validator at `index`.
    (step : Step config checks before slashing) {index : ValidatorIndex} {old validator : Validator}
    -- The validator is present before the slashing step.
    (found : before.state.validators.data[index.toNat]? = some old)
    -- The validator is not yet slashed before the step.
    (clean : old.slashed = false)
    -- The validator record after the step is `validator`.
    (now : slashing.state.validators.data[index.toNat]? = some validator)
    -- The step marks the validator as slashed.
    (flagged : validator.slashed = true)
    -- The validator does not use compounding withdrawal credentials.
    (plain : hasCompoundingWithdrawalCredential validator = false)
    -- Its inactivity score is zero before the slashing.
    (score : ∀ altair, (before.state.inactivityScores altair).data[index.toNat]? = some 0)
    -- The configured inactivity recovery rate is at least the inactivity bias.
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    -- A run continues from the slashing to `last`.
    (tail : Run config checks slashing last)
    -- The state `last` is still before the withdrawable epoch.
    (waiting : getCurrentEpoch last.state < validator.withdrawableEpoch)
    -- The final state is `last`, or one slot advance after it, before any block can withdraw.
    (finalAdvance : final = last ∨ advanceSlotAcross config checks last = .ok final)
    -- The registry of `last` is within its limit of `2^40` validators.
    (withinLimit : last.state.RegistryWithinLimit) {slashed : ℕ}
    -- Every state from the slashing to `last` meets four conditions.
    (quietSuffix : ∀ state, Run config checks slashing state → Run config checks state last →
      -- The chain is not in an inactivity leak.
      isInInactivityLeak state.state ≠ .ok true ∧
      -- The validator holds no sync committee seat.
      (∀ altair, syncSeats state.state altair index.toNat = 0) ∧
      -- At least 30 million ETH is active.
      30000000000000000 ≤ activeBalanceTotal state.state ∧
      -- The slashings vector holds at most `slashed` Gwei.
      ∀ sum, slashingsSum state.state = .ok sum → sum.toNat ≤ slashed) :
    -- The current epoch of a state.
    let epoch (state : ForkedBeaconState .mainnet) := (getCurrentEpoch state.state).toNat
    -- The validator balance at a state.
    let balance (state : ForkedBeaconState .mainnet) := actualBalanceAt state index.toNat
    -- The loss on its first 32 ETH is at most the sum of three penalties.
    min (balance before) 32000000000 ≤ balance final +
      -- The initial penalty: 32 ETH over `2^12` (Electra, §Presets, Rewards and penalties).
      7812500 +
      -- Per epoch, 40/64 (Altair, §Constants) of a base reward of at most `32 · 369` Gwei.
      (epoch final - epoch before) * 7380 +
      -- One correlation penalty, half of `2^13` epochs (Phase 0, §Presets) before withdrawal.
      (if validator.withdrawableEpoch.toNat < epoch final + 4096 then
        -- Its factor is 3 (Bellatrix, §Presets, Rewards and penalties), over 30 million ETH.
        3 * slashed / 30000000 * 32 else 0) := by
  intro epoch balance
  have small : last.state.validators.data.size ≤ 2 ^ 40 := withinLimit
  have caps := CapOrder.mainnet
  have x := step.exitStep caps
  obtain ⟨ex, -⟩ := (x.withdrawal _ _ _ found now).2 delay clean flagged
  have inv := reached.invariant started.invariant
  have i := (Array.getElem?_eq_some_iff.mp found).1
  have el := Nat.le_trans electra step.chainStep.fork_le
  have pre := reached.snoc step
  have I : ∀ {z}, Run config checks slashing z →
      SlashedExiting index validator.withdrawableEpoch z := by
    intro z r
    have x := r.exitStep caps
    have h := Array.getElem?_eq_getElem ((Array.getElem?_eq_some_iff.mp now).1.trans_le x.size)
    obtain ⟨h1, h2⟩ := r.slashed_withdrawable_eq caps _ _ _ now h flagged ex
    obtain ⟨h3, -, h4⟩ := x.exits _ _ _ now h ex
    have f : .pectra ≤ z.fork := Nat.le_trans el (fork_le_of_chainSteps r.chainSteps)
    refine ⟨(pre.append r).invariant started.invariant, f, _, h, h1, h2, h3, ?_⟩
    have l := UInt64.le_iff_toNat_le.mp ((pre.append r).effectiveBalance_capped started caps _
      (Array.mem_of_getElem? h))
    simp [maxEffectiveBalanceAtFork, f, getMaxEffectiveBalance,
      Bool.eq_false_iff.mpr (mt h4 (by simp [plain]))] at l
    exact l
  let F :=
    CostBound 7812500 validator.withdrawableEpoch index slashed (balance before) (epoch before)
  have first : F slashing := by
    cases step with
    | slot ok =>
      have := slashedFlagAt_advanceSlotAcross ok index.toNat
      simp [slashedFlagAt, found, now, clean, flagged] at this
    | @block f s _ engine signed due ok =>
      obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨h1, h2, h3⟩ := costBound_processBlock (c := 0) (m := slashed)
        (W := validator.withdrawableEpoch) (X := balance ⟨f, s⟩) (E := epoch ⟨f, s⟩)
        br.processedOk electra (quietSuffix _ .nil tail).2.1
        ⟨x.size.trans ((tail.exitStep caps).size.trans small), fun u h => by
          cases h.symm.trans found
          by_contra l
          have l := UInt64.not_lt.mp l
          simpa [flagged] using (x.retired _ _ _ found now (UInt64.le_trans (inv.exitsOrdered _
            (Array.mem_of_getElem? found)) l) clean l).1⟩ i inv
          ⟨le_rfl, score, by dsimp only [balance]; omega⟩
      have o : initialPenaltyDue s index ≤ 7812500 := by
        obtain ⟨-, -, v, hv, -, -, -, li⟩ := I .nil
        have e : effectiveAt ⟨f, s⟩ index.toNat ≤ 32000000000 := by
          rw [← effectiveKept_processBlock br.processedOk _ i]
          change effectiveAt ⟨f, br.result⟩ _ ≤ _
          simpa [effectiveAt, hv] using li
        have q : (parameters .mainnet f).MIN_SLASHING_PENALTY_QUOTIENT.toNat = 4096 := by
          rw [minSlashingPenaltyQuotient_of_electra electra]; rfl
        simp only [initialPenaltyDue, q]
        split <;> omega
      exact ⟨h1, h2, h3.trans (by gcongr; omega)⟩
  have ey := UInt64.lt_iff_toNat_lt.mp waiting
  have k := costBound_of_run recovers tail I first ey small quietSuffix
  replace k : F final := by
    rcases finalAdvance with rfl | ok
    exacts [k, costBound_advanceSlotAcross recovers ok (quietSuffix _ tail .nil) (I tail) ey k]
  obtain ⟨-, -, k⟩ := k
  exact k

end

end EthLib.Consensus
