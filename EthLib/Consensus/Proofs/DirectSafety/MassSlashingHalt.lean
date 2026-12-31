module

public import EthLib.Consensus.Proofs.DirectSafety.MassSlashing
public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.EpochReads
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Transition.BalanceCappedBlock
import EthLib.Consensus.Proofs.Transition.BalanceCappedWithdrawals
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.EffectiveFall
import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
import EthLib.Consensus.Proofs.Transition.RegistryOutcomes
import EthLib.Consensus.Proofs.Transition.SlashedExit
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import Mathlib.Tactic.Linarith

/-!
# Mass slashing justification halt

On Electra and Fulu, a mass slashing can keep mainnet from justifying a new checkpoint for a week.

Slashed validators stay in the active balance until they exit, and their votes do not count.

[EIP-7251] caps the exits at 256 ETH per epoch, so the slashed stake leaves slowly.

While it is more than a third of the active balance, no new checkpoint reaches two thirds.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#specification
-/

set_option autoImplicit false

namespace EthLib.Consensus.DirectSafety

/-- The current epoch of a state, as a natural number. -/
private abbrev epochOf (x : ForkedBeaconState .mainnet) : ℕ := (getCurrentEpoch x.state).toNat

namespace Floor

section
open EthLib EthLib.Base EthLib.Consensus BlockLedger EpochStage

variable {config : Config} {checks : SignatureChecks} {fork : Fork}
  {s t u : BeaconState .mainnet fork} {n : ValidatorIndex} {i : ℕ} {v : Validator}

/-- The balance of a validator, or zero when it has none. -/
private abbrev balanceOf (s : BeaconState .mainnet fork) (n : ValidatorIndex) :=
  actualBalanceAt ⟨fork, s⟩ n.toNat

/-- The activation balance on mainnet, 32 ETH. -/
private abbrev activationBalance := Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat

/-- The initial penalty that a slashing would still take from a validator: none once slashed. -/
private def initialPenaltyDue (s : BeaconState .mainnet fork) (n : ValidatorIndex) : ℕ :=
  if slashedFlagAt s n.toNat = some true then 0 else
    effectiveAt ⟨fork, s⟩ n.toNat / (parameters .mainnet fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat

/-- The balance up to 32 ETH falls by at most one initial penalty. -/
private def PenaltyFloor (n : ValidatorIndex) (s t : BeaconState .mainnet fork) : Prop :=
  n.toNat < s.validators.data.size → BalancesMatch s →
    n.toNat < t.validators.data.size ∧ BalancesMatch t ∧
      initialPenaltyDue t n ≤ initialPenaltyDue s n ∧
      min (balanceOf s n) activationBalance + initialPenaltyDue t n ≤
        balanceOf t n + initialPenaltyDue s n

private theorem PenaltyFloor.refl (s : BeaconState .mainnet fork) : PenaltyFloor n s s :=
  fun a b => ⟨a, b, le_rfl, by omega⟩

private theorem PenaltyFloor.trans (x : PenaltyFloor n s t) (y : PenaltyFloor n t u) :
    PenaltyFloor n s u := fun a b => by
  obtain ⟨a, b, c, d⟩ := x a b
  obtain ⟨a, b, e, f⟩ := y a b
  exact ⟨a, b, by omega, by omega⟩

/-- A step that keeps the activation part of the balance, or slashes and charges one penalty. -/
private theorem PenaltyFloor.mk (f : Frame s t) (e : EffectiveKept s t)
    (h : BalancesMatch s → n.toNat < s.validators.data.size →
      min (balanceOf s n) activationBalance ≤ balanceOf t n ∨
        initialPenaltyDue t n = 0 ∧
          min (balanceOf s n) activationBalance ≤ balanceOf t n + initialPenaltyDue s n) :
    PenaltyFloor n s t := fun a b => by
  have l := a.trans_le f.registryGrows
  have c : initialPenaltyDue t n ≤ initialPenaltyDue s n := by
    have g := f.slashed n.toNat _ _ (Array.getElem?_eq_getElem a) (Array.getElem?_eq_getElem l)
    simp only [initialPenaltyDue, slashedFlagAt, Array.getElem?_eq_getElem a,
        Array.getElem?_eq_getElem l, e _ a, Option.map_some, Option.some.injEq]
    split <;> simp_all
  exact ⟨l, f.balancesMatch b, c, by have := h b a; omega⟩

/-- A ledger that credits nobody keeps the activation part of the balance, less its debits. -/
private theorem ledger_activationFloor {c : Finset ValidatorIndex} {o z : ValidatorIndex → ℕ}
    (l : Ledger s t ∅ c 0 o z) :
    min (balanceOf s n) activationBalance ≤ balanceOf t n + z n := by
  by_cases c : n ∈ c
  · simpa using l.lowered n c (by simp)
  · exact (min_le_left _ _).trans (l.down n (by simp) c)

private theorem PenaltyFloor.of_ledger {c : Finset ValidatorIndex} {o : ValidatorIndex → ℕ}
    (f : Frame s t) (e : EffectiveKept s t) (l : Ledger s t ∅ c 0 o 0) :
    PenaltyFloor n s t := .mk f e fun _ _ => .inl (ledger_activationFloor l)

/-- The operations of a block take at most one initial penalty from a validator. -/
private theorem PenaltyFloor.processOperations {b : BeaconBlockBody .mainnet fork} {p : Slot}
    (ok : processOperations config checks s b p = .ok t) : PenaltyFloor n s t := by
  obtain ⟨_, x, y⟩ := processOperations_parts_of (PenaltyFloor n)
      (PenaltyFloor n) PenaltyFloor.refl PenaltyFloor.trans
    (fun ok => .mk (frame_processProposerSlashing ok).toFrame (effectiveKept_proposerSlashing ok)
      fun _ _ => by
        obtain ⟨_, i, v, -, f, g, ⟨w, k, m⟩, l, -⟩ := ledger_processProposerSlashing ok
        have l := ledger_activationFloor (n := n) l
        by_cases c : n = i
        · subst c
          refine .inr ⟨by simp [initialPenaltyDue, slashedFlagAt, k, m], ?_⟩
          simpa [initialPenaltyDue, slashedFlagAt, effectiveAt, f, g] using l
        · exact .inl (by simpa [c] using l))
    (fun ok => .mk (frame_processAttesterSlashing ok).toFrame (effectiveKept_attesterSlashing ok)
      fun _ _ => by
        obtain ⟨_, i, -, h, -, l⟩ := ledger_processAttesterSlashing ok
        have l := ledger_activationFloor (n := n) l
        by_cases c : n ∈ i
        · obtain ⟨v, w, f, g, k, m⟩ := h n c
          refine .inr ⟨by simp [initialPenaltyDue, slashedFlagAt, k, m], ?_⟩
          simpa [initialPenaltyDue, slashedFlagAt, effectiveAt, c, f, g] using l
        · exact .inl (by simpa [c] using l))
    (fun ok => .mk (frame_processAttestation ok)
        (effectiveKept_data (congrArg (·.data) (processAttestation_registry ok).1)) fun m i => by
      obtain ⟨w, k, l⟩ := balanceRises_processAttestation ok n.toNat _
          (Array.getElem?_eq_getElem (m ▸ i))
      exact .inl ((min_le_left _ _).trans
          (by simpa [actualBalanceAt, k, Array.getElem?_eq_getElem (m ▸ i)] using
          UInt64.le_iff_toNat_le.mp l)))
    PenaltyFloor.refl PenaltyFloor.trans
    (fun ok a m => PenaltyFloor.of_ledger (frame_processDeposit ok).toFrame
        (effectiveKept_processDeposit ok)
      (ledger_processDeposit m ok).choose_spec.choose_spec.1 a m)
    (fun ok => PenaltyFloor.of_ledger (frame_processVoluntaryExit ok).toFrame
        (effectiveKept_voluntaryExit ok)
      (ledger_processVoluntaryExit ok))
    (fun ok => PenaltyFloor.of_ledger (frame_processBlsToExecutionChange ok).toFrame
        (effectiveKept_blsChange ok)
      (ledger_processBlsToExecutionChange ok))
    (fun ok => PenaltyFloor.of_ledger (frame_processExecutionRequests ok).toFrame
        (effectiveKept_requests ok)
      (ledger_processExecutionRequests ok).choose_spec.1) ok
  exact x.trans y

/-- The registry is within `2^40` entries, and the validator is not yet withdrawable. -/
private def WithdrawableLater (n : ValidatorIndex) (s : BeaconState .mainnet fork) : Prop :=
  s.validators.data.size ≤ 2 ^ 40 ∧
    ∀ v, s.validators.data[n.toNat]? = some v → getCurrentEpoch s < v.withdrawableEpoch

/-- Withdrawals keep the lesser of 32 ETH and the balance of a validator not yet withdrawable. -/
private theorem PenaltyFloor.processBlockExecution (el : .pectra ≤ fork) {be : .bellatrix ≤ fork}
    {e : ExecutionEngine .mainnet fork} {b : BeaconBlockBody .mainnet fork}
    (ok : processBlockExecution config checks e s b be = .ok t) (a : WithdrawableLater n s) :
    PenaltyFloor n s t := by
  refine .mk (frame_processBlockExecution ok).toFrame
    (effectiveKept_data (congrArg (·.data) (processBlockExecution_validators ok))) fun m i =>
        .inl ?_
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
  -- The queue pays nothing, or leaves the activation balance.
  have floor {electra : .pectra ≤ fork} {start : WithdrawalIndex} {prior q : Array Withdrawal}
      {next : WithdrawalIndex} {count : ℕ}
      (computed : getPendingPartialWithdrawals s electra start prior =
        .ok { withdrawals := q, withdrawalIndex := next, processedCount := count })
      (clear : withdrawnFrom prior n = 0) :
      withdrawnFrom q n = 0 ∨ activationBalance + withdrawnFrom q n ≤ z.toNat :=
    (Nat.eq_zero_or_pos _).imp_right fun pos => by
      have := (getPendingPartialWithdrawals_floor computed clear f g pos).1
      exact Nat.add_comm activationBalance _ ▸ this
  by_cases gl : .glamsterdam ≤ fork
  · obtain ⟨b, _, _, q, _, _, bO, qO, l⟩ :=
      getExpectedWithdrawals_sweep_floor_builders gl xO a.1 f (a.2 _ f) g
    refine ⟨q, floor qO (withdrawnFrom_of_allBuilders (fun w k => ?_) nb), l⟩
    obtain ⟨_, -, e, -⟩ := getBuilderWithdrawals_pays bO w k
    rw [e, isBuilderIndex_convertBuilderIndexToValidatorIndex]
  · obtain ⟨q, _, qO, l⟩ :=
      getExpectedWithdrawals_sweep_floor (Nat.lt_of_not_le gl) xO f (a.2 _ f) g
    simp only [el, ↓reduceDIte] at qO
    exact ⟨q, floor qO (by simp [withdrawnFrom]), l⟩
end

section
open EthLib EthLib.Base EthLib.Consensus BlockLedger EpochStage
variable {checks : SignatureChecks} {fork : Fork}
  {s t u : BeaconState .mainnet fork} {n : ValidatorIndex} {i : ℕ} {v : Validator} {b x : UInt64}

/-- The update of the scores raises the score of a validator by at most 4. -/
private theorem processInactivityUpdates_score_step {al : .altair ≤ fork}
    (hx : (s.inactivityScores al).data[i]? = some x)
    (ok : processInactivityUpdates .mainnet s al = .ok t) :
    ∃ y, (t.inactivityScores al).data[i]? = some y ∧ y.toNat ≤ x.toNat + 4 := by
  by_cases g : getCurrentEpoch s = GENESIS_EPOCH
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

/-- With 1,000,000 ETH active, an epoch costs at most 40,480 Gwei of votes and the score leak. -/
private theorem processRewardsAndPenalties_floor {al : .altair ≤ fork} (el : .bellatrix ≤ fork)
    -- The registry fits its indices.
    (ix : s.RegistryIndexable)
    -- The validator at `i` is `v`, with balance `b`.
    (fv : s.validators.data[i]? = some v) (hb : s.balances.data[i]? = some b)
    -- Its score is `x`.
    (sc : (s.inactivityScores al).data[i]? = some x)
    -- Its effective balance is at most 32 ETH.
    (li : v.effectiveBalance.toNat ≤ 32000000000)
    -- The total active balance is at least 1,000,000 ETH.
    (st : 1000000000000000 ≤ activeBalanceTotal s)
    -- The rewards and penalties take `s` to `t`.
    (ok : processRewardsAndPenalties .mainnet s = .ok t) :
    -- The new balance `r` loses at most 40,480 Gwei and the leak of the score.
    ∃ r, t.balances.data[i]? = some r ∧
      b.toNat ≤ r.toNat + 40480 + 32000000000 * x.toNat / 67108864 := by
  by_cases g : getCurrentEpoch s = GENESIS_EPOCH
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
private theorem processEffectiveBalanceUpdates_near (el : .pectra ≤ fork)
    (ok : processEffectiveBalanceUpdates s = .ok t)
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

/-- The validator is slashed with an exit, at most 32 ETH effective, and withdrawable at `W`. -/
private abbrev SlashedEntry (n : ValidatorIndex) (W : Epoch)
    (z : ForkedBeaconState .mainnet) : Prop :=
  Invariant z.state ∧ .pectra ≤ z.fork ∧ ∃ v, z.state.validators.data[n.toNat]? = some v ∧
    v.slashed = true ∧ v.withdrawableEpoch = W ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
    v.effectiveBalance.toNat ≤ 32000000000

/-- One epoch: the score rises by 4 at most, and the balance pays the votes and that score. -/
private theorem processEpoch_slashedFloor {W : Epoch} {x : UInt64} {al}
    -- The epoch transition succeeds.
    (ok : processEpoch .mainnet checks s = .ok t)
    -- Total active balance is at least 1,000,000 ETH.
    (st : 1000000000000000 ≤ activeBalanceTotal s)
    -- The validator is slashed with bounded effective balance and withdrawable epoch `W`.
    (h : SlashedEntry n W ⟨fork, s⟩)
    -- The withdrawable epoch is more than half a slashings window away.
    (ey : epochOf ⟨fork, s⟩ + 4096 < W.toNat)
    -- The validator's inactivity score before the epoch is `x`.
    (hx : (s.inactivityScores al).data[n.toNat]? = some x) :
    -- The score rises by at most 4, the balance pays votes and leak, and the effective one trails.
    ∃ y, (t.inactivityScores al).data[n.toNat]? = some y ∧ y.toNat ≤ x.toNat + 4 ∧
      actualBalanceAt ⟨fork, s⟩ n.toNat ≤
        actualBalanceAt ⟨fork, t⟩ n.toNat + 40480 + 32000000000 * y.toNat / 67108864 ∧
      min (actualBalanceAt ⟨fork, t⟩ n.toNat) 32000000000 ≤
        effectiveAt ⟨fork, t⟩ n.toNat + 1250000000 := by
  obtain ⟨inv, el, v, fv, sv, rfl, xv, li⟩ := h
  dsimp only at *
  generalize n.toNat = i at *
  have ins := (Array.getElem?_eq_some_iff.mp fv).1
  have epochOk := ok
  rw [processEpoch_of_altair al] at epochOk
  obtain ⟨j, z, jO, zO, kz⟩ := scoreKept_processEpochAltair epochOk ins
  rw [processEpochAltair_eq_run] at epochOk
  obtain ⟨⟨j', jO', z', zO', w, wO, r, rO, p, pO, h, hO, d, dO, c, cO, q, qO, a, aO, u, uO,
    lO⟩⟩ := (EpochTrace.run_ok_iff.mp epochOk).through_payments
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
  have ix {o : BeaconState .mainnet fork} (e : o.validators.data.size = s.validators.data.size) :
      o.RegistryIndexable := by
    rw [BeaconState.RegistryIndexable, e]; exact inv.registryIndexable
  obtain ⟨sy, hy, sle⟩ := processInactivityUpdates_score_step (x := x) (by rw [je]; exact hx) zO
  have fw : w.validators.data[i]? = some v := wv ▸ fv
  obtain ⟨b, hb⟩ : ∃ b, z'.balances.data[i]? = some b :=
    ⟨_, Array.getElem?_eq_getElem (by rw [zb, inv.balancesMatch]; exact ins)⟩
  obtain ⟨b1, hb1, le1⟩ := processRewardsAndPenalties_floor (al := al)
    (Nat.le_trans (by decide) el) (ix (by rw [zv])) (by rw [zv]; exact fv) hb hy li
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
  obtain ⟨o, k, eq⟩ := (each i).1 (Array.getElem?_eq_some_iff.mp f1).1
  cases f1.symm.trans k
  rw [re, same.2.1, processRegistryUpdates_balances rO, hb1] at eq
  cases hp : p.balances.data[i]? <;> simp only [hp, Option.map_none, Option.map_some,
    Option.some.injEq, reduceCtorEq] at eq
  rename_i b2
  have hk : h.validators = p.validators ∧ h.balances = p.balances :=
    processEth1DataReset_frame hO ▸ ⟨rfl, rfl⟩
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
  have kb := (sameBalancesRegistryScores_tail al lO)
  have ub := processEffectiveBalanceUpdates_balances uO
  have bt : actualBalanceAt ⟨fork, t⟩ i = b3.toNat := by
    simp only [actualBalanceAt, kb.1, ub, hb3, Option.map_some, Option.getD_some]
  have bs : actualBalanceAt ⟨fork, s⟩ i = b.toNat := by
    simp only [actualBalanceAt, ← zb, hb, Option.map_some, Option.getD_some]
  have h : (Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat = 4096 := rfl
  have h : ¬ SlashingPenaltyDue Preset.mainnet (getCurrentEpoch s) v1 := by
    rintro ⟨-, d⟩
    rw [rw1, ← UInt64.toNat_inj, UInt64.toNat_add, h] at d
    have := v.withdrawableEpoch.toNat_lt
    simp only [epochOf] at *
    omega
  rw [ite_eq_right h] at eq
  have := UInt64.le_iff_toNat_le.mp le3
  refine ⟨sy, (kz al).trans hy, sle, by omega, ?_⟩
  obtain ⟨v3, f3⟩ : ∃ v3, u.validators.data[i]? = some v3 := by
    have k := (Array.getElem?_eq_some_iff.mp (kb.1 ▸ ub ▸ hb3 : t.balances.data[i]? = some b3)).1
    rw [(processEpoch_invariant inv ok).2.1, kb.2.1] at k
    exact ⟨_, Array.getElem?_eq_getElem k⟩
  have := processEffectiveBalanceUpdates_near el uO f3 (by rw [ub]; exact hb3)
  rw [bt]
  simpa only [effectiveAt, kb.2.1, f3, Option.map_some, Option.getD_some] using this
end

section
open EthLib EthLib.Base EthLib.Consensus BlockLedger EpochStage
variable {checks : SignatureChecks} {fork : Fork}
  {s t : BeaconState .mainnet fork} {n : ValidatorIndex} {i : ℕ} {v : Validator}
  {x y : ForkedBeaconState .mainnet} {W : Epoch} {B e : ℕ}

/-- A block costs a validator without a sync committee seat at most one initial penalty. -/
private theorem processBlock_penaltyFloor {e : ExecutionEngine .mainnet fork}
    {b : BeaconBlock .mainnet fork}
    (ok : processBlock .mainnet checks e s b = .ok t) (el : .pectra ≤ fork)
    (seat : ∀ h, syncSeats t h n.toNat = 0) (a : WithdrawableLater n s)
    (o : n.toNat < s.validators.data.size) (inv : Invariant s) :
    min (actualBalanceAt ⟨fork, s⟩ n.toNat) 32000000000 ≤
      actualBalanceAt ⟨fork, t⟩ n.toNat + initialPenaltyDue s n := by
  have q {s t : BeaconState .mainnet fork} (r : PenaltyFloor n s t)
      (e : t.validators = s.validators) (f : t.slot = s.slot) (a : WithdrawableLater n s) :
      PenaltyFloor n s t ∧ WithdrawableLater n t :=
    ⟨r, by rw [e]; exact a.1, by rw [e, getCurrentEpoch, f]; exact a.2⟩
  have k {s t : BeaconState .mainnet fork} (f : BlockFrame s t) (e : t.validators = s.validators)
      (l : Ledger s t ∅ ∅ 0 0 0) :
      WithdrawableLater n s → PenaltyFloor n s t ∧ WithdrawableLater n t :=
    q (PenaltyFloor.of_ledger f.toFrame (effectiveKept_data (congrArg (·.data) e)) l) e f.slot
  obtain ⟨x, y, -, -, sy, i, j, -⟩ := processBlock_parts_of
    (fun s t => WithdrawableLater n s → PenaltyFloor n s t ∧ WithdrawableLater n t)
    (PenaltyFloor n) (fun _ _ => True)
    (fun st => st.step_of _ (fun s a => ⟨.refl s, a⟩)
      (fun x y a => ⟨(x a).1.trans (y (x a).2).1, (y (x a).2).2⟩)
      (fun gl ok a => by
        have f := (frame_processParentExecutionPayload ok).toFrame
        have e := effectiveKept_parentPayload ok
        refine ⟨PenaltyFloor.of_ledger f e.1
            (ledger_processParentExecutionPayload ok).choose_spec.1,
          e.2 ▸ a.1, fun w h => ?_⟩
        have g := e.2 ▸ (Array.getElem?_eq_some_iff.mp h).1
        obtain ⟨w', h', c⟩ := processParentExecutionPayload_withdrawableLate ok _ _
            (Array.getElem?_eq_getElem g)
        cases h.symm.trans h'
        rw [getCurrentEpoch, f.slot]
        exact c.elim (· ▸ a.2 _ (Array.getElem?_eq_getElem g)) id)
      (fun ok => k (frame_processBlockHeader ok)
        (by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok; rfl) (ledger_processBlockHeader ok))
      (fun _ ok a => q (PenaltyFloor.processBlockExecution el ok a)
        (processBlockExecution_validators ok) (frame_processBlockExecution ok).slot a)
      (fun ok => k (frame_processRandao ok)
        (by obtain ⟨_, rfl⟩ := processRandao_eq ok; rfl) (ledger_processRandao ok))
      (fun ok => k (frame_processEth1Data ok)
        (by obtain ⟨_, _, r⟩ := processEth1Data_eq ok; exact r ▸ rfl) (ledger_processEth1Data ok)))
    PenaltyFloor.processOperations (fun _ => trivial) (fun _ => trivial) ok
  have r : PenaltyFloor n y t := by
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
  have t : activationBalance = 32000000000 := rfl
  simp only [balanceOf, t] at r
  omega

/-- What a slashed validator keeps in the epochs after `e`, from a balance `B` at `e`.

Its balance falls by at most the initial penalty, the missed votes and the leak.

Its effective balance stays at least 27 ETH.
-/
private def BalanceFloor (n : ValidatorIndex) (B e : ℕ) (y : ForkedBeaconState .mainnet) : Prop :=
  e ≤ epochOf y ∧
  -- The score starts at most 100 and rises by at most the bias 4 per epoch.
  (∀ h, ∃ q, (y.state.inactivityScores h).data[n.toNat]? = some q ∧
    q.toNat ≤ 100 + 4 * (epochOf y - e)) ∧
  -- The initial penalty is 32 ETH / 4096 (EIP-7251); a score `q` leaks 32 ETH times `q / 2^26`.
  B * 67108864 ≤ (actualBalanceAt y n.toNat + 7812500 + 40480 * (epochOf y - e)) * 67108864 +
    -- The leak of `k` epochs sums the scores `100 + 4 j` for `1 ≤ j ≤ k`, at most `102 k + 2 k²`.
    32000000000 * (102 * (epochOf y - e) + 2 * (epochOf y - e) * (epochOf y - e)) ∧
  27000000000 ≤ effectiveAt y n.toNat

/-- The floor passes to a state with the same slot, balances, registry and scores. -/
private theorem BalanceFloor.of_eq (h : BalanceFloor n B e x) (el : .altair ≤ x.fork)
    (a : y.state.slot = x.state.slot) (b : y.state.balances.data = x.state.balances.data)
    (c : y.state.validators.data = x.state.validators.data)
    (d : ∀ k l, (y.state.inactivityScores k).data = (x.state.inactivityScores l).data) :
    BalanceFloor n B e y := by
  unfold BalanceFloor epochOf getCurrentEpoch actualBalanceAt effectiveAt at *
  rw [a, b, c]
  exact ⟨h.1, fun k => d k el ▸ h.2.1 _, h.2.2⟩

/-- The upgrade from Electra to Fulu keeps the floor. -/
private theorem BalanceFloor.upgradeNext {z : {z : ForkedBeaconState .mainnet // x.fork < z.fork}}
    (el : .pectra ≤ x.fork) (g : z.val.fork < .glamsterdam)
    (ok : upgradeNext .mainnet checks x = .ok z) (h : BalanceFloor n B e x) :
    BalanceFloor n B e z.val := by
  obtain ⟨f, s⟩ := x
  cases f <;> first
    | exact absurd (show Fork.pectra ≤ _ from el) (by dsimp only; decide)
    | obtain ⟨u, uO, ⟨⟩⟩ := bind_ok_iff.mp ok
    | cases ok
  · simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at uO
    obtain ⟨_, _, rfl⟩ := uO
    exact h.of_eq (Nat.le_trans (by decide) el) rfl rfl rfl fun _ l => by
      simp [carryFields, carryList, l]
  · exact absurd g (by dsimp only; decide)

/-- A slot keeps the floor for a week, while the correlation penalty is not yet due. -/
private theorem BalanceFloor.advanceSlotAcross (ok : advanceSlotAcross .mainnet checks x = .ok y)
    (st : 1000000000000000 ≤ activeBalanceTotal x.state)
    (h : SlashedEntry n W x) (g : y.fork < .glamsterdam) (ey : epochOf x + 4096 < W.toNat)
    (big : 31000000000 ≤ B) (cap : B ≤ 32000000000)
    (near : epochOf y ≤ e + 1575) (p : BalanceFloor n B e x) : BalanceFloor n B e y := by
  obtain ⟨f, s⟩ := x
  obtain ⟨t, sO, uO⟩ := bind_ok_iff.mp ok
  refine (processUpgrades_induction (property := fun z => z.fork < .glamsterdam →
      .pectra ≤ z.fork ∧ (epochOf z ≤ e + 1575 → BalanceFloor n B e z))
    (fun {z q} w ok g => ?_)
    (forked := ⟨f, t⟩) (fun _ => ⟨h.2.1, ?_⟩) uO g).2 near
  · have w := w (Nat.lt_trans q.property g)
    have a : epochOf q.val = epochOf z := by
      unfold epochOf getCurrentEpoch; rw [(upgradeFrame_upgradeNext ok).slot]
    exact ⟨Nat.le_trans w.1 (Nat.le_of_lt q.property),
      fun k => BalanceFloor.upgradeNext w.1 g ok (w.2 (a ▸ k))⟩
  intro near
  obtain ⟨run, rfl⟩ := advanceSlot_steps sO
  have a := getCurrentEpoch_toNat run.result
  change epochOf ⟨f, run.result⟩ = run.next.toNat / _ at a
  rw [run.next_toNat, Nat.succ_div, ← run.next_toNat, ← getCurrentEpoch_toNat] at a
  change _ = epochOf ⟨f, s⟩ + _ at a
  obtain ⟨_, cE⟩ := processSlot_ok run.cachedOk
  obtain ⟨p1, hx, p2, p3⟩ := p
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨d, eO⟩ | ⟨d, eO⟩
  · rw [ite_eq_left (Nat.dvd_of_mod_eq_zero (by simpa using congrArg UInt64.toNat d))] at a
    have hc := (frame_processSlot run.cachedOk).invariant h.1
    rw [cE] at eO hc
    obtain ⟨q, hq, lq⟩ := hx (Nat.le_trans (by decide) h.2.1)
    obtain ⟨r, hr, lr, h1, h2⟩ := processEpoch_slashedFloor eO st ⟨hc, h.2⟩ ey hq
    change actualBalanceAt ⟨f, s⟩ _ ≤ actualBalanceAt ⟨f, run.result⟩ _ + _ + _ at h1
    change min (actualBalanceAt ⟨f, run.result⟩ _) _ ≤ effectiveAt ⟨f, run.result⟩ _ + _ at h2
    have k : epochOf ⟨f, run.result⟩ - e = epochOf ⟨f, s⟩ - e + 1 := by omega
    have kb : epochOf ⟨f, s⟩ - e + 1 ≤ 1575 := by omega
    have q3 : B * 67108864 ≤
        (actualBalanceAt ⟨f, run.result⟩ n.toNat + 7812500 + 40480 * (epochOf ⟨f, s⟩ - e + 1)) *
            67108864 +
          32000000000 * (102 * (epochOf ⟨f, s⟩ - e + 1) +
            2 * (epochOf ⟨f, s⟩ - e + 1) * (epochOf ⟨f, s⟩ - e + 1)) := by
      have d := Nat.div_mul_le_self (32000000000 * r.toNat) 67108864
      generalize 32000000000 * r.toNat / 67108864 = z at *
      generalize epochOf ⟨f, s⟩ - e = k at *
      nlinarith
    have g0 : e ≤ epochOf ⟨f, run.result⟩ := by omega
    have g1 : r.toNat ≤ 100 + 4 * (epochOf ⟨f, run.result⟩ - e) := by omega
    refine ⟨g0, fun _ => ⟨r, hr, g1⟩, by rw [k]; exact q3, ?_⟩
    clear p2 hx lq lr hr hq
    have sq : (epochOf ⟨f, s⟩ - e + 1) * (epochOf ⟨f, s⟩ - e + 1) ≤ 1575 * 1575 :=
      Nat.mul_le_mul kb kb
    rw [Nat.mul_assoc 2] at q3
    generalize (epochOf ⟨f, s⟩ - e + 1) * (epochOf ⟨f, s⟩ - e + 1) = Q at q3 sq
    clear g1 h1
    have w : 28400000000 ≤ actualBalanceAt ⟨f, run.result⟩ n.toNat := by omega
    omega
  · rw [cE] at eO
    rw [ite_eq_right (fun k => d (by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod]; exact Nat.mod_eq_zero_of_dvd k))] at a
    have a : epochOf ⟨f, run.result⟩ = epochOf ⟨f, s⟩ := a
    have b : actualBalanceAt ⟨f, run.result⟩ n.toNat = actualBalanceAt ⟨f, s⟩ n.toNat ∧
        effectiveAt ⟨f, run.result⟩ n.toNat = effectiveAt ⟨f, s⟩ n.toNat := by
      change actualBalanceAt ⟨f, run.epoched⟩ _ = _ ∧ effectiveAt ⟨f, run.epoched⟩ _ = _
      rw [eO]; exact ⟨rfl, rfl⟩
    unfold BalanceFloor
    rw [a, b.1, b.2]
    refine ⟨p1, fun k => ?_, p2, p3⟩
    change ∃ q, (run.epoched.inactivityScores k).data[n.toNat]? = _ ∧ _
    rw [eO]
    exact hx k

/-- A block keeps the floor of a slashed validator without a sync committee seat. -/
private theorem BalanceFloor.processBlock {e' : ExecutionEngine .mainnet fork}
    {b : BeaconBlock .mainnet fork} (ok : processBlock .mainnet checks e' s b = .ok t)
    (h : SlashedEntry n W ⟨fork, s⟩)
    (seat : ∀ h, syncSeats t h n.toNat = 0) (a : WithdrawableLater n s) (cap : B ≤ 32000000000)
    (p : BalanceFloor n B e ⟨fork, s⟩) : BalanceFloor n B e ⟨fork, t⟩ := by
  obtain ⟨inv, el, v, hv, sv, wv, -⟩ := h
  have o : initialPenaltyDue s n = 0 := by simp [initialPenaltyDue, slashedFlagAt, hv, sv]
  have i := (Array.getElem?_eq_some_iff.mp hv).1
  have r := processBlock_penaltyFloor ok el seat a i inv
  have a : epochOf ⟨fork, t⟩ = epochOf ⟨fork, s⟩ := by
    rw [epochOf, getCurrentEpoch, (frame_processBlock ok).slot]; rfl
  have q : effectiveAt ⟨fork, t⟩ n.toNat = effectiveAt ⟨fork, s⟩ n.toNat :=
    effectiveKept_processBlock ok _ i
  obtain ⟨p1, hx, p2, p3⟩ := p
  unfold BalanceFloor
  rw [a, q]
  refine ⟨p1, fun k => scoreKept_processBlock ok i k ▸ hx k, ?_, p3⟩
  have c : actualBalanceAt ⟨fork, s⟩ n.toNat ≤ actualBalanceAt ⟨fork, t⟩ n.toNat ∨
      B ≤ actualBalanceAt ⟨fork, t⟩ n.toNat := by omega
  rcases c with c | c
  · exact p2.trans (by gcongr)
  · exact (Nat.mul_le_mul_right _ (c.trans (by
      rw [Nat.add_assoc]; exact Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)
end

section
open EthLib EthLib.Base EthLib.Consensus BlockLedger EpochStage
variable {checks : SignatureChecks} {n : ValidatorIndex} {W : Epoch} {B e : ℕ}
  {g x y z : ForkedBeaconState .mainnet} {v w : Validator}

/-- The step from `y` to `z` slashes the active validator `n`, with no exit and 32 ETH effective. -/
private def SlashesOffender (y z : ForkedBeaconState .mainnet) (n : ValidatorIndex) : Prop :=
  ∃ v w : Validator,
  y.state.validators.data[n.toNat]? = some v ∧ v.slashed = false ∧
  v.exitEpoch = FAR_FUTURE_EPOCH ∧ isActiveValidator v (getCurrentEpoch y.state) = true ∧
  31000000000 ≤ actualBalanceAt y n.toNat ∧ 32000000000 ≤ v.effectiveBalance.toNat ∧
  (∀ h, ∃ q, (y.state.inactivityScores h).data[n.toNat]? = some q ∧ q.toNat ≤ 100) ∧
  z.state.validators.data[n.toNat]? = some w ∧ w.slashed = true ∧
  hasCompoundingWithdrawalCredential w = false

/-- What is known of the validator at each later state `z`; `o` is the first epoch of the run. -/
private def OffenderFloor (o : ℕ) (n : ValidatorIndex) (z : ForkedBeaconState .mainnet) : Prop :=
  ∃ B e W, 31000000000 ≤ B ∧ B ≤ 32000000000 ∧ o ≤ e ∧
  e + 8192 ≤ W.toNat ∧ SlashedEntry n W z ∧ BalanceFloor n B e z ∧
  ∃ v, z.state.validators.data[n.toNat]? = some v ∧ v.activationEpoch.toNat ≤ epochOf z ∧
    hasCompoundingWithdrawalCredential v = false

/-- An epoch at or before the current epoch is not the far future epoch. -/
private theorem ne_farFuture_of_le_epoch {a : Epoch} {y : ForkedBeaconState .mainnet}
    (h : a.toNat ≤ epochOf y) : a ≠ FAR_FUTURE_EPOCH := fun q => by
  have e : epochOf y = _ := getCurrentEpoch_toNat y.state
  have l := y.state.slot.toNat_lt
  have f : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  have p : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := rfl
  rw [q, f, e, p] at h
  omega

/-- The facts on the registry entry pass through a step. -/
private theorem SlashedEntry.step (genesis : Genesis .mainnet checks g)
    (r : Run .mainnet checks g y) (st : Step .mainnet checks y z) (h : SlashedEntry n W y)
    (a : ∃ v, y.state.validators.data[n.toNat]? = some v ∧ v.activationEpoch.toNat ≤ epochOf y ∧
      hasCompoundingWithdrawalCredential v = false) :
    SlashedEntry n W z ∧
      ∃ v, z.state.validators.data[n.toNat]? = some v ∧ v.activationEpoch.toNat ≤ epochOf z ∧
        hasCompoundingWithdrawalCredential v = false := by
  have caps := CapOrder.mainnet
  obtain ⟨-, el, v, foundAfter, flagged, wv, ex, -⟩ := h
  obtain ⟨v', q, act, plain⟩ := a
  cases q.symm.trans foundAfter
  have x := (Internal.CapStep.run (Run.nil.snoc st) caps).1
  obtain ⟨w, h, -⟩ := x.monotone n.toNat v foundAfter
  obtain ⟨h1, h2⟩ := (Run.nil.snoc st).slashed_withdrawable_eq caps _ _ _ foundAfter h flagged ex
  obtain ⟨h3, h4⟩ := x.frozen _ _ _ foundAfter h ex
  have f : .pectra ≤ z.fork := Nat.le_trans el st.chainStep.fork_le
  have l := UInt64.le_iff_toNat_le.mp ((Internal.CapStep.run (r.snoc st) caps).1.capped
    genesis.effectiveBalance_capped _ (Array.mem_of_getElem? h))
  have c := Bool.eq_false_iff.mpr (mt h4 (by simp [plain]))
  simp [maxEffectiveBalanceAtFork, f, getMaxEffectiveBalance, c] at l
  refine ⟨⟨(r.snoc st).invariant genesis.invariant, f, _, h, h1, h2.trans wv, h3 ▸ ex,
    l.trans (by decide +kernel)⟩, _, h, ?_, c⟩
  obtain ⟨_, h', lc⟩ := (Run.nil.snoc st).registryLifecycle.validators n.toNat _ foundAfter
  cases h.symm.trans h'
  rw [lc.activationEpoch (ne_farFuture_of_le_epoch act)]
  exact act.trans (UInt64.le_iff_toNat_le.mp x.forward)

/-- A step keeps the floor of an offender for a week, if it has no sync committee seat after it. -/
private theorem OffenderFloor.step (genesis : Genesis .mainnet checks g)
    (r : Run .mainnet checks g y) (st : Step .mainnet checks y z) (k : z.fork < .glamsterdam)
    {o : ℕ} (near : epochOf z ≤ o + 1575) (alive : 1000000000000000 ≤ activeBalanceTotal y.state)
    (seat : ∀ h, syncSeats z.state h n.toNat = 0) (h : OffenderFloor o n y) :
    OffenderFloor o n z := by
  obtain ⟨B, e, W, b1, b2, oe, ew, hG, p, a⟩ := h
  have q := SlashedEntry.step genesis r st hG a
  have x := (Internal.CapStep.run (Run.nil.snoc st) CapOrder.mainnet).1
  have sz := st.chainStep.registryGrows
  have f : epochOf y ≤ epochOf z := UInt64.le_iff_toNat_le.mp x.forward
  refine ⟨B, e, W, b1, b2, oe, ew, q.1, ?_, q.2⟩
  cases st with
  | slot ok =>
    exact BalanceFloor.advanceSlotAcross ok alive hG k (by unfold epochOf at *; omega) b1 b2
      (by omega) p
  | @block k' s' _ engine signed due ok =>
    obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
    refine BalanceFloor.processBlock br.processedOk hG seat
      ⟨sz.trans (br.result.validators.size_le k), fun u h => ?_⟩ b2 p
    obtain ⟨-, -, v, hv, -, wv, -⟩ := hG
    cases h.symm.trans hv
    exact wv ▸ UInt64.lt_iff_toNat_lt.mpr (show epochOf ⟨k', s'⟩ < W.toNat by omega)

/-- The step that slashes the validator starts it. -/
private theorem OffenderFloor.of_slashing (genesis : Genesis .mainnet checks g)
    (r : Run .mainnet checks g y) (st : Step .mainnet checks y z) (el : .pectra ≤ y.fork)
    (k : z.fork < .glamsterdam) {o : ℕ} (after : o ≤ epochOf y)
    (seat : ∀ h, syncSeats z.state h n.toNat = 0) (h : SlashesOffender y z n) :
    OffenderFloor o n z := by
  obtain ⟨v, w, found, clean, far, act, b1, ev, score, foundAfter, flagged, plain⟩ := h
  have caps := CapOrder.mainnet
  have x := (Internal.CapStep.run (Run.nil.snoc st) caps).1
  obtain ⟨ex, wait⟩ := (x.withdrawal _ _ _ found foundAfter).2 (by decide) clean flagged
  have inv := r.invariant genesis.invariant
  have i := (Array.getElem?_eq_some_iff.mp found).1
  have wait : epochOf y + 8192 ≤ w.withdrawableEpoch.toNat := wait
  have fz : .pectra ≤ z.fork := Nat.le_trans el st.chainStep.fork_le
  have l := UInt64.le_iff_toNat_le.mp ((Internal.CapStep.run (r.snoc st) caps).1.capped
    genesis.effectiveBalance_capped _ (Array.mem_of_getElem? foundAfter))
  simp [maxEffectiveBalanceAtFork, fz, getMaxEffectiveBalance, plain] at l
  have l : w.effectiveBalance.toNat ≤ 32000000000 := l.trans (by decide +kernel)
  have act' : v.activationEpoch.toNat ≤ epochOf y := by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at act
    exact UInt64.le_iff_toNat_le.mp act.1
  have hG : SlashedEntry n w.withdrawableEpoch z :=
    ⟨(r.snoc st).invariant genesis.invariant, fz, w, foundAfter, flagged, rfl, ex, l⟩
  obtain ⟨_, h', lc⟩ := (Run.nil.snoc st).registryLifecycle.validators n.toNat _ found
  cases foundAfter.symm.trans h'
  have av : w.activationEpoch.toNat ≤ epochOf z := by
    rw [lc.activationEpoch (ne_farFuture_of_le_epoch act')]
    exact act'.trans (UInt64.le_iff_toNat_le.mp x.forward)
  have sz := st.chainStep.registryGrows
  refine ⟨min (actualBalanceAt y n.toNat) 32000000000, epochOf y, _, by omega, by omega, after,
    wait, hG, ?_, w, foundAfter, av, plain⟩
  cases st with
  | slot ok =>
    have := slashedFlagAt_advanceSlotAcross ok n.toNat
    simp [slashedFlagAt, found, foundAfter, clean, flagged] at this
  | @block f s _ engine signed due ok =>
    obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
    have b := processBlock_penaltyFloor br.processedOk el seat
      ⟨sz.trans (br.result.validators.size_le k), fun u h => by
        cases h.symm.trans found
        by_contra l
        have l := UInt64.not_lt.mp l
        simpa [flagged] using (x.retired _ _ _ found foundAfter
          (UInt64.le_trans (inv.exitsOrdered _ (Array.mem_of_getElem? found)) l) clean l).1⟩
      i inv
    have e : effectiveAt ⟨f, br.result⟩ n.toNat = effectiveAt ⟨f, s⟩ n.toNat :=
      effectiveKept_processBlock br.processedOk _ i
    have e1 : effectiveAt ⟨f, s⟩ n.toNat = v.effectiveBalance.toNat := by simp [effectiveAt, found]
    have e2 : effectiveAt ⟨f, br.result⟩ n.toNat = w.effectiveBalance.toNat := by
      simp [effectiveAt, foundAfter]
    have o : initialPenaltyDue s n ≤ 7812500 := by
      have q : (parameters .mainnet f).MIN_SLASHING_PENALTY_QUOTIENT.toNat = 4096 := by
        simp [parameters, show Fork.pectra ≤ f from el]; rfl
      simp only [initialPenaltyDue, q]
      split <;> omega
    have a : epochOf ⟨f, br.result⟩ = epochOf ⟨f, s⟩ := by
      rw [epochOf, getCurrentEpoch, (frame_processBlock br.processedOk).slot]; rfl
    unfold BalanceFloor
    rw [a, Nat.sub_self]
    refine ⟨le_rfl, fun k => scoreKept_processBlock br.processedOk i k ▸ score k, ?_, by omega⟩
    have b := b.trans (Nat.add_le_add_left o _)
    rw [show 32000000000 * (102 * 0 + 2 * 0 * 0) = 0 from rfl, Nat.add_zero, Nat.add_zero]
    generalize min (actualBalanceAt ⟨f, s⟩ n.toNat) 32000000000 = p at b ⊢
    exact Nat.mul_le_mul_right _ b
end
end Floor

namespace Seats
open EthLib EthLib.Base EthLib.Consensus
variable {checks : SignatureChecks} {g x y z : ForkedBeaconState .mainnet}

/-- The current epoch does not fall along a step. -/
private theorem epoch_le_of_step (st : Step .mainnet checks x y) : epochOf x ≤ epochOf y :=
  UInt64.le_iff_toNat_le.mp st.chainStep.currentEpoch_le

/-- The keys of all sync committees of a run, counted by the periods that it meets. -/
private theorem syncCommitteeKeys_card_le (el : .altair ≤ x.fork) (r : Run .mainnet checks x y) :
    ∃ K : Finset Cryptography.Bls.BLSPubkey,
      K.card ≤ 512 * (epochOf y / 256 - epochOf x / 256 + 1) ∧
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
    have t : epochOf m ≤ epochOf n := epoch_le_of_step st
    have t0 : epochOf x ≤ epochOf m :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps r.chainSteps)
    have pre : validatorKeys m.state <+: validatorKeys n.state :=
      (validatorKeys_prefix_and_distinct_of_chainSteps (.single st.chainStep)).1
    by_cases same : epochOf n / 256 = epochOf m / 256
    · have e := (Run.nil.snoc st).currentSyncCommittee_eq_of_same_period same en em
      refine ⟨K, by rw [same]; exact c, fun z h => ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact ⟨(a z h).1, (a z h).2.trans pre⟩
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨fun _ q h => (a m r.last_mem).1 em q (e ▸ h), List.prefix_refl _⟩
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

/-- At most 512 validators per sync committee period of a run hold a seat at one of its states.
-/
private theorem syncSeatHolders_card_le (genesis : Genesis .mainnet checks g)
    (before : Run .mainnet checks g x) (el : .altair ≤ x.fork) (r : Run .mainnet checks x y)
    (S : Finset ℕ) :
    (S.filter fun i => ∃ z ∈ r.states, ∃ h, syncSeats z.state h i ≠ 0).card ≤
      512 * (epochOf y / 256 - epochOf x / 256 + 1) := by
  classical
  obtain ⟨K, c, a⟩ := syncCommitteeKeys_card_le el r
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

/-- Unslashed stake active in the current or the previous epoch: all that a test can count. -/
private def votingStake (s : BeaconState .mainnet fork) : ℕ :=
  ∑ i ∈ (Finset.range s.validators.data.size).filter (fun i => slashedFlagAt s i = some false ∧
    (isActiveAt s (getCurrentEpoch s) i = true ∨ isActiveAt s (getPreviousEpoch s) i = true)),
      balanceAt s i

/-- The balance that votes for a flag in either epoch is at most the unslashed stake active then. -/
private theorem participatingBalance_le_votingStake {al : .altair ≤ fork} {f : UInt64}
    {e_ : Epoch} {l : List ValidatorIndex} {b : Gwei}
    (he : e_ = getCurrentEpoch s ∨ e_ = getPreviousEpoch s)
    (ok : getUnslashedParticipatingIndices s al f e_ = .ok l) (bo : getTotalBalance s l = .ok b) :
    b.toNat ≤ max 1000000000 (votingStake s) := by
  classical
  obtain ⟨-, -, total⟩ := getTotalBalance_ok_iff_stake.mp bo
  rw [total]
  refine max_le_max (le_of_eq rfl) ?_
  have mem := mem_getUnslashedParticipatingIndices ok
  rw [Models.stake, ← Finset.sum_image fun a _ b _ same => UInt64.toNat_inj.mp same, votingStake]
  refine Finset.sum_le_sum_of_subset fun j hj => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨act, ⟨v, vO, vs⟩, -⟩ := mem x (List.mem_toFinset.mp hx)
  obtain ⟨v', hv, av⟩ := (mem_iff_of_getActiveValidatorIndicesChecked_ok
    (getActiveValidatorIndicesChecked_of_getUnslashedParticipatingIndices ok)).mp act
  have same := getValidator_eq_ok_iff.mp vO
  rw [hv] at same
  cases same
  have ac : isActiveAt s e_ x.toNat = true := isActiveAt_eq_true_iff.mpr ⟨_, hv, av⟩
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨(Array.getElem?_eq_some_iff.mp hv).1, by simp [slashedFlagAt, hv, vs], ?_⟩
  rcases he with h | h <;> subst h <;> simp [ac]

/-- The current justified checkpoint stays when the votes are under two thirds of the total. -/
private theorem currentJustified_eq_of_votingStake (al : .altair ≤ fork)
    (ok : processJustificationAndFinalization s = .ok t)
    (h : 3 * max 1000000000 (votingStake s) < 2 * activeBalanceTotal s) :
    t.currentJustifiedCheckpoint = s.currentJustifiedCheckpoint := by
  simp only [processJustificationAndFinalization, al, ↓reduceDIte,
    processJustificationAndFinalizationAltair] at ok
  split at ok
  · cases ok; rfl
  simp only [bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨p, pO, c, cO, T, tO, pb, pbO, cb, cbO, ok⟩ := ok
  have hp := participatingBalance_le_votingStake (.inr rfl) pO pbO
  have hc := participatingBalance_le_votingStake (.inl rfl) cO cbO
  have hT := getTotalActiveBalance_toNat tO
  rcases weighJustificationAndFinalization_currentJustified ok with
    ⟨e, -⟩ | ⟨currentCase, th, w, thO, wO, le, -⟩
  · exact e
  have a := (Uint64.mulChecked_ok_iff.mp thO).2
  have b := (Uint64.mulChecked_ok_iff.mp wO).2
  have le := UInt64.le_iff_toNat_le.mp le
  cases currentCase <;> simp at a b le <;> omega
end

section
open EthLib EthLib.Base EthLib.Consensus
variable {fork : Fork} {s t : BeaconState .mainnet fork}

/-- The validator at a position is active in the current epoch. -/
private abbrev activeNow (s : BeaconState .mainnet fork) (i : ℕ) :=
  isActiveAt s (getCurrentEpoch s) i = true

/-- Unslashed stake that was active in the previous epoch and is not active any more. -/
private def previousOnlyStake (s : BeaconState .mainnet fork) : ℕ :=
  ∑ i ∈ (Finset.range s.validators.data.size).filter (fun i => slashedFlagAt s i = some false ∧
    isActiveAt s (getPreviousEpoch s) i = true ∧ ¬ activeNow s i), balanceAt s i

/-- Unslashed stake that is active now. -/
private def currentStake (s : BeaconState .mainnet fork) : ℕ :=
  ∑ i ∈ (Finset.range s.validators.data.size).filter (fun i => slashedFlagAt s i = some false ∧
    activeNow s i), balanceAt s i

/-- When the unslashed stake is less than twice what the offenders hold, neither test passes. -/
private theorem currentJustified_eq_of_offenders (al : .altair ≤ fork)
    (ok : processJustificationAndFinalization s = .ok t)
    (S : Finset ℕ) (g : ℕ) (gone : (S.filter fun i => ¬ activeNow s i).card ≤ g)
    (sl : ∀ i ∈ S, slashedFlagAt s i = some true) (floor : ∀ i ∈ S, 27000000000 ≤ balanceAt s i)
    (few : currentStake s + 3 * previousOnlyStake s < 54000000000 * (S.card - g)) :
    t.currentJustifiedCheckpoint = s.currentJustifiedCheckpoint := by
  classical
  have c := Finset.card_filter_add_card_filter_not (s := S) (fun i => activeNow s i)
  have H : (S.filter fun i => activeNow s i).card * 27000000000 ≤
      ∑ i ∈ S.filter (fun i => activeNow s i), balanceAt s i := by
    simpa using Finset.card_nsmul_le_sum _ (balanceAt s) 27000000000 fun i h =>
      floor i (Finset.mem_filter.mp h).1
  have T : ∑ i ∈ S.filter (fun i => activeNow s i), balanceAt s i + currentStake s ≤
      activeBalanceTotal s := by
    refine le_trans ?_ (le_max_right _ _)
    have d : Disjoint (S.filter fun i => activeNow s i)
        ((Finset.range s.validators.data.size).filter fun i =>
          slashedFlagAt s i = some false ∧ activeNow s i) := by
      rw [Finset.disjoint_left]
      intro i a b
      have := sl i (Finset.mem_filter.mp a).1
      simp [this] at b
    unfold currentStake
    rw [← Finset.sum_union d]
    refine Finset.sum_le_sum_of_subset fun i h => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range] at h ⊢
    rcases h with ⟨-, h⟩ | ⟨a, -, h⟩
    · obtain ⟨v, f, -⟩ := isActiveAt_eq_true_iff.mp h
      exact ⟨(Array.getElem?_eq_some_iff.mp f).1, h⟩
    · exact ⟨a, h⟩
  have v : votingStake s ≤ currentStake s + previousOnlyStake s := by
    unfold votingStake previousOnlyStake currentStake
    refine le_trans (Finset.sum_le_sum_of_subset ?_)
      (Finset.sum_union_inter (f := balanceAt s) ▸ Nat.le_add_right _ _)
    intro i h
    simp only [Finset.mem_union, Finset.mem_filter, activeNow] at h ⊢
    tauto
  refine currentJustified_eq_of_votingStake al ok ?_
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
variable {checks : SignatureChecks} {n : ValidatorIndex} {g x y z m : ForkedBeaconState .mainnet}

/-- An offender slashed in a run, with no seat in it, meets its floor at the end of the run. -/
private theorem OffenderFloor.of_run (genesis : Genesis .mainnet checks g)
    -- A run from genesis reaches `x`, and the run `r` from Electra goes on to `y`.
    (before : Run .mainnet checks g x) (el : .pectra ≤ x.fork) (r : Run .mainnet checks x y)
    -- The run ends before Gloas, within a week of `x`.
    (k : y.fork < .glamsterdam) (near : epochOf y ≤ epochOf x + 1575)
    -- The total active balance stays at least 1,000,000 ETH.
    (alive : ∀ z ∈ r.states, 1000000000000000 ≤ activeBalanceTotal z.state)
    -- The validator `n` holds no sync committee seat in the run.
    (seat : ∀ z ∈ r.states, ∀ h, syncSeats z.state h n.toNat = 0)
    -- A step of the run slashes it.
    (hit : ∃ (u v : ForkedBeaconState .mainnet) (st : Step .mainnet checks u v),
      r.Contains st ∧ SlashesOffender u v n) :
    -- It meets its floor at `y`.
    OffenderFloor (epochOf x) n y := by
  induction r with
  | nil => obtain ⟨_, _, _, c, _⟩ := hit; cases c
  | @snoc a b r st ih =>
    have f : epochOf a ≤ epochOf b := Seats.epoch_le_of_step st
    have f0 : epochOf x ≤ epochOf a :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps r.chainSteps)
    have ka := Nat.lt_of_le_of_lt st.chainStep.fork_le k
    have ea := Nat.le_trans el (fork_le_of_chainSteps r.chainSteps)
    have s1 := seat b (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨u, v, st', c, h⟩ := hit
    cases c with
    | last => exact OffenderFloor.of_slashing genesis (before.append r) st ea k f0 s1 h
    | earlier c =>
      exact OffenderFloor.step genesis (before.append r) st k near
        (alive a (List.mem_append_left _ r.last_mem)) s1
        (ih ka (by omega) (fun z h => alive z (List.mem_append_left _ h))
          (fun z h => seat z (List.mem_append_left _ h)) ⟨u, v, st', c, h⟩)

/-- A step keeps the current justified checkpoint when the offenders outweigh the voters. -/
private theorem step_currentJustified_eq_of_offenders (el : .altair ≤ y.fork)
    (st : Step .mainnet checks y z) (S : Finset ℕ) (c : ℕ)
    (gone : (S.filter fun i => ¬ activeNow y.state i).card ≤ c)
    (sl : ∀ i ∈ S, slashedFlagAt y.state i = some true)
    (floor : ∀ i ∈ S, 27000000000 ≤ balanceAt y.state i)
    (few : currentStake y.state + 3 * previousOnlyStake y.state < 54000000000 * (S.card - c)) :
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
      exact currentJustified_eq_of_offenders el jO S c gone sl floor few
    · rw [eO, fc.currentJustified]

/-- Offenders that meet their floor stay slashed with 27 ETH, and at most 8 per epoch exit. -/
private theorem offenders_slashed_and_staying (genesis : Genesis .mainnet checks g)
    -- A run from genesis reaches `x`, and the run `r` from Electra goes on to `z` before Gloas.
    (before : Run .mainnet checks g x) (el : .pectra ≤ x.fork) (r : Run .mainnet checks x z)
    -- The run ends before Gloas, and `S` is a set of positions.
    (k : z.fork < .glamsterdam) (S : Finset ℕ)
    -- Each position of `S` meets its floor at `z`, and a step of `r` slashes it.
    (h : ∀ i ∈ S, ∃ n : ValidatorIndex, n.toNat = i ∧ OffenderFloor (epochOf x) n z ∧
      ∃ (u v : ForkedBeaconState .mainnet) (st : Step .mainnet checks u v),
        r.Contains st ∧ SlashesOffender u v n) :
    -- At most 8 of them per elapsed epoch are inactive.
    (S.filter fun i => ¬ activeNow z.state i).card ≤ 8 * (epochOf z - epochOf x) ∧
      -- All are slashed.
      (∀ i ∈ S, slashedFlagAt z.state i = some true) ∧
      -- All keep at least 27 ETH of effective balance.
      ∀ i ∈ S, 27000000000 ≤ balanceAt z.state i := by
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

/-- The current justified checkpoint stays from the end `m` of the attack on. -/
private theorem currentJustified_eq_after_attack (genesis : Genesis .mainnet checks g)
    (before : Run .mainnet checks g x)
    -- The attack starts at Electra and runs from `x` to `m`, followed by `after` to `y`.
    (el : .pectra ≤ x.fork) (attack : Run .mainnet checks x m) (after : Run .mainnet checks m y)
    -- The suffix ends before Gloas within one week of `x`.
    (k : y.fork < .glamsterdam) (near : epochOf y ≤ epochOf x + 1575)
    -- Total active balance stays at least 1,000,000 ETH throughout.
    (alive : ∀ z ∈ (attack.append after).states, 1000000000000000 ≤ activeBalanceTotal z.state)
    -- Set of unseated offenders.
    (S : Finset ℕ)
    -- No offender in `S` holds a sync-committee seat during the attack or suffix.
    (seat : ∀ i ∈ S, ∀ z ∈ (attack.append after).states, ∀ h, syncSeats z.state h i = 0)
    -- Every member of `S` is slashed during the attack run.
    (hit : ∀ i ∈ S, ∃ n : ValidatorIndex, n.toNat = i ∧
      ∃ (u v : ForkedBeaconState .mainnet) (st : Step .mainnet checks u v),
        attack.Contains st ∧ SlashesOffender u v n)
    -- The voting weight stays below 54 ETH per offender that may not have exited.
    (few : ∀ z ∈ after.states, currentStake z.state + 3 * previousOnlyStake z.state <
      54000000000 * (S.card - 8 * (epochOf z - epochOf x))) :
    -- The current justified checkpoint stays unchanged from `m` on.
    y.state.currentJustifiedCheckpoint = m.state.currentJustifiedCheckpoint := by
  induction after with
  | nil => rfl
  | @snoc a b r st ih =>
    have f : epochOf a ≤ epochOf b := Seats.epoch_le_of_step st
    have ka := Nat.lt_of_le_of_lt st.chainStep.fork_le k
    have p : ∀ z ∈ (attack.append r).states, z ∈ (attack.append (r.snoc st)).states :=
      fun z h => List.mem_append_left _ h
    refine Eq.trans ?_ (ih ka (by omega) (fun z h => alive z (p z h))
      (fun i m z h => seat i m z (p z h)) (fun z h => few z (List.mem_append_left _ h)))
    have c := offenders_slashed_and_staying genesis before el (attack.append r) ka S fun i m => by
      obtain ⟨n, rfl, u, v, st', c, h⟩ := hit i m
      have h : ∃ (u v : ForkedBeaconState .mainnet) (st : Step .mainnet checks u v),
          (attack.append r).Contains st ∧ SlashesOffender u v n :=
        ⟨u, v, st', (Run.contains_append _ _ _).mpr (.inl c), h⟩
      exact ⟨n, rfl, OffenderFloor.of_run genesis before el (attack.append r) ka (by omega)
        (fun z h => alive z (p z h)) (fun z h => seat _ m z (p z h)) h, h⟩
    refine step_currentJustified_eq_of_offenders (Nat.le_trans (Nat.le_trans (by decide) el)
      (fork_le_of_chainSteps (attack.append r).chainSteps)) st S _ c.1 c.2.1 c.2.2
      (few a (List.mem_append_left _ r.last_mem))
end

public section PublicTheorems
open EthLib EthLib.Base EthLib.Consensus

/-- The weight of the unslashed validators that can vote for justification.

It counts the effective balance of those active now.

It adds three times the effective balance of those active only in the previous epoch.

Those count three times: their votes add to the previous epoch test, but not to the active total.
-/
@[expose] def unslashedVotingWeight (state : ForkedBeaconState .mainnet) : ℕ :=
  let activeNow (i : ℕ) := isActiveAt state.state (getCurrentEpoch state.state) i = true
  let activeOnlyBefore (i : ℕ) :=
    isActiveAt state.state (getPreviousEpoch state.state) i = true ∧ ¬ activeNow i
  (∑ i ∈ Finset.range state.state.validators.data.size with
      slashedFlagAt state.state i = some false ∧ activeNow i, effectiveAt state i) +
    3 * (∑ i ∈ Finset.range state.state.validators.data.size with
      slashedFlagAt state.state i = some false ∧ activeOnlyBefore i, effectiveAt state i)

/-- A validator slashed during an attack run, active with bounded score, non-compounding after it.
-/
@[expose] def MassSlashingOffender {checks : SignatureChecks}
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

/-- After a mass slashing on mainnet Electra or Fulu, the justified checkpoint stays for a week.

It stays from the end of the attack to 1,575 epochs, one week, after its start.

For example, 450,000 offenders keep it while the voting weight stays below 23,398,416 ETH. -/
theorem currentJustified_eq_of_massSlashing {checks : SignatureChecks}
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
    -- The voting weight stays below 54 ETH per offender, less 4,096 seats and 8 exits per epoch.
    (unslashedBound : ∀ state ∈ after.states,
      unslashedVotingWeight state <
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
  have cs := Seats.syncSeatHolders_card_le genesis before (Nat.le_trans (by decide) electra)
    (attack.append after) all
  have split := Finset.card_filter_add_card_filter_not (s := all) seated
  refine currentJustified_eq_after_attack genesis before electra attack after beforeGloas
    withinWeek activeFloor (all.filter fun i => ¬ seated i) (fun i m z h k => ?_)
    (fun i m => ?_) (fun z h => ?_)
  · by_contra n
    exact (Finset.mem_filter.mp m).2 ⟨z, h, k, n⟩
  · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp m).1
    obtain ⟨u, v, st, a, b, c, h⟩ := slashed n hn
    exact ⟨n, rfl, u, v, st, c, a, b, h⟩
  · have e : currentStake z.state + 3 * previousOnlyStake z.state = unslashedVotingWeight z := by
      unfold currentStake previousOnlyStake unslashedVotingWeight
      congr!
    refine e ▸ Nat.lt_of_lt_of_le (unslashedBound z h) (Nat.mul_le_mul_left _ ?_)
    change _ ≤ _ - 8 * ((getCurrentEpoch z.state).toNat - (getCurrentEpoch windowStart.state).toNat)
    change (all.filter seated).card ≤
      512 * ((getCurrentEpoch finalState.state).toNat / 256 -
        (getCurrentEpoch windowStart.state).toNat / 256 + 1) at cs
    omega

/-- After a mass slashing on mainnet Electra or Fulu, finality does not pass one epoch for a week.

Up to 1,575 epochs after the attack starts, the finalized epoch stays at most the justified epoch.

That justified epoch is the one at the end of the attack. -/
theorem finalizedEpoch_le_of_massSlashing {checks : SignatureChecks}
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
    -- The voting weight stays below 54 ETH per offender, less 4,096 seats and 8 exits per epoch.
    (unslashedBound : ∀ state ∈ after.states,
      unslashedVotingWeight state <
        54 * 1000000000 *
          (offenders.card - 4096 -
            8 * ((getCurrentEpoch state.state).toNat -
              (getCurrentEpoch windowStart.state).toNat))) :
    -- The finalized epoch stays at or before the justified epoch at attack end.
    finalState.state.finalizedCheckpoint.epoch ≤
      windowEnd.state.currentJustifiedCheckpoint.epoch := by
  have halted := currentJustified_eq_of_massSlashing genesis before attack after electra beforeGloas
    withinWeek activeFloor offenders slashed unslashedBound
  have order := ((((before.append attack).append after).invariant genesis.invariant).ordered)
  unfold CheckpointsOrdered at order
  exact halted ▸ UInt64.le_trans order.1 order.2

end PublicTheorems

end EthLib.Consensus.DirectSafety
