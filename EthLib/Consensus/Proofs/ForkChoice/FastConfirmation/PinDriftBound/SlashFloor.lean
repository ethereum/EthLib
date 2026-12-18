module

import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import EthLib.Consensus.Proofs.DirectSafety.Apriori.BlockFold
import EthLib.Consensus.Proofs.Preset
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.Band

@[expose] public section

namespace EthLib.Consensus.Models.Network

open DirectSafety.Apriori.Internal (recordBalance_single)

section

/-! Balance floors for validators slashed before a run or during its first epoch. -/

namespace PinDrift.Internal

open Base Uint64 Models DirectSafety DirectSafety.Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Epochs cannot decrease, so a step inside a same-epoch run starts in that epoch. -/
theorem step_start_epoch_eq {m n a b : ForkedBeaconState preset}
    (r : Run config checks m n) (same : getCurrentEpoch n.state = getCurrentEpoch m.state)
    (step : Step config checks a b) (member : r.Contains step) :
    getCurrentEpoch a.state = getCurrentEpoch m.state := by
  obtain ⟨before, after, -⟩ := r.contains_split step member
  exact UInt64.le_antisymm
    (same ▸ currentEpoch_le_of_chainSteps ((Run.nil.snoc step).append after).chainSteps)
    (currentEpoch_le_of_chainSteps before.chainSteps)

/-- A final step can cross the boundary, but it still starts in the prefix's epoch. -/
theorem snoc_step_start_epoch_eq {m z n a b : ForkedBeaconState preset}
    (pre : Run config checks m z) (last : Step config checks z n)
    (same : getCurrentEpoch z.state = getCurrentEpoch m.state)
    (step : Step config checks a b) (member : (pre.snoc last).Contains step) :
    getCurrentEpoch a.state = getCurrentEpoch m.state := by
  cases member with
  | last => exact same
  | earlier member _ => exact step_start_epoch_eq pre same step member

open Classical in
/-- The rewards pass at the last state of the first epoch debits a key at most its pass rate. -/
private theorem lastPass_debit_le {m z n : ForkedBeaconState preset}
    -- The run `pre` leads from `m` to `z`.
    (pre : Run config checks m z)
    -- The slot step `ok` leads from `z` to `n`.
    (ok : advanceSlotAcross config checks z = .ok n)
    -- The fork at `m` is Altair or later.
    (altair : .altair ≤ m.fork)
    -- Each position of the registry at `n` fits a 64-bit validator index.
    (indexable : n.state.RegistryIndexable)
    -- The run stays in the epoch of `m` up to `z`.
    (same : getCurrentEpoch z.state = getCurrentEpoch m.state)
    -- The slot step `ok` leaves that epoch.
    (crossed : (getCurrentEpoch z.state).toNat < (getCurrentEpoch n.state).toNat)
    -- The epoch at `n` is at most one past the epoch of `m`.
    (endEpoch : (getCurrentEpoch n.state).toNat ≤ (getCurrentEpoch m.state).toNat + 1)
    -- The key `i` is a position of the registry at `m`.
    {i : ℕ} (inside : i < m.state.validators.data.size) {events : List (BalanceEvent preset)}
    -- The events of the steps that start by one epoch past `m` replay to `events`.
    (replayed : (pre.snoc (Step.slot ok)).balanceEvents (getCurrentEpoch m.state).toNat =
      .ok events) :
    -- The penalty and inactivity debits of `i` over `events` sum to at most a bound.
    (events.map (penaltyDebit i)).sum ≤
      -- The bound is the pass rate of `i` at `z` if the pass reads a total active balance there.
      if ∃ total, getTotalActiveBalance z.state = .ok total then PinDrift.Internal.passPenaltyRate
        config z i
      -- Otherwise the pass records no penalty, and the bound is 0.
      else 0 := by
  have bound := PinDrift.Internal.segment_passDebit_le_guarded (pre.snoc (Step.slot ok))
    indexable
    altair
    (getCurrentEpoch m.state).toNat endEpoch
    (snoc_step_start_epoch_eq pre (Step.slot ok) same) inside
    (if ∃ total, getTotalActiveBalance z.state = .ok total then PinDrift.Internal.passPenaltyRate
      config z i
      else 0)
    (fun {z'} pre' ok' split before found => by
      obtain ⟨total, -, totalOk, -⟩ := found
      have hasTotal : ∃ total, getTotalActiveBalance z'.state = .ok total := ⟨total, totalOk⟩
      cases split
      simp [hasTotal])
    replayed
  rwa [ite_eq_left (by rw [same] at crossed; exact UInt64.lt_iff_toNat_lt.mpr crossed)] at bound

open Classical in
/-- The final balance plus its charges covers the capped starting balance. -/
theorem epochFloor {g m n : ForkedBeaconState preset} (shared : Run config checks g m)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The preset orders its caps.
    (caps : CapOrder preset)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The slashing penalty quotient at the fork of `m` is positive.
    (positive :
      0 < (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat)
    -- The run starts at `m`, reached from genesis, and ends at `n`.
    -- It starts from Electra, or it stays in one fork from Altair.
    (r : Run config checks m n)
    (fits : .pectra ≤ m.fork ∨ (.altair ≤ m.fork ∧ n.fork ≤ m.fork))
    -- From Gloas the registry at `n` has at most `2^40` keys.
    (small : .glamsterdam ≤ n.fork → n.state.validators.data.size ≤ 2 ^ 40)
    -- The run does not cross into PQ, whose upgrade rewrites each key.
    (within : PqUncrossed m.fork n.fork)
    -- The run stays in the epoch of `m`.
    -- Or it ends with the slot step that leaves that epoch, at the first slot of the next epoch.
    (shape : getCurrentEpoch n.state = getCurrentEpoch m.state ∨
      ∃ (z : ForkedBeaconState preset) (pre : Run config checks m z)
        (ok : advanceSlotAcross config checks z = .ok n),
        r = pre.snoc (Step.slot ok) ∧ getCurrentEpoch z.state = getCurrentEpoch m.state ∧
          (getCurrentEpoch n.state).toNat = (getCurrentEpoch m.state).toNat + 1)
    -- The key `i` holds the validator `val` at `m`.
    (i : ℕ) (val : Validator) (hval : m.state.validators.data[i]? = some val)
    -- Before Fulu the key needs an assigned activation epoch.
    (hact : val.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ .fusaka ≤ m.fork)
    -- A key that starts unslashed needs a slashing vector of positive length.
    (vector : val.slashed = false → 0 < preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    -- Its exit epoch at `n` is after the epoch that follows the epoch of `m`.
    (hexit : ∀ w, n.state.validators.data[i]? = some w →
      (getCurrentEpoch m.state).toNat + 1 < w.exitEpoch.toNat)
    -- If slashed at `m`, its start epoch plus half the vector is below its withdrawable epoch.
    (hslash : val.slashed = true → (getCurrentEpoch m.state).toNat +
      (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat < val.withdrawableEpoch.toNat)
    -- The lesser of the starting balance and `C` is at most the key's largest effective balance.
    (C : ℕ) (hC : min (actualBalanceAt m i) C ≤
       (maxEffectiveBalanceAtFork preset m.fork val).toNat)
    -- The run replays successfully from its starting epoch.
    {events : List (BalanceEvent preset)}
    (replayed : r.balanceEvents (getCurrentEpoch m.state).toNat = .ok events) :
    -- The run splits at a state `z` into a run `pre` and a run `post`.
    ∃ (z : ForkedBeaconState preset) (pre : Run config checks m z) (post : Run config checks z n),
      -- The state `z` is in the epoch of `m`.
      r = pre.append post ∧ getCurrentEpoch z.state = getCurrentEpoch m.state ∧
      -- The lesser of the starting balance and `C` is at most the final balance plus four charges.
      min (actualBalanceAt m i) C ≤ actualBalanceAt n i +
        -- The first debit is the pass at `z`, which counts only if the run crosses the epoch's end.
        (if getCurrentEpoch m.state < getCurrentEpoch n.state ∧
            -- The pass is a debit only when it reads a total active balance at `z`.
            ∃ total, getTotalActiveBalance z.state = .ok total then
          -- It is then the key's pass penalty at `z`, and otherwise it records no penalty.
          PinDrift.Internal.passPenaltyRate config z i else 0) +
        -- The next debits are the key's sync debits.
        -- Then come its payments from the queue of partial withdrawals.
        (events.map (PinDrift.Internal.syncDebit i)).sum + (events.map (floorPartialDebit
          i.toUInt64)).sum +
        -- The last is its initial slashing penalty, if the run slashes it.
        -- That penalty is the effective balance at `m` over the slashing quotient.
        (if val.slashed = false ∧ ∃ w, n.state.validators.data[i]? = some w ∧ w.slashed = true
          then effectiveAt m i /
            (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
          else 0) := by
  have inside : i < m.state.validators.data.size := (Array.getElem?_eq_some_iff.mp hval).1
  obtain ⟨iv, rfl⟩ : ∃ iv : ValidatorIndex, iv.toNat = i :=
    ⟨i.toUInt64, toNat_toUInt64_of_indexable
      (run_justified_separated shared genesis).1.registryIndexable inside⟩
  have altair : .altair ≤ m.fork := fits.elim (Nat.le_trans (by decide)) (·.1)
  have mn : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch n.state).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps r.chainSteps)
  have endEpoch : (getCurrentEpoch n.state).toNat ≤ (getCurrentEpoch m.state).toNat + 1 := by
    rcases shape with same | ⟨z, pre, ok, -, -, h1⟩
    · rw [same]; omega
    · omega
  -- Every step of the run starts in the epoch of `m` and reads the slashing quotient of `m`.
  -- It starts from Electra, or it ends before Electra.
  have starts : ∀ {a b : ForkedBeaconState preset} (pre' : Run config checks m a)
      (step : Step config checks a b) (post : Run config checks b n),
      (pre'.snoc step).append post = r → getCurrentEpoch a.state = getCurrentEpoch m.state ∧
        (EthLib.Consensus.parameters preset a.fork).MIN_SLASHING_PENALTY_QUOTIENT =
          (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT ∧
        (.pectra ≤ a.fork ∨ b.fork < .pectra) := by
    intro a b pre' step post split
    have forkLo := fork_le_of_chainSteps pre'.chainSteps
    have forkHi := fork_le_of_chainSteps post.chainSteps
    have forkAB := step.chainStep.fork_le
    have rule : (EthLib.Consensus.parameters preset a.fork).MIN_SLASHING_PENALTY_QUOTIENT =
          (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT ∧
        (.pectra ≤ a.fork ∨ b.fork < .pectra) := by
      by_cases electra : .pectra ≤ m.fork
      · have electraA : .pectra ≤ a.fork := Nat.le_trans electra forkLo
        refine ⟨?_, .inl electraA⟩
        rw [minSlashingPenaltyQuotient_of_electra electraA,
          minSlashingPenaltyQuotient_of_electra electra]
      · -- Before Electra the run stays in the fork of `m`.
        have stays : n.fork ≤ m.fork := (fits.resolve_left electra).2
        have same : a.fork = m.fork := Fork.ctorIdx_injective (Nat.le_antisymm
          (Nat.le_trans forkAB (Nat.le_trans forkHi stays)) forkLo)
        refine ⟨by rw [same], .inr ?_⟩
        exact Nat.lt_of_le_of_lt (Nat.le_trans forkHi stays) (Nat.lt_of_not_le electra)
    refine ⟨?_, rule.1, rule.2⟩
    have member : r.Contains step := by
      rw [← split, Run.contains_append]
      exact .inl (.last _ _)
    rcases shape with same | ⟨z, pre, ok, req, hz, -⟩
    · exact step_start_epoch_eq r same step member
    · exact snoc_step_start_epoch_eq pre (Step.slot ok) hz step (req ▸ member)
  obtain ⟨z, pre, post, hsplit, hz, hpen⟩ : ∃ (z : ForkedBeaconState preset)
      (pre : Run config checks m z) (post : Run config checks z n),
      r = pre.append post ∧ getCurrentEpoch z.state = getCurrentEpoch m.state ∧
      (events.map (penaltyDebit iv.toNat)).sum ≤
        (if getCurrentEpoch m.state < getCurrentEpoch n.state ∧
            ∃ total, getTotalActiveBalance z.state = .ok total then
          PinDrift.Internal.passPenaltyRate config z iv.toNat else 0) := by
    rcases shape with same | ⟨z, pre, ok, req, hz, h1⟩
    · refine ⟨n, r, .nil, rfl, same, ?_⟩
      have free := (epoch_sync_data r altair same _ replayed).2.1
      have quiet : ¬ (getCurrentEpoch m.state < getCurrentEpoch n.state ∧
          ∃ total, getTotalActiveBalance n.state = .ok total) := fun h =>
        absurd h.1 (by simp [same])
      simp only [quiet, ↓reduceIte]
      exact Nat.le_of_eq (List.sum_eq_zero fun _ member => by
        obtain ⟨e, present, rfl⟩ := List.mem_map.mp member
        simp [penaltyDebit, (free e present).1, (free e present).2])
    · subst req
      refine ⟨z, pre, Run.nil.snoc (Step.slot ok), rfl, hz, ?_⟩
      have crossed : getCurrentEpoch m.state < getCurrentEpoch n.state :=
        UInt64.lt_iff_toNat_lt.mpr (by omega)
      have hzn : (getCurrentEpoch z.state).toNat = (getCurrentEpoch m.state).toNat := by rw [hz]
      have bound := lastPass_debit_le pre ok altair
        ((shared.append (pre.snoc (Step.slot ok))).invariant genesis.invariant).registryIndexable
        hz (by omega) endEpoch inside replayed
      by_cases found : ∃ total, getTotalActiveBalance z.state = .ok total
      · simpa [crossed, found] using bound
      · simpa [found] using bound
  refine ⟨z, pre, post, hsplit, hz, ?_⟩
  have effEq : ∀ {a b : ForkedBeaconState preset} (pre' : Run config checks m a)
      (step : Step config checks a b) (post' : Run config checks b n),
      (pre'.snoc step).append post' = r → effectiveAt a iv.toNat = effectiveAt m iv.toNat := by
    intro a b pre' step post' split
    obtain ⟨epoch, -, -⟩ := starts pre' step post' split
    exact run_same_epoch_effective pre' epoch iv.toNat inside
  have half : (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat =
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 := by simp
  obtain ⟨last, trace, balance, debt, -, w, final, -, used, -, bounded, startSlashed⟩ :=
    FloorTrace.run_of_le_cap_general_any_fork shared r genesis caps delay small
      within (getCurrentEpoch m.state).toNat endEpoch iv val hval
      (.inl (hact.imp_right (Nat.le_trans (by decide : Fork.pectra ≤ .fusaka))))
      (min (actualBalanceAt m iv.toNat) C) (effectiveAt m iv.toNat)
      (EthLib.Consensus.parameters preset m.fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat
      hC positive
      (fun {a b} pre' step post' split w found => by
        obtain ⟨epoch, quotientA, regime⟩ := starts pre' step post' split
        have epochs : (getCurrentEpoch a.state).toNat = (getCurrentEpoch m.state).toNat := by
          rw [epoch]
        have atMost := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps
          ((Run.nil.snoc step).append post').chainSteps)
        refine ⟨Or.inl ?_, ⟨fun clean => ?_, fun slashed => ?_⟩, ?_,
          fun evs hevs => no_crossing_of_regime_any_fork shared pre' genesis caps step regime
            ((pre'.pqUncrossed_suffix within).prefix (fork_le_of_chainSteps post'.chainSteps))
            hevs⟩
        · obtain ⟨w', found', life⟩ :=
            (post'.registryLifecycle ((pre'.snoc step).pqUncrossed_suffix within)).validators
              iv.toNat w found
          have kept := hexit w' found'
          have small := w'.exitEpoch.toNat_lt
          by_cases assigned : w.exitEpoch = FAR_FUTURE_EPOCH
          · rw [assigned]
            simp [FAR_FUTURE_EPOCH]
            omega
          · rw [← life.exitEpoch assigned]; exact kept
        · -- A clean key needs a positive vector, so its delayed penalty is not due this epoch.
          have long := vector clean
          rw [epochs, half]
          omega
        · -- A slashed key's delayed penalty is not due in the epoch where each step starts.
          rw [epochs]
          exact hslash slashed
        · rw [quotientA])
      replayed
  obtain ⟨-, slashBound⟩ := bounded (effectiveAt m iv.toNat) le_rfl
    (fun pre' step post' split => (effEq pre' step post' split).le)
  have floor := FloorTrace.balance_floor_general trace
    (by simp)
  have split : (events.map (floorPenaltyDebit iv.toNat)).sum =
      (events.map (penaltyDebit iv.toNat)).sum + (events.map (PinDrift.Internal.syncDebit
        iv.toNat)).sum := by
    rw [← List.sum_map_add]
    rfl
  have index : iv.toNat.toUInt64 = iv := by simp
  rw [balance, debt, split] at floor
  rw [index]
  cases hs : last.slashedHigh with
  | none =>
    simp only [hs, Option.elim] at floor
    omega
  | some h =>
    have atMost := slashBound h hs
    have slashed : w.slashed = true := by
      cases hw : w.slashed
      · simp [hs, hw] at used
      · rfl
    have unslashed : val.slashed = false := by
      cases hv : val.slashed
      · rfl
      · have := startSlashed hv
        rw [hs] at this
        cases this
    simp only [hs, Option.elim] at floor
    have cond : val.slashed = false ∧ ∃ w, n.state.validators.data[iv.toNat]? = some w ∧
        w.slashed = true := ⟨unslashed, w, final, slashed⟩
    simp only [cond, and_self, ↓reduceIte]
    omega

end PinDrift.Internal

end

end EthLib.Consensus.Models.Network
