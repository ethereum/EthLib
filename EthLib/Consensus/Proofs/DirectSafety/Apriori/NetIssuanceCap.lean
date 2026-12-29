module

public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.EpochReads
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun

import EthLib.Consensus.Proofs.DirectSafety.Apriori.Ceiling
import Mathlib.Tactic.Ring

/-!
# Proofs: net issuance cap over Electra and Fulu runs

Over a mainnet run in Electra and Fulu, net issuance satisfies a square-root cap in active stake.

At 40 million ETH active stake and 3% idle stake, annual issuance stays under 1.25 million ETH.
-/

namespace EthLib.Consensus

section NetIssuanceCapHelpers

open _root_.EthLib _root_.EthLib.Base EpochStage EpochTrace
open _root_.EthLib.Consensus renaming activeBalanceTotal → aT, effectiveBalanceSum → eS,
  pendingDepositSum → pS, balanceSum → bS, pendingDepositSum_eq_of_pendingDeposits → pE,
  balanceSum_eq_of_balances → bE, getTotalActiveBalance → gT, getBaseRewardPerIncrement → gB,
  getTotalActiveBalance_toNat → gN, PARTICIPATION_FLAG_WEIGHTS → pW, blockPerIncrement → bP,
  processRewardsAndPenalties → pR, getCurrentEpoch → ce, flagRewardWeight → fW,
  slashedBalanceSum → Z, BeaconBlockBody → BB, ExecutionEngine → EE
open _root_.EthLib.Base renaming bind_ok_iff → bk, mapError_ok_iff → mE
open Nat renaming le_trans → lt

private abbrev I := Preset.mainnet
private abbrev BS := BeaconState I
private abbrev FS := ForkedBeaconState I
variable {C : Config} {K : SignatureChecks} {fork : Base.Fork} {U r a b : ℕ}
  {s t u : BS fork} {i : ValidatorIndex} {d : Gwei}

/-- Balances and pending deposits. -/
private abbrev S (s : BS fork) := bS s + pS s
/-- The weight of the recorded votes, for which proposers were paid. -/
private abbrev W (s : BS fork) := fW I (bP I s) s
/-- The base rewards of an epoch at `U` Gwei of active stake. -/
private abbrev E (U : ℕ) := 64 * (Nat.sqrt U + 2)
private abbrev Q (U r : ℕ) (s : BS fork) := aT s ≤ U ∧ 100 * eS s ≤ r * aT s

private theorem inc : I.EFFECTIVE_BALANCE_INCREMENT.toNat = 10^9 := rfl

private theorem base {T p : Gwei} (h : gB I T = .ok p) (u : T.toNat ≤ U) :
    T.toNat / 10^9 * p.toNat ≤ E U := by
  rcases Nat.eq_zero_or_pos T.toNat with z | z
  · simp [z]
  rw [toNat_getBaseRewardPerIncrement h]
  exact (div_mul_div_sqrt_le (increment := 10^9) z 64).trans (by unfold E; gcongr)

private theorem dv (i : Invariant s) : 10^9 ∣ aT s := by
  unfold aT
  rw [inc]
  generalize h : (Finset.sum _ _ : ℕ) = x
  have d : 10^9 ∣ x := h ▸ Finset.dvd_sum fun j _ => by
    cases h : s.validators.data[j]? with
    | none => simp
    | some v =>
      exact Nat.dvd_of_mod_eq_zero ((UInt64.toNat_mod ..).symm.trans (congrArg UInt64.toNat
        (i.aligned maxEffectiveBalancesAligned_mainnet v (Array.mem_of_getElem? h))))
  rcases max_choice (10^9) x with h | h <;> rw [h]
  exact d

private theorem part {x r a : ℕ} (d : 10^9 ∣ a) (h : 100 * x ≤ r * a) :
    100 * (x / 10^9) ≤ r * (a / 10^9) := by
  obtain ⟨k, rfl⟩ := d
  rw [Nat.mul_div_cancel_left _ (by decide)]
  have := Nat.div_mul_le_self x (10^9)
  have : r * (10^9 * k) = 10^9 * (r * k) := by ring
  omega

/-- Two epochs of votes. -/
private theorem votes (i : Invariant s) (q : Q U r s) : 100 * W s ≤ 108 * r * E U := by
  have w : W s ≤ 2 * (eS s / 10^9) * bP I s * 54 := flagRewardWeight_le ..
  have c := part (dv i) q.2
  have p : aT s / 10^9 * bP I s ≤ E U := by
    unfold blockPerIncrement
    split
    · cases a : gT s with
      | error => simp
      | ok T =>
        cases b : gB I T with
        | error => simp [b]
        | ok p => simpa only [b, ← gN a] using base b (gN a ▸ q.1)
    · simp
  generalize E U = e at *
  generalize W s = w' at *
  generalize bP I s = P at *
  generalize eS s / _ = x at *
  generalize aT s / _ = y at *
  calc _ ≤ 100 * (2 * x * P * 54) := Nat.mul_le_mul_left _ w
    _ = 108 * (100 * x) * P := by ring
    _ ≤ 108 * (r * y) * P := by gcongr
    _ = 108 * r * (y * P) := by ring
    _ ≤ _ := by gcongr

private theorem w54 : ((List.finRange pW.length).map fun i => pW[i].toNat).sum = 54 := by decide

private abbrev V (p : ℕ) (B : Fin pW.length → Gwei) := ((List.finRange pW.length).map fun j =>
  pW[j].toNat * p * ((B j).toNat / 10^9) ^ 2).sum

/-- The rewards of an epoch, for any set of voters. -/
private theorem rewards (al : .altair ≤ fork) (x : s.RegistryIndexable) (wh : 10^9 ∣ aT s)
    (q : Q U r s) (hr : 100 ≤ r) (ok : pR C s = .ok t) :
    640000 * bS t ≤ 640000 * bS s + 54 * r ^ 2 * E U := by
  by_cases g : ce s = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis C g] at ok
    cases ok
    omega
  have k := ok
  simp only [pR, g, al, ↓reduceIte, ↓reduceDIte, bk] at k
  obtain ⟨d, dO, -⟩ := k
  have f := fun j => mapM_ok_of_mem dO j (List.mem_finRange j)
  simp only [getFlagIndexDeltas, bk, liftAccessor_ok] at f
  choose _ l lO B bO _ _ T a _ using f
  replace a := a ⟨0, by decide⟩
  generalize T ⟨0, _⟩ = T at a
  have ta := gN a
  have low : 10^9 ≤ T.toNat := (getTotalActiveBalance_bounds a).1
  obtain ⟨p, per⟩ :=
    DirectSafety.Apriori.Internal.perIncrement_exists (preset := I)
      (Nat.lt_of_lt_of_le (by decide) low) (by decide)
  have h : bS t * (T.toNat / 10^9 * 64) ≤ _ :=
    processRewardsAndPenalties_balanceSum_le al x ok a per fun j => ⟨_, lO j, bO j⟩
  have c := base per (ta ▸ q.1)
  rw [← ta] at wh
  have u : ∀ j, 100 * ((B j).toNat / 10^9) ≤ r * (T.toNat / 10^9) := fun j => by
    refine part wh ?_
    obtain ⟨-, lt, h⟩ := getTotalBalance_ok_iff.mp (bO j)
    have b : sumMarked s.validators.data (markIndices s.validators.data.size (l j)) ≤ eS s := by
      rw [sumMarked_eq_sum, effectiveBalanceSum_eq_sum_range]
      refine sum_map_le_sum_map fun j _ => ?_
      split <;> omega
    have m := Nat.mul_le_mul hr low
    have q := q.2
    rw [← ta] at q
    rw [h, UInt64.max_def]
    split
    · rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]; omega
    · rw [inc]; omega
  have pos : 0 < T.toNat / 10^9 := by omega
  have sum : 10000 * V p.toNat B ≤ 54 * (p.toNat * (r * (T.toNat / 10^9)) ^ 2) := by
    rw [V, ← w54, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
    refine sum_map_le_sum_map fun j _ => ?_
    have v := u j
    generalize pW[j].toNat = g
    generalize p.toNat = p
    generalize (B j).toNat / _ = c at v ⊢
    generalize r * _ = d at v ⊢
    calc 10000 * (g * p * c ^ 2) = g * (p * (100 * c) ^ 2) := by ring
      _ ≤ g * (p * d ^ 2) := by gcongr
  change _ ≤ bS s * (T.toNat / 10^9 * 64) + V p.toNat B at h
  generalize T.toNat / _ = x at *
  generalize V _ _ = y at h sum
  generalize E U = e at *
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc 640000 * bS t * x = 10000 * (bS t * (x * 64)) := by ring
    _ ≤ 10000 * (bS s * (x * 64) + y) := Nat.mul_le_mul_left _ h
    _ = 640000 * bS s * x + 10000 * y := by ring
    _ ≤ 640000 * bS s * x + 54 * (p.toNat * (r * x) ^ 2) := by gcongr
    _ = (640000 * bS s + 54 * r ^ 2 * (x * p.toNat)) * x := by ring
    _ ≤ (640000 * bS s + 54 * r ^ 2 * e) * x := by gcongr

/-- An epoch transition. -/
private theorem epoch (al : .altair ≤ fork) (i : Invariant s) (q : Q U r s) (hr : 100 ≤ r)
    (ok : processEpoch C K s = .ok t) :
    640000 * S t ≤ 640000 * S s + 54 * r ^ 2 * E U := by
  obtain ⟨c, d, hd, rO, tl⟩ := processEpoch_cut .rewards ok
  -- The stages after the rewards bring no ether.
  have y : S t ≤ S d := by
    obtain ⟨_, _, a, b, c⟩ := tl.cut_after (last := .effectiveBalances) (by decide)
    have x := a.transport (fun s t => S t ≤ S s) (fun _ => le_rfl) (fun p q => q.trans p)
      fun _ m _ _ ok => supply_le_of_mem_stagesBetween m ok
    have y := supply_le_of_action (by simp) b
    have z := bE (sameBalancesRegistryScores_tail al c).1
    have w := c.transport LoadKept LoadKept.refl LoadKept.trans fun k m _ _ ok => by
      by_cases r : k = .participation
      · cases r
        have e := action_cases.mp ok
        simp only [Edge, al, ↓reduceDIte] at e
        cases e
        exact ⟨rfl, rfl⟩
      · refine loadKeptLaws.epochEdge ⟨?_, ?_, r, ?_⟩ ok <;>
          exact ne_of_mem_of_not_mem m (by decide)
    have v := pE w.2
    simp only [S] at *
    omega
  obtain _ | ⟨jO, _ | ⟨iO, ⟨⟩⟩⟩ := hd
  have jE := action_cases.mp jO
  have iE := action_cases.mp iO
  simp only [Edge, al, ↓reduceDIte] at jE iE
  have rE : pR C c = .ok d := action_cases.mp rO
  obtain ⟨-, -, -, -, -, v, -⟩ := processJustificationAndFinalization_keeps jE
  have sl := processJustificationAndFinalization_slot jE
  have f := processInactivityUpdates_frame iE
  have a : aT c = aT s := by
    rw [f]; simp only [aT, isActiveAt, ce, v, sl]; rfl
  have e : eS c = eS s := by rw [f]; simp only [eS, v]
  have z : S c = S s := by
    rw [f]
    obtain rfl | ⟨_, _, _, w⟩ := processJustificationAndFinalization_ok jE
    · rfl
    · rw [← weighJustificationAndFinalization_frame w]; rfl
  have x := i.registryIndexable
  unfold BeaconState.RegistryIndexable at x
  rw [← v, ← congrArg (·.validators) f] at x
  have h := rewards al x (a ▸ dv i) ⟨a ▸ q.1, by rw [a, e]; exact q.2⟩ hr rE
  have pd : pS d = pS c := pE (by rw [processRewardsAndPenalties_frame rE])
  simp only [S] at *
  omega

/-- the withdrawals of a block -/
private abbrev D (el : .pectra ≤ fork) (gl : fork < .glamsterdam) (b : BB I fork) : ℕ :=
  (((b.executionPayload ⟨lt (by decide) el, gl⟩).withdrawals
    (lt (by decide) el)).data.toList.map (·.amount.toNat)).sum
/-- a step that brings at most `a`, and a 4096th of what it slashes -/
private abbrev A (s t : BS fork) := t.slashings = s.slashings
private def R (a : ℕ) (s t : BS fork) : Prop := Z s ≤ Z t ∧ 4096 * S t + Z s ≤ 4096 *
    (S s + a) + Z t
/-- a step that moves no ether -/
private def F (s t : BS fork) : Prop := t.balances = s.balances ∧
  t.pendingDeposits = s.pendingDeposits ∧ A s t

private theorem R.trans (x : R a s t) (y : R b t u) : R (a + b) s u := by
  unfold R at *; omega
private theorem R.of (z : A s t) (h : S t ≤ S s + a) : R a s t := by
  have := slashedBalanceSum_eq_of_slashings z
  unfold R; omega
private theorem F.k (h : F s t) : R 0 s t := .of h.2.2 (by
  simp only [S, bE h.1, pE h.2.1]; omega)
private theorem R.refl (s : BS fork) : R 0 s s := .of rfl le_rfl
private theorem F.trans (x : F s t) (y : F t u) : F s u :=
  ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.trans x.2.2⟩
private theorem R.fold {α ε : Type} {f : BS fork → α → Except ε (BS fork)} {w : α → ℕ}
    (h : ∀ {a x b}, f a x = .ok b → R (w x) a b) {l : List α} (ok : l.foldlM f s = .ok t) :
    R (l.map w).sum s t := by
  simpa using foldlM_ok_weighted (fun t c => R c s t) w
    (fun _ _ _ _ p ok => p.trans (h ok)) (.refl s) ok
private theorem R.fold0 {α ε : Type} {f : BS fork → α → Except ε (BS fork)}
    (h : ∀ {a x b}, f a x = .ok b → R 0 a b) {l : List α} (ok : l.foldlM f s = .ok t) :
    R 0 s t := by simpa using R.fold (w := fun _ => 0) h ok

private theorem setV {v : Validator} (ok : s.setValidator i v = .ok t) : F s t := by
  obtain ⟨_, rfl⟩ := setValidator_ok ok
  exact ⟨rfl, rfl, rfl⟩
private theorem exit (ok : initiateValidatorExit C s i = .ok t) : F s t :=
  have h := initiateValidatorExit_facts ok 0
  ⟨h.1, h.2.2.1, h.2.1⟩

variable {el : .pectra ≤ fork} {e : EE I fork}

private theorem push {x : PendingDeposit} (b : t.balances = s.balances)
    (z : A s t) (h : (t.pendingDeposits el).data = (s.pendingDeposits el).data.push x) :
    R x.amount.toNat s t :=
  .of z (by simp only [S, bE b, pendingDepositSum_of_push el h]; omega)

private theorem request {x : DepositRequest}
    (ok : processDepositRequest s el x = .ok t) : R x.amount.toNat s t := by
  obtain ⟨run, rfl⟩ := processDepositRequest_ok ok
  exact push (el := el) (x := ⟨_, _, x.amount, _, _⟩) rfl rfl run.pendingOk

private theorem withdraw {x : WithdrawalRequest}
    (ok : processWithdrawalRequest C s el x = .ok t) : F s t :=
  ⟨processWithdrawalRequest_balances ok, (loadKept_processWithdrawalRequest ok).2,
    (withdrawalRequest_potential ok 0).1⟩

private theorem set {v : Gwei} (ok : s.setBalance i v = .ok t) : A s t ∧
    t.pendingDeposits = s.pendingDeposits := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  exact ⟨rfl, rfl⟩
private theorem up (ok : increaseBalance s i d = .ok t) : A s t ∧
    S t = S s + d.toNat := by
  have h := balanceSum_increaseBalance ok
  obtain ⟨_, k⟩ := increaseBalance_ok ok
  have p := pE (set k).2
  exact ⟨(set k).1, by simp only [S]; omega⟩
private theorem put {n : i.toNat < s.balances.data.size} {v : Gwei} :
    bS (s.putBalance i.toNat n v) + s.balances.data[i.toNat].toNat =
      bS s + v.toNat := by
  have h := sum_set_add (l := s.balances.data.toList.map (·.toNat)) (i := i.toNat)
    (by simpa using n) v.toNat
  simp only [List.getElem_map, Array.getElem_toList] at h
  simpa only [bS, BeaconState.putBalance, Array.toList_set, List.map_set] using h
private theorem down (ok : decreaseBalance s i d = .ok t) : A s t ∧ S t ≤ S s := by
  obtain ⟨n, rfl⟩ := decreaseBalance_eq_ok_iff.mp ok
  refine ⟨rfl, Nat.add_le_add_right (?_ : _ ≤ bS s) (pS s)⟩
  have h := put (n := n) (v := Uint64.saturatingSub s.balances.data[i.toNat] d)
  rw [Uint64.toNat_saturatingSub] at h
  omega

/-- the excess of a validator moves to the queue -/
private theorem excess (ok : queueExcessActiveBalance s el i = .ok t) : R 0 s t := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps ok
  by_cases h : I.MIN_ACTIVATION_BALANCE < run.balance
  · obtain ⟨n, l⟩ := setBalance_ok (run.loweredOk h)
    have o := run.balanceOk
    unfold getBalance at o
    simp only [Array.getElem?_eq_getElem n, Except.ok.injEq] at o
    have q := put (n := n) (v := I.MIN_ACTIVATION_BALANCE)
    rw [o] at q
    have p := pendingDepositSum_of_push (s := s) (t := run.result) el (by
      rw [run.pendingDeposits_result, ite_eq_left h, appendWithinLimit_data (run.pendingOk h)])
    have v := UInt64.lt_iff_toNat_lt.mp h
    refine .of (by rw [run.result_writes]) ?_
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)] at p
    have e : bS run.result = bS (s.putBalance i.toNat n I.MIN_ACTIVATION_BALANCE) :=
      bE (by rw [run.balances_result, ite_eq_left h, l])
    simp only [S, p, e]
    omega
  · rw [run.result_of_not_lt h]
    exact .refl _

private theorem merge {x : ConsolidationRequest}
    (ok : processConsolidationRequest C s el x = .ok t) : R 0 s t := by
  have c {t : BS fork} {i} (ok : switchToCompoundingValidator s el i = .ok t) : R 0 s t := by
    obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
    exact (setV run.switchedOk).k.trans (excess run.queuedOk)
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩
  · exact .refl _
  · exact c h
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps h
    obtain ⟨_, w⟩ := setValidator_ok run.writtenOk
    have h : F s run.written := by rw [w]; exact ⟨rfl, rfl, rfl⟩
    exact h.k

/-- the slasher gets a 4096th of what is slashed -/
private theorem slash {w : Option ValidatorIndex} (el : .pectra ≤ fork)
    (ok : slashValidator C s i w = .ok t) : R 0 s t := by
  obtain ⟨run, h⟩ := slashValidator_ok ok
  have e := (exit run.exitedOk).trans (setV run.markedOk)
  have l := down run.loweredOk
  have x := up run.raisedOk
  have y := up run.whistleblowerPaidOk
  have c : A run.whistleblowerPaid t ∧ S t = S run.whistleblowerPaid := by
    rw [h, run.result_writes]; exact ⟨rfl, rfl⟩
  have p := proposerShare_le run.rewardOk
  have r := run.slashedOk
  have k := run.slashingsOk
  have nz : I.EPOCHS_PER_SLASHINGS_VECTOR ≠ 0 := by decide
  simp only [readCircular, nz, ↓reduceDIte, Except.ok.injEq] at r
  simp only [writeCircularRooted, nz, ↓reduceDIte, Except.ok.injEq] at k
  obtain ⟨_, n⟩ := Uint64.addChecked_ok_iff.mp run.totalOk
  have z : t.slashings = run.slashings := c.1.trans (y.1.trans (x.1.trans l.1))
  have m : Z t + run.slashed.toNat = Z s + run.total.toNat := by
    simp only [Z, z, ← k, ← r, ← e.2.2,
      Serialization.Ssz.RootedVector.elements_set, Vector.toList_set, List.map_set]
    simpa using sum_set_add (l := run.marked.slashings.elements.toList.map (·.toNat))
      (i := (ce s % I.EPOCHS_PER_SLASHINGS_VECTOR).toNat)
      (by simp only [List.length_map, Vector.length_toList]; exact toNat_mod_lt nz)
      run.total.toNat
  have g : S { run.marked with slashings := run.slashings } = S s := by
    simp only [S, bS, pS, e.1, e.2.1]
  have q := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr p)
  rw [UInt64.toNat_div, show (parameters I fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat =
    4096 by simp only [parameters, ge_iff_le, el, ↓reduceIte]; decide] at p q
  have l := l.2
  rw [g] at l
  unfold R
  omega

private theorem deposit {x : Deposit} (el : .pectra ≤ fork)
    (ok : processDeposit C K s x = .ok t) : R x.data.amount.toNat s t := by
  obtain ⟨-, -, n, -, h⟩ := processDeposit_ok ok
  change R _ { s with eth1DepositIndex := n } t
  rcases applyDeposit_cases h with rfl | ⟨el, m, p, a, k, rfl⟩ | ⟨q, -⟩
  · exact .of rfl (Nat.le_add_right _ _)
  · have o : R 0 { s with eth1DepositIndex := n } m := by
      rcases a with rfl | ⟨-, a⟩
      · exact .refl _
      · have b := balanceSum_addValidatorToRegistry_le a
        obtain ⟨g, rfl⟩ := addValidatorToRegistry_ok a
        exact .of rfl (Nat.add_le_add_right b _)
    simpa using o.trans (push
      (t := { m with pendingDeposits := fun _ => p }) rfl rfl k)
  · exact absurd q (Nat.not_lt.mpr el)

private theorem requests {el : .pectra ≤ fork ∧ fork < .glamsterdam} {b : BB I fork}
    (ok : processExecutionRequests C s b el = .ok t) :
    R ((b.executionRequests el).deposits.data.toList.map (·.amount.toNat)).sum s t := by
  simp only [processExecutionRequests, bk, ← Array.foldlM_toList] at ok
  obtain ⟨_, d, _, w, c⟩ := ok
  simpa using (R.fold (w := fun x : DepositRequest => x.amount.toNat) request d).trans
    ((R.fold0 (fun h => (withdraw h).k) w).trans (R.fold0 merge c))

/-- the withdrawals of a payload leave the balances in full -/
private theorem paid {al : .bellatrix ≤ fork} (el : .pectra ≤ fork) (gl : fork < .glamsterdam)
    {b : BB I fork}
    (ok : processBlockExecution C K e s b al = .ok t) : A s t ∧
    S t + D el gl b = S s := by
  obtain ⟨run, rfl⟩ := processBlockExecution_ok ok
  obtain ⟨x, h, w, k⟩ := processWithdrawals_expected gl
    (run.withdrawnOk (lt (by decide) el))
  have b := balanceSum_applyExpectedWithdrawals h k
  have ng : ¬ Fork.glamsterdam ≤ fork := Nat.not_le.mpr gl
  simp only [ng, false_and, ↓reduceIte, ← w] at b
  have f : A s run.withdrawn := by
    refine applyExpectedWithdrawals_of_setters A (fun _ => rfl) (fun x y => y.trans x)
      (fun ok => ?_) ?_ ?_ ?_ ?_ ?_ ?_ k
    · obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, h⟩⟩ := applyWithdrawal_cases ok
      · rfl
      · exact (down h).1
    all_goals exact fun _ _ => rfl
  have p := pE (loadKept_processBlockExecution ok).2
  refine ⟨f, ?_⟩
  change pS run.withdrawn = _ at p
  change bS run.withdrawn + pS run.withdrawn + _ = _
  simp only [S, D]
  omega

/-- the sync committee and the proposer that includes it -/
private theorem seats {al : .altair ≤ fork} {g : SyncAggregate I}
    (ok : processSyncAggregate C K s al g = .ok t)
    (e : gT s = gT u) (h : aT u ≤ U) :
    ∃ a, 896 * a ≤ E U ∧ R a s t := by
  obtain ⟨run, rfl⟩ := processSyncAggregate_ok ok
  have o := run.proposerRewardOk
  simp only [syncProposerReward, bk, liftAccessor_ok, liftArith, mE] at o
  obtain ⟨m, mO, o⟩ := o
  rw [Uint64.mulChecked_ok_iff] at mO
  rw [Uint64.divChecked_ok_iff, mO.2] at o
  obtain ⟨T, p, tO, pO, -, v⟩ := syncParticipantReward_ok run.rewardOk
  have c := base pO (gN (e ▸ tO) ▸ h)
  have f := run.nextOk
  rw [← Array.foldlM_toList] at f
  have w := R.fold (w := fun _ => run.reward.toNat + run.proposerReward.toNat) (fun {a m b} ok => by
    cases g : m.2
    · have l := down ((applySyncReward_ok_iff_of_unsigned g).mp ok)
      exact .of l.1 (by omega)
    · obtain ⟨q, rfl⟩ := applySyncReward_ok_of_signed g ok
      have x := up q.raisedOk
      have y := up q.paidOk
      exact .of (y.1.trans x.1) (by change S q.paid ≤ _; omega)) f
  have n : (run.members.zip g.syncCommitteeBits.bits.toArray).toList.length ≤ 512 := by
    simp; exact .inr (by decide)
  simp only [List.map_const', List.sum_replicate_nat] at w
  refine ⟨_, ?_, w⟩
  rw [Nat.mul_comm p.toNat] at v
  change _ = T.toNat / 10^9 * p.toNat * 2 / 64 / 32 / 512 at v
  have o : _ = run.reward.toNat * 8 / 56 := o.2
  have n := Nat.mul_le_mul_right (run.reward.toNat + run.proposerReward.toNat) n
  generalize T.toNat / 10^9 * p.toNat = x at *
  generalize E U = y at *
  generalize List.length _ * _ = z at *
  omega

/-- the operations: slashings, then votes, then the steps that bring deposits -/
private theorem ops {k : BB I fork} {q : Slot} (el : .pectra ≤ fork)
    (gl : fork < .glamsterdam) (ok : processOperations C K s k q = .ok t) :
    ∃ p a b, k.proposerSlashings.data.toList.foldlM (processProposerSlashing C K) s =
        .ok p ∧
      k.attesterSlashings.data.toList.foldlM (processAttesterSlashing C K) p = .ok a ∧
      k.attestations.data.toList.foldlM (processAttestation C K · q ·) a = .ok b ∧
      R 0 s a ∧ A a b ∧ R (blockDepositAmount k) b t := by
  have ng : ¬ Fork.glamsterdam ≤ fork := Nat.not_le.mpr gl
  simp only [processOperations, ng, ↓reduceDIte, bk, ensure_ok_iff,
    ← Array.foldlM_toList, el] at ok
  obtain ⟨_, _, _, _, _, x, _, y, _, z, _, d, _, e, _, c, r⟩ := ok
  refine ⟨_, _, _, x, y, z, ?_, ?_, ?_⟩
  · exact (R.fold0 (fun h => slash el (slashValidator_of_processProposerSlashing h)) x).trans
      (R.fold0 (fun h => foldlM_slashIfSlashable_rel (R 0) R.refl .trans
        (fun _ _ h => slash el h) (foldlM_slashIfSlashable_of_processAttesterSlashing h)) y)
  · refine foldlM_ok_rel A (fun _ => rfl)
      (fun x y => y.trans x) (fun _ _ _ ok => ?_) z
    rw [processAttestation_of_altair (lt (by decide) el)] at ok
    obtain ⟨run, rfl⟩ := processAttestationAltair_steps ok
    rw [run.result_writes]
    exact (up run.raisedOk).1.trans (by rw [setEpochParticipation_eq])
  · have c := processBlsToExecutionChanges_step_of F (fun _ => ⟨rfl, rfl, rfl⟩) .trans
      (fun h => by obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok h; exact setV run.nextOk) c
    have w := (R.fold (w := fun x : Deposit => x.data.amount.toNat) (deposit el) d).trans
      ((R.fold0 (fun h => (exit (processVoluntaryExit_initiates h)).k) e).trans
        (c.k.trans (requests r)))
    simpa only [blockDepositAmount, ng, el, ↓reduceDIte, Nat.zero_add] using w

/-- **A block, its withdrawals counted.** -/
private theorem full {k : BeaconBlock I fork} {e : EE I fork}
    (el : .pectra ≤ fork) (gl : fork < .glamsterdam) (h : aT s ≤ U)
    (ok : processBlock C K e s k = .ok t) :
    ∃ a, 896 * a ≤ E U ∧
    S t + D el gl k.body ≤
    S s + blockDepositAmount k.body + (Z t - Z s) / 4096 + a + (fW I (bP I s) t - W s) / 448 := by
  obtain ⟨run, r⟩ := processBlock_ok ok
  have st := OperationsInput.of_run run.input
  obtain ⟨_, _, b, x, y, z, r1, r2, r3⟩ := ops el gl run.operatedOk
  have v := attestations_supply_le ok st x y z
  have sy := run.syncAggregate_ok
  rw [← r] at sy
  have al : Fork.altair ≤ fork := lt (by decide) el
  simp only [al, ↓reduceDIte] at sy
  have o := syncStart_same ok (lt (by decide) el) sy
  obtain ⟨a, a1, a2⟩ := seats sy o h
  obtain ⟨x, hx⟩ := st.exists_run
  have p := paid el gl (x.executedOk (lt (by decide) el))
  have f1 : F s x.headed := by
    obtain ⟨_, _, w⟩ := processBlockHeader_eq x.headedOk
    rw [w, x.parentedBefore gl]
    exact ⟨rfl, rfl, rfl⟩
  have f2 : F x.executed run.input.result := by
    rw [hx]
    obtain ⟨_, w⟩ := processRandao_eq x.revealedOk
    obtain ⟨_, _, u⟩ := processEth1Data_eq (x.votedOk)
    rw [w] at u
    change F x.executed x.voted
    exact ⟨congrArg (·.balances) u, congrArg (·.pendingDeposits) u, congrArg (·.slashings) u⟩
  have g := f1.k
  have g' := f2.k
  have q : Z _ = Z _ := slashedBalanceSum_eq_of_slashings p.1
  have q' : Z _ = Z _ := slashedBalanceSum_eq_of_slashings r2
  refine ⟨a, a1, ?_⟩
  unfold R at *
  simp only [S, W] at *
  omega
private abbrev ep (x : FS) : ℕ := (ce x.state).toNat
private abbrev L (r U : ℕ) := (378 * r ^ 2 + 10800 * r) * E U

/-- what a run may add, in 1/4480000 of a Gwei -/
private abbrev P (r U w d l n : ℕ) (b z : FS) := ∃ G, 4096 * G ≤ l ∧
  4480000 * (S z.state + w) + 10000 * W b.state + ep b * L r U ≤
    4480000 * (S b.state + d + G) + 10000 * W z.state + ep z * L r U + n * (5000 * E U)

/-- caching the roots of a slot -/
private theorem kept {s c : BS fork} (ok : processSlot s = .ok c) : W c = W s ∧ S c = S s ∧
    aT c = aT s ∧ eS c = eS s ∧ ce c = ce s := by
  obtain ⟨w, rfl⟩ := processSlot_ok ok
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- a later slot of the same epoch -/
private theorem later {s : BS fork} {n : Slot} (h : ce { s with slot := n } =
    ce s) : W { s with slot := n } = W s := by
  have a : gT { s with slot := n } = gT s := by
    unfold gT
    rw [h]
    rfl
  simp only [W, bP, a]
  rfl

private theorem slot {b x y : FS} {o d l n : ℕ} (al : .altair ≤ x.fork) (i : Invariant x.state)
    (q : Q U r x.state) (hr : 100 ≤ r) (ok : advanceSlotAcross C K x = .ok y)
    (p : P r U o d l n b x) : P r U o d l n b y := by
  obtain ⟨f, s⟩ := x
  obtain ⟨t, sO, uO⟩ := bk.mp ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps sO
  have u := (processUpgrades_supply_le uO).1
  have us := processUpgrades_slot uO
  have a := getCurrentEpoch_toNat y.state
  rw [us] at a
  change ep y = run.next.toNat / 32 at a
  rw [run.next_toNat, Nat.succ_div, ← run.next_toNat] at a
  have a' := getCurrentEpoch_toNat s
  change ep ⟨f, s⟩ = s.slot.toNat / 32 at a'
  rw [← a'] at a
  obtain ⟨k1, k2, k3, k4, k5⟩ := kept run.cachedOk
  have v : 100 * W s ≤ _ := votes i q
  obtain ⟨G, g, p⟩ := p
  refine ⟨G, g, ?_⟩
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨d, eO⟩ | ⟨d, eO⟩
  · have dv : 32 ∣ run.next.toNat := Nat.dvd_of_mod_eq_zero
      ((UInt64.toNat_mod ..).symm.trans (congrArg UInt64.toNat d))
    rw [ite_eq_left dv] at a
    have hc := (frame_processSlot run.cachedOk).invariant i
    have h := epoch al hc (U := U) (r := r) (by rw [Q, k3, k4]; exact q) hr eO
    rw [k2] at h
    change S y.state ≤ S run.epoched at u
    rw [a, Nat.add_mul]
    have z : 1 * L r U = 7 * (54 * r ^ 2 * E U) + 100 * (108 * r * E U) := by ring
    rw [z]
    change _ ≤ 4480000 * _ + 10000 * W s + _ + _ at p
    omega
  · have nd : ¬ 32 ∣ run.next.toNat := fun h => d (UInt64.toNat_inj.mp
      ((UInt64.toNat_mod ..).trans (Nat.mod_eq_zero_of_dvd h)))
    rw [ite_eq_right nd] at a
    have r' : run.result = { run.cached with slot := run.next } := by
      unfold AdvanceSlotRun.result; rw [eO]
    rw [processUpgrades_of_not_due (upgradeDue_of_not_first d)] at uO
    cases uO
    have e : ce run.result = ce s := UInt64.toNat_inj.mp a
    have w : W run.result = W s := by
      rw [r'] at e ⊢
      exact (later (e.trans k5.symm)).trans k1
    have z : S run.result = S s := by rw [r']; exact k2
    change 4480000 * (S run.result + _) + _ + _ ≤ _ + 10000 * W run.result + _ + _
    rw [w, z, a]
    exact p


public section

/-- Over a mainnet run in Electra and Fulu, net issuance satisfies a square-root cap in stake. -/
theorem netIssuance_le_of_run {config : Config} {checks : SignatureChecks}
    {g b y : ForkedBeaconState .mainnet}
    -- The chain starts from a valid genesis state.
    (genesis : Genesis config checks g)
    -- A prefix run reaches the start state of the window.
    (before : Run config checks g b)
    -- The measured suffix run continues from `b` to `y`.
    (run : Run config checks b y)
    -- The window starts at Electra or later.
    (electra : .pectra ≤ b.fork)
    -- The window ends before Gloas.
    (fulu : y.fork < .glamsterdam)
    {stake share : ℕ}
    -- Total effective stake is at least 100% of active stake.
    (all : 100 ≤ share)
    -- Every state in the suffix stays within the active stake cap and effective stake ratio.
    (states : ∀ z ∈ run.states, activeBalanceTotal z.state ≤ stake ∧
      100 * effectiveBalanceSum z.state ≤ share * activeBalanceTotal z.state) :
    -- Number of epochs spanned by the window, inclusive.
    let epochs := (getCurrentEpoch y.state).toNat + 1 - (getCurrentEpoch b.state).toNat
    -- Total Gwei withdrawn across blocks of the window.
    let withdrawn := (run.stepList fun step => step.casesOn (fun _ => [])
      fun {f} {_ _} _ signed _ _ => if h : .pectra ≤ f ∧ f < .glamsterdam then
        ((signed.message.body.executionPayload ⟨Nat.le_trans (by decide) h.1, h.2⟩).withdrawals
          (Nat.le_trans (by decide) h.1)).data.toList.map (·.amount.toNat) else []).sum
    -- Total slashed-balance increase across steps of the window.
    let slashed := (run.stepList fun {s t} _ =>
      [slashedBalanceSum t.state - slashedBalanceSum s.state]).sum
    -- Net issuance counting balances, pending deposits, withdrawals, deposits, and slashings.
    let issued := balanceSum y.state + pendingDepositSum y.state + withdrawn -
      (balanceSum b.state + pendingDepositSum b.state + run.spent.deposits + slashed / 4096)
    -- Scaled net issuance is bounded by the epoch span times the square-root rate.
    4480000 * issued ≤ epochs * ((378 * share ^ 2 + 10800 * share + 160000) *
        (64 * (Nat.sqrt stake + 2))) := by
  intro epochs withdrawn slashed issued
  have i := before.invariant genesis.invariant
  have p : P share stake withdrawn run.spent.deposits slashed run.blockCount b y := by
    dsimp only [withdrawn, slashed]
    clear issued slashed withdrawn epochs
    induction run with
    | nil => exact ⟨0, le_rfl, by simp [Run.stepList, Run.spent, Run.blockCount]⟩
    | @snoc x y pre st ih =>
      have e := fork_le_of_chainSteps pre.chainSteps
      have g := Nat.lt_of_le_of_lt st.chainStep.fork_le fulu
      have p := ih g fun z m => states z (List.mem_append_left _ m)
      have q := states x (List.mem_append_left _ (by cases pre <;> simp [Run.states]))
      simp only [Run.stepList, List.sum_append]
      cases st with
      | slot ok =>
        obtain ⟨G, g, k⟩ := slot (lt (by decide) (lt electra e)) (pre.invariant i) q all ok p
        exact ⟨G, lt g (Nat.le_add_right _ _), k⟩
      | @block f s t en k due ok =>
        obtain ⟨br, rfl⟩ := applySignedBlock_steps ok
        obtain ⟨a, y, h⟩ := full (lt electra e) g q.1 br.processedOk
        have m := processBlock_flagRewardWeight_le br.processedOk
        have w := processBlock_blockPerIncrement br.processedOk
        have x : ep ⟨_, br.processed⟩ = ep ⟨_, _⟩ :=
          congrArg (fun s : Slot => (s / 32).toNat) (frame_processBlock br.processedOk).slot
        obtain ⟨G, g', p⟩ := p
        dsimp only
        rw [dite_eq_left ⟨lt electra e, g⟩]
        refine ⟨G + (Z br.processed - Z s) / 4096, ?_, ?_⟩
        · change _ ≤ _ + (Z br.processed - Z s + 0)
          omega
        change 4480000 * (S br.processed + (_ + D (lt electra e) g _)) + _ + _ ≤ 4480000 *
          (_ + (_ + blockDepositAmount k.message.body) + _) +
          10000 * W br.processed + ep ⟨_, br.processed⟩ * _ + (_ + 1) * _
        rw [x, Nat.add_mul]
        simp only [S, W, I, w] at *
        omega
  obtain ⟨G, h, p⟩ := p
  have m := Nat.mul_le_mul_right (5000 * E stake) (run.blockCount_le_epochs (by decide))
  have v := votes (run.invariant i) (states y (by cases run <;> simp [Run.states]))
  have e : ep b ≤ ep y := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  change _ ≤ epochs * 32 * _ at m
  change 4096 * G ≤ slashed at h
  change 4480000 * (S y.state + withdrawn) + _ + _ ≤ _ at p
  have j : issued = S y.state + withdrawn - (S b.state + run.spent.deposits + slashed / 4096) := rfl
  have w : epochs + ep b = ep y + 1 := Nat.sub_add_cancel (Nat.le_succ_of_le e)
  clear_value epochs withdrawn slashed issued
  have w := congrArg (· * L share stake) w
  have f : 4480000 * issued ≤ epochs * ((378 * share ^ 2 + 10800 * share + 160000) * E stake) := by
    have c : L share stake = 378 * share ^ 2 * E stake + 100 * (108 * share * E stake) := by ring
    have z : epochs * ((378 * share ^ 2 + 10800 * share + 160000) * E stake) =
      epochs * L share stake + epochs * 32 * (5000 * E stake) := by ring
    simp only [Nat.add_mul _ _ (L _ _)] at w
    rw [z]
    omega
  exact f

/-- At 40M ETH active stake and 3% idle stake, 82,200 epochs issue at most 1.25M ETH. -/
theorem netIssuance_le_mainnet_year_of_run {config : Config} {checks : SignatureChecks}
    {g b y : ForkedBeaconState .mainnet}
    -- The chain starts from a valid genesis state.
    (genesis : Genesis config checks g)
    -- A prefix run reaches the start state of the window.
    (before : Run config checks g b)
    -- The measured suffix run continues from `b` to `y`.
    (run : Run config checks b y)
    -- The window starts at Electra or later.
    (electra : .pectra ≤ b.fork)
    -- The window ends before Gloas.
    (fulu : y.fork < .glamsterdam)
    {stake share : ℕ}
    -- Total effective stake is at least 100% of active stake.
    (all : 100 ≤ share)
    -- Active stake stays at most 40 million ETH.
    (stakeBound : stake ≤ 40000000 * 10 ^ 9)
    -- Total effective stake is at most 103% of active stake.
    (shareBound : share ≤ 103)
    -- The suffix spans at most 82,200 epochs.
    (epochsBound : (getCurrentEpoch y.state).toNat + 1 - (getCurrentEpoch b.state).toNat ≤ 82200)
    -- Every state in the suffix stays within the active stake cap and effective stake ratio.
    (states : ∀ z ∈ run.states, activeBalanceTotal z.state ≤ stake ∧
      100 * effectiveBalanceSum z.state ≤ share * activeBalanceTotal z.state) :
    -- Total Gwei withdrawn across blocks of the window.
    let withdrawn := (run.stepList fun step => step.casesOn (fun _ => [])
      fun {f} {_ _} _ signed _ _ => if h : .pectra ≤ f ∧ f < .glamsterdam then
        ((signed.message.body.executionPayload ⟨Nat.le_trans (by decide) h.1, h.2⟩).withdrawals
          (Nat.le_trans (by decide) h.1)).data.toList.map (·.amount.toNat) else []).sum
    -- Total slashed-balance increase across steps of the window.
    let slashed := (run.stepList fun {s t} _ =>
      [slashedBalanceSum t.state - slashedBalanceSum s.state]).sum
    -- Net issuance counting balances, pending deposits, withdrawals, deposits, and slashings.
    let issued := balanceSum y.state + pendingDepositSum y.state + withdrawn -
      (balanceSum b.state + pendingDepositSum b.state + run.spent.deposits + slashed / 4096)
    -- Net issuance over the year is at most 1.25 million ETH.
    issued ≤ 1250000 * 10 ^ 9 := by
  have f := netIssuance_le_of_run genesis before run electra fulu all states
  dsimp only at f ⊢
  have r : Nat.sqrt stake ≤ 200000000 :=
    (Nat.sqrt_le_sqrt stakeBound).trans (Nat.sqrt_eq' 200000000 ▸ Nat.sqrt_le_sqrt (by decide))
  have h := f.trans (show _ ≤ 82200 * ((378 * 103 ^ 2 + 10800 * 103 + 160000) *
    (64 * (200000000 + 2))) by gcongr)
  omega

end

end NetIssuanceCapHelpers

end EthLib.Consensus
