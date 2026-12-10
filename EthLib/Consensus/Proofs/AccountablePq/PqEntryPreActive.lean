module

public import EthLib.Consensus.Proofs.AccountablePq.PqEntryFunding
public import EthLib.Consensus.Proofs.Transition.LookaheadActive
import EthLib.Consensus.Proofs.Transition.ChainRoots
-- The proofs use the private pending-deposit capacity of the funding ledger.
import all EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
-- The proofs use the private facts on the validators that the upgrade to PQ migrates.
import all EthLib.Consensus.Proofs.AccountablePq.PqEntryUpgrade

/-!
# The pre-active row at the PQ entry state

The pre-active stake is the stake of the validators neither active nor exited.

Each counts the larger of its effective balance and its balance up to its cap.

From Electra, only a pending deposit raises it, and the deposit carry pays for that deposit.

So along a run the pre-active stake and the deposit carry share one deposit allowance.

They grow by at most the deposit cap for each epoch from that of `x` through `high + 1`.

A sync committee drawn at the upgrade to Altair can hold a key that activates one epoch later.

Its sync rewards raise a pre-active balance, so the split state is after the Altair fork epoch.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Apriori
open EthLib.Consensus.Internal (preKeyCharge preKeyCharge_run StrandedWithdrawable)

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A validator is neither active nor exited when it activates and exits after the epoch. -/
private theorem preActive_iff {v : Validator} {e : Epoch} :
    (!isActiveValidator v e && decide (e < v.exitEpoch)) = true ↔
      e < v.activationEpoch ∧ e < v.exitEpoch := by
  unfold isActiveValidator
  by_cases early : e < v.activationEpoch
  · have notLe : ¬ v.activationEpoch ≤ e := UInt64.not_le.mpr early
    simp [notLe, early]
  · have le : v.activationEpoch ≤ e := UInt64.not_lt.mp early
    simp [le, early]

/-- Before PQ, along a run from genesis, the valued charges cover the pre-active stake.

A key that has not exited cannot withdraw, since its exit comes before its withdrawal. -/
private theorem preActiveStake_le_charges {g u : ForkedBeaconState preset}
    (run : Run config checks g u) (genesis : Genesis config checks g) :
    preActiveStake u ≤ ∑ i ∈ Finset.range u.state.validators.data.size,
      preKeyCharge (fun _ => true) u.state i true := by
  have exits := (Run.invariant genesis.invariant run).exitsOrdered
  unfold preActiveStake
  refine le_of_eq_of_le (funding_sum_zipIdx u.state.validators.data.toList fun v i =>
      if (!isActiveValidator v (getCurrentEpoch u.state) &&
          decide (getCurrentEpoch u.state < v.exitEpoch)) = true then
        max (effectiveAt u i)
          (min (actualBalanceAt u i) (withdrawalMaxEffectiveBalance preset u.fork v).toNat)
      else 0) ?_
  simp only [Array.length_toList, Array.getElem?_toList]
  refine Finset.sum_le_sum fun i _ => ?_
  cases found : u.state.validators.data[i]? with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    by_cases live : (!isActiveValidator v (getCurrentEpoch u.state) &&
        decide (getCurrentEpoch u.state < v.exitEpoch)) = true
    · obtain ⟨early, late⟩ := preActive_iff.mp live
      have unstranded : ¬ StrandedWithdrawable (getCurrentEpoch u.state) v := fun gone =>
        UInt64.not_lt.mpr (UInt64.le_trans (exits v (Array.mem_of_getElem? found)) gone.2.2) late
      rw [ite_eq_left live]
      unfold preKeyCharge
      simp only [found, Option.map_some, Option.getD_some, ↓reduceIte, ite_eq_right unstranded]
      by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH
      · simp [pending, effectiveAt, actualBalanceAt, found]
      · simp [pending, early, late, effectiveAt, actualBalanceAt, found]
    · rw [ite_eq_right live]
      exact Nat.zero_le _

/-- Before PQ, along a run from genesis, the valued charges are at most the pre-active stake.

A key without an activation epoch has no exit, so it is neither active nor exited. -/
private theorem charges_le_preActiveStake {g x : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis config checks g) (early : x.fork < .pq)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) :
    ∑ i ∈ Finset.range x.state.validators.data.size,
      preKeyCharge (fun _ => true) x.state i true ≤ preActiveStake x := by
  have order := run.activationExitOrder genesis early
  have finite : getCurrentEpoch x.state < FAR_FUTURE_EPOCH := by
    have bound := (getCurrentEpoch x.state).toNat_lt
    have differ := mt UInt64.toNat_inj.mp (getCurrentEpoch_ne_farFuture twoSlots x.state)
    apply UInt64.lt_iff_toNat_lt.mpr
    change _ < 18446744073709551615
    change _ ≠ 18446744073709551615 at differ
    omega
  unfold preActiveStake
  refine le_of_le_of_eq ?_ (funding_sum_zipIdx x.state.validators.data.toList fun v i =>
      if (!isActiveValidator v (getCurrentEpoch x.state) &&
          decide (getCurrentEpoch x.state < v.exitEpoch)) = true then
        max (effectiveAt x i)
          (min (actualBalanceAt x i) (withdrawalMaxEffectiveBalance preset x.fork v).toNat)
      else 0).symm
  simp only [Array.length_toList, Array.getElem?_toList]
  refine Finset.sum_le_sum fun i _ => ?_
  cases found : x.state.validators.data[i]? with
  | none => simp [preKeyCharge, found]
  | some v =>
    have ordered := order v (Array.mem_of_getElem? found)
    simp only [Option.map_some, Option.getD_some]
    unfold preKeyCharge
    simp only [found, Option.map_some, Option.getD_some, ↓reduceIte]
    by_cases gone : StrandedWithdrawable (getCurrentEpoch x.state) v
    · rw [ite_eq_left gone]
      exact Nat.zero_le _
    rw [ite_eq_right gone]
    by_cases pending : v.activationEpoch = FAR_FUTURE_EPOCH
    · have exit : v.exitEpoch = FAR_FUTURE_EPOCH := by
        rw [pending] at ordered
        have low := UInt64.le_iff_toNat_le.mp ordered
        have high := v.exitEpoch.toNat_lt
        apply UInt64.toNat_inj.mp
        change v.exitEpoch.toNat = 18446744073709551615
        change 18446744073709551615 ≤ v.exitEpoch.toNat at low
        omega
      have live := (preActive_iff (v := v) (e := getCurrentEpoch x.state)).mpr
        ⟨by rw [pending]; exact finite, by rw [exit]; exact finite⟩
      rw [ite_eq_left pending, ite_eq_left live]
      simp [effectiveAt, actualBalanceAt, found]
    · rw [ite_eq_right pending]
      by_cases live : getCurrentEpoch x.state < v.activationEpoch ∧
          getCurrentEpoch x.state < v.exitEpoch
      · rw [ite_eq_left live, ite_eq_left (preActive_iff.mpr live)]
        simp [effectiveAt, actualBalanceAt, found]
      · rw [ite_eq_right live]
        exact Nat.zero_le _

/-- The upgrade to PQ only moves exits earlier, so it does not raise the pre-active stake. -/
private theorem preActiveStake_upgradeToPq_le {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToPq config pre = .ok after) :
    preActiveStake (⟨.pq, after⟩ : ForkedBeaconState preset) ≤
      preActiveStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) := by
  have size := upgradeToPq_validators_size computed
  unfold preActiveStake
  dsimp only
  rw [getCurrentEpoch_upgradeToPq computed]
  refine sum_zipIdx_map_le _ _ _ _ 0 (by simp [size]) fun i h₁ h₂ => ?_
  have holds := migrated_getElem computed i (by simpa using h₂) (by simpa using h₁)
  obtain ⟨-, -, activation, credentials, exit, -⟩ := migrated_facts holds
  simp only [Array.getElem_toList, effectiveAt_upgradeToPq computed,
    actualBalanceAt_upgradeToPq computed, withdrawalMax_pq credentials]
  refine ite_le_ite (fun live => ?_) _
  obtain ⟨early, late⟩ := preActive_iff.mp live
  rw [activation] at early
  exact preActive_iff.mpr ⟨early, UInt64.lt_of_lt_of_le late exit⟩

/-- From Electra, the pre-active stake and the deposit carry at the Heze state share a bound.

The valued charges along the run without PQ grow by at most the deposit cap per epoch. -/
private theorem preActiveStake_add_fundingCarry_heze {g x s : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (electra : .pectra ≤ x.fork)
    (settled : config.ALTAIR_FORK_EPOCH.toNat < (getCurrentEpoch x.state).toNat)
    (early : s.fork < .pq) {high : Nat} {pre : BeaconState preset .hegota}
    (slot : advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩)
    (window : (getCurrentEpoch pre).toNat ≤ high + 1) :
    preActiveStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) +
        fundingCarry (⟨.hegota, pre⟩ : ForkedBeaconState preset) ≤
      preActiveStake x + fundingCarry x + depositCapFor config true * driftHorizon x high := by
  have before : x.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps tail.chainSteps) early
  -- Without PQ, the branch through the slot is a run from `x` to the Heze state.
  let head := shared.withoutPq twoSlots before
  let run := (tail.withoutPq twoSlots early).snoc (.slot slot)
  have bound := preKeyCharge_run head genesis.withoutPq run caps aligned electra true
    (fun _ {a} toA within => by
      -- Each proposer and each current sync committee key of the run is activated.
      have reach := head.append toA
      have aEarly : a.fork < .pq := Nat.lt_of_le_of_lt within (show Fork.hegota < .pq by decide)
      refine ⟨(reach.lookaheadActivated genesis.withoutPq aEarly).proposerActivated,
        fun altair key member => ?_⟩
      have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toA.chainSteps)
      obtain ⟨i, v, found, keyed, assigned, activated⟩ :=
        reach.syncCommittee_activation_settled genesis.withoutPq altair
          (by change config.ALTAIR_FORK_EPOCH.toNat < _; omega) key member
      exact ⟨i, v, found, keyed, assigned, UInt64.le_iff_toNat_le.mpr activated⟩)
    (fun _ => true) (depositCapFor config.withoutPq true)
    (fun a b e within ok matched => by
      simpa only [actualBalanceAt] using funding_pending_capacity (gloas := true) e
        (fun no => absurd no (by decide))
        (fun reached => absurd (Nat.le_trans reached within)
          (show ¬ Fork.pq ≤ .hegota by decide)) ok matched)
    (fun a b engine block _ ok => depositCarry_processBlock ok)
  -- The charges cover the stake at the Heze state, and are covered by it at `x`.
  have final := preActiveStake_le_charges (head.append run) genesis.withoutPq
  dsimp only at final
  have initial := charges_le_preActiveStake head genesis.withoutPq before twoSlots
  -- The epochs of the run fit the window.
  have later := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  change _ ≤ (getCurrentEpoch pre).toNat at later
  have epochs : (getCurrentEpoch pre).toNat - (getCurrentEpoch x.state).toNat ≤
      driftHorizon x high := by
    unfold driftHorizon
    omega
  have cap : depositCapFor config.withoutPq true = depositCapFor config true := rfl
  have scaled := Nat.mul_le_mul_left (depositCapFor config true) epochs
  simp only [fundingCarry, electra, show Fork.pectra ≤ Fork.hegota by decide, ↓reduceDIte,
    cap] at bound ⊢
  change _ ≤ (getCurrentEpoch pre).toNat at later
  omega

/-- From Electra, the pre-active stake and the deposit carry at the PQ entry state share a bound.

It is their sum at `x`, plus the deposit cap of Gloas for each epoch of the window. -/
theorem preActiveStake_add_fundingCarry_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset orders its caps, and its largest effective balances are whole increments.
    --
    -- It has at least two slots per epoch.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The start is from Electra, after the Altair fork epoch.
    (electra : .pectra ≤ x.fork)
    (settled : config.ALTAIR_FORK_EPOCH.toNat < (getCurrentEpoch x.state).toNat)
    -- The slot after `s` enters PQ at `t`.
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) {high : Nat}
    -- The epoch of `t` is at most `high + 1`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1) :
    preActiveStake t + fundingCarry t ≤
      preActiveStake x + fundingCarry x + depositCapFor config true * driftHorizon x high := by
  obtain ⟨pre, slot, post, upgraded, rfl⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  have epoch : (getCurrentEpoch pre).toNat ≤ high + 1 := by
    simpa only [getCurrentEpoch, (upgradeFrame_upgradeToPq upgraded).slot] using window
  have heze := preActiveStake_add_fundingCarry_heze shared tail genesis caps aligned twoSlots
    electra settled early slot epoch
  -- The upgrade keeps the deposit carry and only moves exits earlier.
  rw [fundingCarry_upgradeToPq upgraded]
  exact (Nat.add_le_add_right (preActiveStake_upgradeToPq_le upgraded) _).trans heze

/-- The same bound holds at the Heze state that the upgrade to PQ reads. -/
theorem preActiveStake_heze_le_of_enterPq {g x s t : ForkedBeaconState preset}
    -- A run from a genesis state `g` reaches `x`, and a branch continues it to `s`.
    (shared : Run config checks g x) (tail : Run config checks x s)
    (genesis : Genesis config checks g)
    -- The preset orders its caps, and its largest effective balances are whole increments.
    --
    -- It has at least two slots per epoch.
    (caps : CapOrder preset) (aligned : MaxEffectiveBalancesAligned preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The start is from Electra, after the Altair fork epoch.
    (electra : .pectra ≤ x.fork)
    (settled : config.ALTAIR_FORK_EPOCH.toNat < (getCurrentEpoch x.state).toNat)
    -- The slot after `s` enters PQ at `t`.
    (crossing : advanceSlotAcross config checks s = .ok t) (early : s.fork < .pq)
    (entered : .pq ≤ t.fork) {high : Nat}
    -- The epoch of `t` is at most `high + 1`.
    (window : (getCurrentEpoch t.state).toNat ≤ high + 1)
    -- Without PQ, the slot after `s` ends at the Heze state `pre`.
    {pre : BeaconState preset .hegota}
    (slot : advanceSlotAcross config.withoutPq checks s = .ok ⟨.hegota, pre⟩) :
    preActiveStake (⟨.hegota, pre⟩ : ForkedBeaconState preset) ≤
      preActiveStake x + fundingCarry x + depositCapFor config true * driftHorizon x high := by
  obtain ⟨pre', slot', post, upgraded, rfl⟩ :=
    advanceSlotAcross_withoutPq_of_pq twoSlots crossing early entered
  -- The slot without PQ is a function, so both Heze states are one.
  obtain rfl : pre' = pre := by
    have same := Except.ok.inj (slot'.symm.trans slot)
    cases same
    rfl
  have epoch : (getCurrentEpoch pre').toNat ≤ high + 1 := by
    simpa only [getCurrentEpoch, (upgradeFrame_upgradeToPq upgraded).slot] using window
  have heze := preActiveStake_add_fundingCarry_heze shared tail genesis caps aligned twoSlots
    electra settled early slot' epoch
  omega

end EthLib.Consensus.DirectSafety
