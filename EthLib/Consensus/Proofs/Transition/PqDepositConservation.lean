-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.PqRegisteredKey
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoad

/-!
# Proofs: pending-deposit balance conservation for PQ-registered validators

At each PQ epoch boundary, every registered validator gains what leaves the pending queue for it.

After every applied prefix of pending deposits, its key still names its index with exact credit.

Source: [EIP-7251][e7251] (pending deposit queue processing).

[e7251]: https://eips.ethereum.org/EIPS/eip-7251
-/

public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Consensus

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}

/-- Entering PQ from Heze through upgrade processing runs the PQ upgrade directly. -/
private theorem upgradeToPq_of_entry (entered : processUpgrades config checks
    { fork := .hegota, state := pre } = .ok { fork := .pq, state := post }) :
    upgradeToPq config pre = .ok post := by
  rw [processUpgrades] at entered
  split at entered
  · obtain ⟨next, ok, rest⟩ := bind_ok_iff.mp entered
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨out, upgraded, rfl⟩ := ok
    have same := processUpgrades_eq_of_pq_le rest (Nat.le_refl _)
    cases same
    exact upgraded
  · cases entered

section

variable {position : Nat} {data : Vector UInt8 80} {s t : BeaconState preset .pq}
    (upgraded : upgradeToPq config pre = .ok post)
    (distinct : PqRegistrationsDistinct pre (by decide))
    (inside : position < pre.validators.data.size)
    (registered : (validatorPqData pre)[position.toUInt64]? = some data)
    (prefixKeys : validatorKeys post <+: validatorKeys s)

include upgraded distinct inside registered prefixKeys

/-- Applying a list of pending deposits preserves upgraded keys and credits matching amounts. -/
private theorem balance_after_applied {ds : List PendingDeposit}
    (applied : ds.foldlM (applyPendingDeposit config checks) s = .ok t) :
    validatorKeys post <+: validatorKeys t ∧
      actualBalanceAt { fork := .pq, state := t } position =
        actualBalanceAt { fork := .pq, state := s } position + pendingAmount (ds.filter fun d =>
          depositRegistryKey .pq d.pubkey == requestPubkey { bytes := pqKey data }) := by
  induction ds generalizing s with
  | nil =>
    cases applied
    exact ⟨prefixKeys, by simp [pendingAmount]⟩
  | cons d ds ih =>
    rw [List.foldlM_cons, bind_ok_iff] at applied
    obtain ⟨m, one, rest⟩ := applied
    have keys := prefixKeys.trans (frame_applyPendingDeposit one).pubkeysPrefix
    obtain ⟨kept, balance⟩ := ih keys rest
    refine ⟨kept, ?_⟩
    rw [balance]
    have found := findIdx?_registeredKey upgraded distinct inside registered prefixKeys
    obtain ⟨small, hit, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    by_cases same : depositRegistryKey .pq d.pubkey = requestPubkey { bytes := pqKey data }
    · obtain ⟨i, atPos, raised⟩ :=
        applyPendingDeposit_registeredKey upgraded distinct inside registered prefixKeys same one
      rw [actualBalanceAt_increaseBalance raised, atPos]
      simp [pendingAmount, same, Nat.add_assoc]
    · have unchanged : m.balances.data[position]? = s.balances.data[position]? := by
        cases lookup : s.validators.data.findIdx? (·.pubkey == depositRegistryKey .pq d.pubkey) with
        | none =>
          rcases applyPendingDeposit_new_cases lookup one with rfl | ⟨-, added⟩
          · rfl
          exact (addValidatorToRegistry_kept (by decide) added small).2.1
        | some j =>
          refine applyPendingDeposit_known_others lookup one position ?_
          rintro rfl
          obtain ⟨_, other, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp lookup
          exact same ((beq_iff_eq.mp other).symm.trans (beq_iff_eq.mp hit))
      simp [actualBalanceAt, unchanged, same]

end

variable {s t : BeaconState preset .pq}

/-- Splitting a pending-deposit pass conserves the filtered amount across applied and remaining. -/
private theorem queue_split (pass : PendingDepositsRun config checks s (by decide))
    (keep : PendingDeposit → Bool) :
    pendingAmount ((s.pendingDeposits (by decide)).data.toList.filter keep) =
      pendingAmount (pass.applied.filter keep) +
        pendingAmount (pass.pending.data.toList.filter keep) := by
  have perm := ((pass.perm.filter keep).map (fun d => d.amount.toNat)).sum_eq
  rw [pass.split, pass.pushed]
  simp only [pendingAmount, List.filter_append, List.map_append, List.sum_append] at perm ⊢
  omega

/-- Epoch stages before pending deposits keep both the validator key list and pending queue. -/
private theorem before_deposits (epoch : EpochPaymentsRun config checks s t) :
    validatorKeys epoch.reset = validatorKeys s ∧
      epoch.reset.pendingDeposits = s.pendingDeposits := by
  have just := EpochStage.action_cases.mp epoch.justifiedOk
  have unchanged : validatorKeys epoch.justified = validatorKeys s := by
    rw [validatorKeys, validatorKeys, just.validators_eq ⟨nofun, nofun, nofun⟩]
  have laws := (mutatorEpochFrameLaws (preset := preset) (fork := .pq)).toEpochStepLaws.and
    loadKeptLaws
  have kept := laws.trans (laws.epochEdge (by decide) epoch.scoredOk) <|
    laws.trans (laws.epochEdge (by decide) epoch.rewardedOk) <|
    laws.trans (laws.epochEdge (by decide) epoch.registeredOk) <|
    laws.trans (laws.epochEdge (by decide) epoch.slashedOk)
      (laws.epochEdge (by decide) epoch.resetOk)
  exact ⟨(validatorKeys_eq_of_prefix_size kept.1.pubkeysPrefix kept.2.1).trans unchanged,
    kept.2.2.trans (loadKept_justification just).2⟩

/-- Epoch stages after pending deposits leave the pending-deposit queue unchanged. -/
private theorem after_deposits (epoch : EpochPaymentsRun config checks s t) :
    t.pendingDeposits = epoch.deposited.pendingDeposits := by
  have consolidated := loadKeptLaws.epochEdge (by decide) epoch.consolidatedOk
  have paid := EpochStage.action_cases.mp epoch.paidOk
  simp only [EpochStage.Edge, show Fork.glamsterdam ≤ .pq by decide, ↓reduceDIte] at paid
  have settled : epoch.settled = epoch.paid :=
    epoch.settledOk.eq_of_forall_ok_self fun _ mem => absurd mem List.not_mem_nil
  have updated := loadKeptLaws.epochEdge (by decide) epoch.updatedOk
  have later : LoadKept epoch.updated t := by
    refine epoch.laterOk.transport LoadKept LoadKept.refl LoadKept.trans fun k mem a b ok => ?_
    by_cases rotate : k = .participation
    · subst k
      have edge := EpochStage.action_cases.mp ok
      simp only [EpochStage.Edge, show Fork.altair ≤ .pq by decide, ↓reduceDIte] at edge
      rw [← edge]
      exact ⟨rfl, rfl⟩
    refine loadKeptLaws.epochEdge ⟨?_, ?_, rotate, ?_⟩ ok <;>
      rintro rfl <;> exact absurd mem (by decide)
  rw [later.2, updated.2, settled, (loadKept_builderPayments paid).2, consolidated.2]

/-- At each PQ epoch boundary, a registered validator gains what leaves the queue for its key.

After each prefix of applied deposits, the key still names that index and the credit is exact. -/
theorem Run.pq_pendingDeposits_balance_conservation {g : ForkedBeaconState preset}
    {h : BeaconState preset .hegota} {last : BeaconState preset .pq}
    -- The chain starts at genesis.
    (genesis : Genesis config checks g)
    -- The run reaches a Heze state.
    (history : Run config checks g { fork := .hegota, state := h })
    -- One slot advances under Heze rules before the fork upgrade.
    (advance : advanceSlot config checks h = .ok pre)
    -- Upgrade processing takes the state to PQ.
    (entry : processUpgrades config checks { fork := .hegota, state := pre } =
      .ok { fork := .pq, state := post })
    -- The run continues at PQ to the final state.
    (run : Run config checks { fork := .pq, state := post } { fork := .pq, state := last })
    -- Any epoch crossed by the PQ run.
    (k : Nat) (low : (getCurrentEpoch post).toNat ≤ k) (high : k < (getCurrentEpoch last).toNat) :
    -- Some PQ boundary slot in the run crosses from epoch k to k + 1.
    ∃ (s : BeaconState preset .pq) (slot : AdvanceSlotRun config checks s)
      (ok : advanceSlotAcross config checks { fork := .pq, state := s } =
        .ok { fork := .pq, state := slot.result })
      (epoch : EpochPaymentsRun config checks slot.cached slot.epoched),
      run.Contains (.slot ok) ∧
      (getCurrentEpoch s).toNat = k ∧
      (getCurrentEpoch slot.result).toNat = k + 1 ∧
      -- The deposit pass at this boundary ends at the post-deposit epoch state.
      ∃ pass : PendingDepositsRun config checks epoch.reset (of_decide_eq_true rfl),
        pass.result = epoch.deposited ∧
        -- Every PQ registration kept by the upgrade obeys queue conservation and prefix stability.
        ∀ (i : Fin pre.validators.data.size) (data : Vector UInt8 80),
          (validatorPqData pre)[i.val.toUInt64]? = some data →
          actualBalanceAt { fork := .pq, state := epoch.deposited } i.val +
              pendingAmount
                ((slot.result.pendingDeposits (of_decide_eq_true rfl)).data.toList.filter
                  fun d => depositRegistryKey .pq d.pubkey ==
                    requestPubkey { bytes := pqKey data (of_decide_eq_true rfl) }) =
            actualBalanceAt { fork := .pq, state := epoch.reset } i.val +
              pendingAmount ((s.pendingDeposits (of_decide_eq_true rfl)).data.toList.filter
                fun d => depositRegistryKey .pq d.pubkey ==
                  requestPubkey { bytes := pqKey data (of_decide_eq_true rfl) }) ∧
          ∀ ds : List PendingDeposit, ds <+: pass.applied → ∃ m,
            ds.foldlM (applyPendingDeposit config checks) epoch.reset = .ok m ∧
            m.validators.data.findIdx? (·.pubkey ==
              requestPubkey { bytes := pqKey data (of_decide_eq_true rfl) }) = some i.val ∧
            actualBalanceAt { fork := .pq, state := m } i.val =
              actualBalanceAt { fork := .pq, state := epoch.reset } i.val +
                pendingAmount (ds.filter fun d => depositRegistryKey .pq d.pubkey ==
                  requestPubkey { bytes := pqKey data (of_decide_eq_true rfl) }) := by
  have distinct := advanceSlot_pqRegistrationsDistinct advance (by decide)
    (history.pqRegistrationsDistinct genesis _)
  obtain ⟨⟨f, s⟩, n, front, ok, back, split, before, after⟩ := run.cross_split k low high
  have le := fork_le_of_chainSteps front.chainSteps
  have ge := fork_le_of_chainSteps ((Run.nil.snoc (.slot ok)).append back).chainSteps
  have same : f = .pq := Fork.ctorIdx_injective (Nat.le_antisymm ge le)
  subst f
  obtain ⟨t, slotOk, upgrades⟩ := bind_ok_iff.mp ok
  obtain rfl := processUpgrades_eq_of_pq_le upgrades (Nat.le_refl _)
  obtain ⟨slot, rfl⟩ := advanceSlot_steps slotOk
  have boundary : slot.next % preset.SLOTS_PER_EPOCH = 0 := by
    apply nextSlot_boundary_of_crossing slot.next_toNat
    change (getCurrentEpoch s).toNat = k at before
    change (getCurrentEpoch slot.result).toNat = k + 1 at after
    rw [getCurrentEpoch_toNat] at before after
    exact before.trans_lt (Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) after.symm)
  have epochOk := slot.epochedOk
  rw [processEpochIfLastSlot_of_boundary boundary] at epochOk
  obtain ⟨epoch⟩ := (processEpoch_trace epochOk).through_payments
  have deposits := EpochStage.action_cases.mp epoch.depositedOk
  simp only [EpochStage.Edge, show Fork.pectra ≤ .pq by decide, ↓reduceDIte] at deposits
  obtain ⟨pass, finished⟩ := processPendingDeposits_applied deposits
  have keys := (validatorKeys_prefix_and_distinct_of_chainSteps front.chainSteps
    (.inr (Nat.le_refl _))).1
  refine ⟨s, slot, ok, epoch, ?_, before, after, pass, finished.symm, ?_⟩
  · rw [split, Run.contains_append]
    exact .inl (.last _ _)
  obtain ⟨sameKeys, sameQueue⟩ := before_deposits epoch
  have prefixKeys : validatorKeys post <+: validatorKeys epoch.reset := by
    rw [sameKeys]
    exact keys.trans (frame_processSlot slot.cachedOk).pubkeysPrefix
  have cached : slot.cached.pendingDeposits = s.pendingDeposits := by
    obtain ⟨_, eq⟩ := processSlot_ok slot.cachedOk
    rw [eq]
  have upgraded := upgradeToPq_of_entry entry
  intro i data registered
  constructor
  · have balance := (balance_after_applied upgraded distinct i.isLt registered prefixKeys
      pass.applies).2
    have final : slot.result.pendingDeposits = pass.result.pendingDeposits :=
      (after_deposits epoch).trans (congrArg BeaconState.pendingDeposits finished)
    rw [final, finished, ← cached, ← sameQueue,
      queue_split pass (fun d => depositRegistryKey .pq d.pubkey ==
        requestPubkey { bytes := pqKey data (of_decide_eq_true rfl) })]
    change actualBalanceAt { fork := .pq, state := pass.next } i.val + _ = _
    rw [balance]
    exact Nat.add_assoc _ _ _
  · rintro ds ⟨rest, split⟩
    have applied := pass.applies
    rw [← split, List.foldlM_append, bind_ok_iff] at applied
    obtain ⟨m, ran, _⟩ := applied
    obtain ⟨kept, balance⟩ :=
      balance_after_applied upgraded distinct i.isLt registered prefixKeys ran
    exact ⟨m, ran, findIdx?_registeredKey upgraded distinct i.isLt registered kept, balance⟩

end EthLib.Consensus
