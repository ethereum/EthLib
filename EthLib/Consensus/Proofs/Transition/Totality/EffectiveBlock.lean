module

public import EthLib.Consensus.Proofs.Transition.Totality.Rewards
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock

import EthLib.Base.Proofs.Uint64
import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Totality.Supply
import EthLib.Consensus.Proofs.Transition.Withdrawals
import Batteries.Data.UInt

/-!
# Proofs: a block raises the effective balances only through new validators

A block keeps the effective balance of each validator that was there before it.

Each new validator starts with an effective balance of at most `MAX_EFFECTIVE_BALANCE`.

Before Electra that is the cap of a deposit, and from Electra a deposit adds a validator at zero.

So a block raises the sum of the effective balances by at most that much per new validator.

A new validator also starts with at most the amount of its deposit.

So a block raises that sum by at most the Gwei of its deposits and deposit requests.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- The second state keeps each effective balance of the first, and grows its registry.

Each validator past the end of the first registry has an effective balance at most the cap. -/
private def Joined (cap : Nat) (s t : BeaconState preset fork) : Prop :=
  EffectiveKept s t ∧ s.validators.data.size ≤ t.validators.data.size ∧
    ∀ j, s.validators.data.size ≤ j → j < t.validators.data.size →
      effectiveAt ⟨fork, t⟩ j ≤ cap

private theorem Joined.refl (cap : Nat) (s : BeaconState preset fork) : Joined cap s s :=
  ⟨EffectiveKept.refl s, Nat.le_refl _, fun _ low high => absurd high (Nat.not_lt.mpr low)⟩

private theorem Joined.trans {cap : Nat} {s t u : BeaconState preset fork}
    (one : Joined cap s t) (two : Joined cap t u) : Joined cap s u := by
  refine ⟨EffectiveKept.trans one.1 two.1 one.2.1, Nat.le_trans one.2.1 two.2.1,
    fun j low high => ?_⟩
  by_cases inside : j < t.validators.data.size
  · rw [two.1 j inside]
    exact one.2.2 j low inside
  · exact two.2.2 j (Nat.not_lt.mp inside) high

/-- A step that keeps the size of the registry and each effective balance in it. -/
private theorem Joined.of_kept {cap : Nat} {s t : BeaconState preset fork}
    (kept : EffectiveKept s t) (size : t.validators.data.size = s.validators.data.size) :
    Joined cap s t :=
  ⟨kept, Nat.le_of_eq size.symm, fun _ low high => absurd (size ▸ high) (Nat.not_lt.mpr low)⟩

/-- A step that keeps the registry. -/
private theorem Joined.of_validators {cap : Nat} {s t : BeaconState preset fork}
    (same : t.validators.data = s.validators.data) : Joined cap s t :=
  Joined.of_kept (effectiveKept_data same) (by rw [same])

/-- A step that appends one validator with an effective balance at most the cap. -/
private theorem Joined.push {cap : Nat} {s t : BeaconState preset fork} {validator : Validator}
    (pushed : t.validators.data = s.validators.data.push validator)
    (le : validator.effectiveBalance.toNat ≤ cap) : Joined cap s t := by
  refine ⟨fun i inside => ?_, by simp [pushed], fun j low high => ?_⟩
  · simp [effectiveAt, pushed, Array.getElem?_push, Nat.ne_of_lt inside]
  · have last : j = s.validators.data.size := by
      simp only [pushed, Array.size_push] at high
      omega
    subst last
    simpa [effectiveAt, pushed] using le

/-- A validator from a deposit has an effective balance at most `MAX_EFFECTIVE_BALANCE`.

The deposit comes before Electra, or brings in no Gwei. -/
private theorem getValidatorFromDeposit_effectiveBalance_le_max
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (early : fork < .pectra ∨ amount = 0) :
    (getValidatorFromDeposit preset fork pubkey credentials amount).effectiveBalance.toNat ≤
      preset.MAX_EFFECTIVE_BALANCE.toNat := by
  unfold getValidatorFromDeposit
  rcases early with early | rfl
  · -- Before Electra the cap of every validator is `MAX_EFFECTIVE_BALANCE`.
    simp only [maxEffectiveBalanceAtFork, UInt64.toNat_min]
    split
    · exact absurd ‹_› (Nat.not_le.mpr early)
    · exact Nat.min_le_right _ _
  · -- No Gwei gives an effective balance of zero.
    simp [UInt64.toNat_min]

/-- A deposit of a block keeps each effective balance and adds at most one validator.

That validator has an effective balance at most `MAX_EFFECTIVE_BALANCE`. -/
private theorem joined_processDeposit {before : fork < .hegota} {deposit : Deposit}
    {s t : BeaconState preset fork}
    (computed : processDeposit config checks before s deposit = .ok t) :
    Joined preset.MAX_EFFECTIVE_BALANCE.toNat s t := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  rcases applyDeposit_cases applied with rfl | ⟨_, middle, _, rfl | ⟨-, added⟩, -, rfl⟩ |
    ⟨early, applied⟩
  · exact Joined.of_validators rfl
  · exact Joined.of_validators rfl
  · -- From Electra a deposit with a new key adds a validator with no Gwei.
    exact Joined.push (by simpa using addValidatorToRegistry_validators_eq_push added)
      (getValidatorFromDeposit_effectiveBalance_le_max (.inr rfl))
  · rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ | ⟨_, added⟩
    · exact Joined.of_validators rfl
    · exact Joined.of_validators (by rw [increaseBalance_validators raised])
    · rw [depositExtras_of_lt_pq (Nat.lt_trans early (by decide))] at added
      exact Joined.push (by simpa using addValidatorToRegistry_validators_eq_push added)
        (getValidatorFromDeposit_effectiveBalance_le_max (.inl early))

/-- A relation holds across a block when it holds across each step that keeps the registry. -/
private theorem processBlock_cut_of
    -- A relation between two states of the fork.
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    -- The relation is reflexive.
    (refl : ∀ s, R s s)
    -- The relation is transitive.
    (trans : ∀ {s t u}, R s t → R t u → R s u)
    -- It holds across a step that keeps each effective balance and the size of the registry.
    (kept : ∀ {s t}, EffectiveKept s t → t.validators.data.size = s.validators.data.size → R s t)
    -- An engine, the states before and after, and a block.
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The relation holds across the whole block.
    R state after ∨
      -- Or, before Heze, it holds up to a state `attested` and from a state `deposited`.
      ∃ (before : fork < .hegota) (attested deposited : BeaconState preset fork),
        R state attested ∧
        -- The deposits of the block take `attested` to `deposited`.
        (block.body.deposits before).data.toList.foldlM (processDeposit config checks before)
          attested = .ok deposited ∧
        -- The relation holds from `deposited` to `after`.
        R deposited after := by
  have same {s t : BeaconState preset fork} (data : t.validators.data = s.validators.data) :
      R s t :=
    kept (effectiveKept_data data) (by rw [data])
  have sized {s t : BeaconState preset fork} (keeps : EffectiveKept s t) (sizes : SameSizes s t) :
      R s t :=
    kept keeps sizes.1
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have head : R state run.input.result :=
    (OperationsInput.of_run run.input).step_of _ refl trans
      (fun _ paid => by
        obtain ⟨keeps, size⟩ := effectiveKept_parentPayload paid
        exact kept keeps size)
      (fun headed => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact same rfl)
      (fun _ executed => same (by rw [processBlockExecution_validators executed]))
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact same rfl)
      (fun _ voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        rw [← rest]
        exact same rfl)
  have tail : R run.operated run.result := run.syncedStep_of R refl fun _ synced => by
    obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
    exact same rfl
  rcases processOperations_cut_of R refl trans
      (fun slashed => sized (effectiveKept_proposerSlashing slashed)
        (sameSizes_processProposerSlashing slashed))
      (fun slashed => sized (effectiveKept_attesterSlashing slashed)
        (sameSizes_processAttesterSlashing slashed))
      (fun attested => sized (effectiveKept_data (by rw [(processAttestation_registry attested).1]))
        (sameSizes_processAttestation attested))
      (fun exited => sized (effectiveKept_voluntaryExit exited)
        (sameSizes_processVoluntaryExit exited))
      (fun changed => sized (effectiveKept_blsChange changed)
        (sameSizes_processBlsToExecutionChange changed))
      run.operatedOk with
    ⟨-, whole⟩ | ⟨_, attested, deposited, changed, toAttested, depositedOk, toChanged, requested⟩
  · exact .inl (trans head (trans whole tail))
  refine .inr ⟨_, attested, deposited, trans head toAttested, depositedOk,
    trans toChanged (trans ?_ tail)⟩
  -- From Electra the requests keep the registry.
  split at requested
  · exact sized (effectiveKept_requests requested) (sameSizes_processExecutionRequests requested)
  · simp only [pure, Except.pure, Except.ok.injEq] at requested
    subst requested
    exact refl _

/-- A block keeps each effective balance and adds validators within `MAX_EFFECTIVE_BALANCE`. -/
private theorem joined_processBlock {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    Joined preset.MAX_EFFECTIVE_BALANCE.toNat state after := by
  rcases processBlock_cut_of _ (Joined.refl _) Joined.trans Joined.of_kept computed with
    whole | ⟨_, _, _, toAttested, depositedOk, toAfter⟩
  · exact whole
  exact toAttested.trans <| (foldlM_ok_rel _ (Joined.refl _) Joined.trans
    (fun _ _ _ ok => joined_processDeposit ok) depositedOk).trans toAfter

/-- A block raises the sum of the effective balances only through its new validators.

Each of them adds at most `MAX_EFFECTIVE_BALANCE`. -/
theorem processBlock_effectiveBalanceSum_le {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    effectiveBalanceSum after ≤ effectiveBalanceSum state +
      (after.validators.data.size - state.validators.data.size) *
        preset.MAX_EFFECTIVE_BALANCE.toNat := by
  obtain ⟨kept, grows, joined⟩ := joined_processBlock computed
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le grows
  rw [effectiveBalanceSum_eq_sum_range after, effectiveBalanceSum_eq_sum_range state, hk,
    Nat.add_sub_cancel_left]
  have first : ((List.range state.validators.data.size).map fun j =>
      ((after.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0).sum =
      ((List.range state.validators.data.size).map fun j =>
      ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0).sum := by
    congr 1
    apply List.map_congr_left
    intro j hj
    exact kept j (List.mem_range.mp hj)
  rw [← first, List.range_add, List.map_append, List.sum_append, List.map_map]
  refine Nat.add_le_add_left ((sum_map_le (high := preset.MAX_EFFECTIVE_BALANCE.toNat)
    fun i inside => ?_).trans_eq (by rw [List.length_range])) _
  have size := List.mem_range.mp inside
  exact joined (state.validators.data.size + i) (Nat.le_add_right _ _) (by omega)

/-- A deposit of a block raises the sum of the effective balances by at most its amount.

From Electra a new key adds a validator at zero, and its amount waits in the queue. -/
private theorem effectiveBalanceSum_processDeposit_le {before : fork < .hegota}
    {deposit : Deposit} {s t : BeaconState preset fork}
    (computed : processDeposit config checks before s deposit = .ok t) :
    effectiveBalanceSum t ≤ effectiveBalanceSum s + deposit.data.amount.toNat := by
  -- The steps other than a new validator keep the registry, so they keep the sum.
  have keep {u v : BeaconState preset fork} (same : v.validators = u.validators) :
      effectiveBalanceSum v = effectiveBalanceSum u := by
    unfold effectiveBalanceSum
    rw [same]
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  have indexed := keep (u := s) (v := { s with eth1DepositIndex := fun _ => next }) rfl
  rcases applyDeposit_cases applied with rfl | ⟨_, middle, pending, rfl | ⟨-, added⟩, -, rfl⟩ |
    ⟨-, applied⟩
  · exact Nat.le_add_right_of_le indexed.le
  · exact Nat.le_add_right_of_le ((keep rfl).trans indexed).le
  · have raised := effectiveBalanceSum_addValidatorToRegistry_le added
    have queued := keep (u := middle) (v := { middle with pendingDeposits := fun _ => pending }) rfl
    simp only [UInt64.toNat_zero, Nat.add_zero] at raised
    omega
  · exact (effectiveBalanceSum_applyPendingDeposit_le applied).trans
      (Nat.add_le_add_right indexed.le _)

/-- A block raises the sum of the effective balances by at most the Gwei of its deposits.

That Gwei also counts the deposit requests, which add no validator. -/
theorem processBlock_effectiveBalanceSum_le_deposits {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    effectiveBalanceSum after ≤ effectiveBalanceSum state + blockDepositAmount block.body := by
  rcases processBlock_cut_of (fun s t => effectiveBalanceSum t ≤ effectiveBalanceSum s)
      (fun _ => Nat.le_refl _) (fun one two => two.trans one)
      (fun keeps size => (effectiveBalanceSum_eq_of_effectiveKept size keeps).le) computed with
    whole | ⟨before, attested, deposited, toAttested, depositedOk, toAfter⟩
  · exact whole.trans (Nat.le_add_right _ _)
  -- The deposits of the block raise the sum by at most their amounts.
  have raised := foldlM_ok_le_add_sum effectiveBalanceSum (·.data.amount.toNat)
    (fun _ _ _ ok => effectiveBalanceSum_processDeposit_le ok) depositedOk
  have amount : ((block.body.deposits before).data.toList.map (·.data.amount.toNat)).sum ≤
      blockDepositAmount block.body := by
    unfold blockDepositAmount
    simp only [before, ↓reduceDIte]
    omega
  omega

end EthLib.Consensus
