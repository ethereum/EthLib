module

public import EthLib.Consensus.Proofs.Transition.Totality.Potential
public import EthLib.Consensus.Proofs.Transition.Totality.PotentialSteps
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.Operations

/-!
# Proofs: a block raises the supply potential only by what flows in

A block raises the supply potential by the same amounts as the supply.

- It brings in the amounts of its deposits and of its deposit requests.
- A slashing moves the larger of a balance and an effective balance out of the shares.
  - It records only the effective balance, and pays at most the whistleblower reward.
- The attestations and the sync aggregate pay their rewards into balances.

A withdrawal lowers a balance, which can only lower a share.

A validator can be slashed only before its withdrawable epoch, where its share covers both.

From Electra, a switch to compounding credentials queues the excess of a balance.

Its effective balance is then at most the least balance to activate, so the share does not grow.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- The steps before the operations bring only the deposit requests of the parent payload. -/
theorem potentialRise_operationsInput {epoch : Nat} {engine : ExecutionEngine preset fork}
    {state input : BeaconState preset fork} {block : BeaconBlock preset fork}
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (started : OperationsInput config checks engine state block input) :
    PotentialRise epoch (if gloas : .glamsterdam ≤ fork then
      ((block.body.parentExecutionRequests gloas).deposits.data.toList.map
        (·.amount.toNat)).sum else 0) state input := by
  obtain ⟨parented, headed, executed, revealed, paidOk, headerOk, executionOk, randaoOk,
    eth1Ok⟩ := started
  -- From Gloas the payload of the parent brings its deposit requests.
  have paid : PotentialRise epoch (if gloas : .glamsterdam ≤ fork then
      ((block.body.parentExecutionRequests gloas).deposits.data.toList.map
        (·.amount.toNat)).sum else 0) state parented := by
    split at paidOk
    · rename_i gloas
      simp only [gloas, ↓reduceDIte]
      exact potentialRise_parentPayload caps delay paidOk
    · rename_i gloas
      simp only [gloas, ↓reduceDIte]
      cases paidOk
      exact PotentialRiseOn.refl epoch _
  have executed : PotentialRise epoch 0 headed executed := by
    split at executionOk
    · exact potentialRise_blockExecution executionOk
    · cases executionOk
      exact PotentialRiseOn.refl epoch _
  have voted : PotentialRise epoch 0 revealed input := by
    split at eth1Ok
    · exact potentialRise_eth1 eth1Ok
    · cases eth1Ok
      exact PotentialRiseOn.refl epoch _
  have whole := paid.trans <| (potentialRise_header headerOk).trans <| executed.trans <|
    (potentialRise_randao randaoOk).trans voted
  simpa using whole

/-- The changes of credentials keep the potential. -/
theorem potentialRise_blsToExecutionChanges {epoch : Nat} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork}
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (computed : processBlsToExecutionChanges config checks s body = .ok t) :
    PotentialRise epoch 0 s t :=
  processBlsToExecutionChanges_step_of (PotentialRise epoch 0) (PotentialRiseOn.refl epoch)
    (fun one two => one.trans two) (potentialRise_blsChange delay) computed

/-- From Electra to Fulu, the requests of a block raise the potential by at most their deposits.
-/
theorem potentialRise_executionRequests {epoch : Nat} {s t : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {range : .pectra ≤ fork ∧ fork < .glamsterdam}
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (computed : processExecutionRequests config s body range = .ok t) :
    PotentialRise epoch
      (((body.executionRequests range).deposits.data.toList.map (·.amount.toNat)).sum) s t := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, requestedDeposits, _, withdrawals, consolidations⟩ := computed
  have whole := (PotentialRiseOn.foldlM
    (amount := fun request : DepositRequest => request.amount.toNat)
    (fun _ _ _ ok => potentialRise_depositRequest (epoch := epoch) ok) requestedDeposits).trans <|
    (PotentialRiseOn.foldlM_zero
      (fun _ _ _ ok => potentialRise_withdrawalRequest (epoch := epoch) delay ok)
      withdrawals).trans
      (PotentialRiseOn.foldlM_zero
        (fun _ _ _ ok => potentialRise_consolidationRequest (epoch := epoch) caps delay ok)
        consolidations)
  simpa using whole

/-- The operations run the slashings, the attestations, then the steps that bring deposits. -/
theorem potentialRise_operations
    -- An epoch, the states before and after the operations, a block body and the parent slot.
    {epoch : Nat} {input last : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawal delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The operations of the body take `input` to `last`.
    (computed : processOperations config checks input body parentSlot = .ok last) :
    -- The proposer slashings take `input` to a state `proposersDone`.
    ∃ proposersDone slashingsDone attested,
      body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks) input =
        .ok proposersDone ∧
      -- The attester slashings then give `slashingsDone`.
      body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks)
        proposersDone = .ok slashingsDone ∧
      -- The attestations then give `attested`.
      body.attestations.data.toList.foldlM (processAttestation config checks · parentSlot ·)
        slashingsDone = .ok attested ∧
      -- The slashings bring only their share of the new slashed balances.
      PotentialRise epoch 0 input slashingsDone ∧
      -- The rest brings deposits before Heze, and deposit requests from Electra and before Gloas.
      PotentialRise epoch
        ((if before : fork < .hegota then
          ((body.deposits before).data.toList.map (·.data.amount.toNat)).sum else 0) +
        (if gloas : .glamsterdam ≤ fork then 0
        else if electra : .pectra ≤ fork then
          ((body.executionRequests ⟨electra, Nat.lt_of_not_le gloas⟩).deposits.data.toList.map
            (·.amount.toNat)).sum
        else 0)) attested last := by
  have slashings {a proposed b : BeaconState preset fork}
      {attesters : List (AttesterSlashing preset fork)}
      (proposersOk : body.proposerSlashings.data.toList.foldlM
        (processProposerSlashing config checks) a = .ok proposed)
      (attestersOk : attesters.foldlM (processAttesterSlashing config checks) proposed = .ok b) :
      PotentialRise epoch 0 a b :=
    (PotentialRiseOn.foldlM_zero (fun _ _ _ ok => potentialRise_proposerSlashing delay ok)
      proposersOk).trans
      (PotentialRiseOn.foldlM_zero (fun _ _ _ ok => potentialRise_attesterSlashing delay ok)
        attestersOk)
  unfold processOperations at computed
  split at computed
  · rename_i gloas
    obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
    rw [run.result_eq_changed]
    refine ⟨_, _, _, run.proposerSlashedOk, run.attesterSlashedOk, run.attestedOk,
      slashings run.proposerSlashedOk run.attesterSlashedOk, ?_⟩
    have whole := (PotentialRiseOn.foldlM_zero
      (fun _ _ _ ok => potentialRise_voluntaryExit (epoch := epoch) delay ok) run.exitedOk).trans
        (PotentialRiseOn.foldlM_zero
          (fun _ _ _ ok => potentialRise_blsChange (epoch := epoch) delay ok) run.changedOk)
    exact whole.mono (Nat.zero_le _)
  rename_i gloas
  simp only [bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, _, _, _, _, proposersOk, _, attestersOk, _, attestedOk, _, depositedOk, exited,
    exitsOk, changed, changesOk, requestsOk⟩ := computed
  refine ⟨_, _, _, proposersOk, attestersOk, attestedOk, slashings proposersOk attestersOk, ?_⟩
  have deposits := PotentialRiseOn.foldlM
    (amount := fun deposit : Deposit => deposit.data.amount.toNat)
    (fun _ _ _ ok => potentialRise_deposit (epoch := epoch) delay ok) depositedOk
  have exits := PotentialRiseOn.foldlM_zero
    (fun _ _ _ ok => potentialRise_voluntaryExit (epoch := epoch) delay ok) exitsOk
  -- From Capella the changes of credentials run, and from Electra the requests.
  have changes := potentialRise_blsToExecutionChanges (epoch := epoch) delay changesOk
  have requested : PotentialRise epoch (if electra : .pectra ≤ fork then
      ((body.executionRequests ⟨electra, Nat.lt_of_not_le gloas⟩).deposits.data.toList.map
        (·.amount.toNat)).sum else 0) changed last := by
    split at requestsOk
    · rename_i electra
      simp only [electra, ↓reduceDIte]
      exact potentialRise_executionRequests caps delay requestsOk
    · rename_i electra
      simp only [electra, ↓reduceDIte]
      simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      exact requestsOk ▸ PotentialRiseOn.refl epoch _
  have whole := deposits.trans <| exits.trans <| changes.trans requested
  have early : fork < .hegota := Nat.lt_trans (Nat.lt_of_not_le gloas) (by decide)
  simp only [early, gloas, ↓reduceDIte]
  simpa using whole

/-- A block raises the supply potential at its epoch by at most what flows in. -/
theorem processBlock_supplyPotential_le {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    -- Each validator has a balance.
    (matched : BalancesMatch state)
    -- Each effective balance is at most the cap of its validator.
    -- The caps of the preset are in order.
    (capped : EffectiveBalancesCapped state) (caps : CapOrder preset)
    -- Each slashed validator has an assigned exit, so it cannot switch to compounding credentials.
    (exiting : SlashedExitAssigned state)
    -- The withdrawal delay is positive, so a slashing in the block starts an exit.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The supply potential at the current epoch of `state` rises by at most these amounts.
    supplyPotential after (getCurrentEpoch state).toNat ≤
      -- The amounts of the deposits and the deposit requests of the block flow in.
      supplyPotential state (getCurrentEpoch state).toNat + blockDepositAmount block.body +
        -- A slashing pays at most the whistleblower reward.
        (slashedBalanceSum after - slashedBalanceSum state) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        -- From Altair, the attestations pay at most the rise of the weight of the flags, over 448.
        --
        -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
        --
        -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
        (flagRewardWeight preset (blockPerIncrement preset state) after -
          flagRewardWeight preset (blockPerIncrement preset state) state) / 448 +
        -- The sync aggregate pays at most its own bound.
        syncRewardCap preset state := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  have started := OperationsInput.of_run run.input
  obtain ⟨proposersDone, first, attested, proposersOk, slashingsOk, attestedOk, slashed,
    tail⟩ := potentialRise_operations (epoch := (getCurrentEpoch state).toNat) caps withdrawable
      run.operatedOk
  have head := potentialRise_operationsInput (epoch := (getCurrentEpoch state).toNat) caps
    withdrawable started
  -- The attestations raise the potential by at most what they raise the balances.
  obtain ⟨validators, slashings, pending, up⟩ :=
    attestations_potential attestedOk (getCurrentEpoch state).toNat
  have supplied := attestations_supply_le computed started proposersOk slashingsOk attestedOk
  have votes : PotentialRise (getCurrentEpoch state).toNat
      ((flagRewardWeight preset (blockPerIncrement preset state) run.result -
        flagRewardWeight preset (blockPerIncrement preset state) state) / 448) first attested := by
    refine PotentialRiseOn.of_le slashings fun shape => ⟨shape.of_frame ?_ validators, ?_⟩
    · exact Frame.foldlM (fun _ _ _ ok => frame_processAttestation ok) attestedOk
    · have samePending : pendingDepositSum attested = pendingDepositSum first := by
        unfold pendingDepositSum
        rw [pending]
      omega
  -- From Altair to Heze the sync aggregate pays at most its bound, read before the block.
  have sync : PotentialRise (getCurrentEpoch state).toNat (syncRewardCap preset state)
      run.operated run.result := by
    have start := syncStart_same computed run.syncAggregate_ok
    by_cases altair : .altair ≤ fork ∧ fork < .pq
    · have synced := run.syncedOk altair
      have same : syncRewardCap preset run.operated = syncRewardCap preset state := by
        unfold syncRewardCap
        rw [start]
      rw [← same]
      exact potentialRise_syncAggregate synced
    -- Before Altair and from PQ no sync aggregate runs, so the result is the operated state.
    · rw [show run.result = run.operated from run.syncedBefore altair]
      exact (PotentialRiseOn.refl _ _).mono (Nat.zero_le _)
  have whole := head.trans (slashed.trans (votes.trans (tail.trans sync)))
  obtain ⟨-, -, bound⟩ := whole ⟨matched, capped, exiting, rfl⟩
  -- The deposits of the parent payload and those of the block make the deposits of the block.
  have deposits : (if gloas : .glamsterdam ≤ fork then
      ((block.body.parentExecutionRequests gloas).deposits.data.toList.map
        (·.amount.toNat)).sum else 0) +
      ((if before : fork < .hegota then
        ((block.body.deposits before).data.toList.map (·.data.amount.toNat)).sum else 0) +
      (if gloas : .glamsterdam ≤ fork then 0
      else if electra : .pectra ≤ fork then
        ((block.body.executionRequests ⟨electra, Nat.lt_of_not_le gloas⟩).deposits.data.toList.map
          (·.amount.toNat)).sum
      else 0)) = blockDepositAmount block.body := by
    unfold blockDepositAmount
    by_cases gloas : .glamsterdam ≤ fork
    · simp only [gloas, ↓reduceDIte]
      omega
    · simp only [gloas, ↓reduceDIte]
      omega
  omega

end EthLib.Consensus
