module

public import EthLib.Consensus.Proofs.Transition.BuilderDepositSum
public import EthLib.Consensus.Proofs.Transition.BuilderWithdrawalSum
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
public import EthLib.Consensus.Proofs.Transition.WithdrawalRun
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock

/-!
# Proofs: the supply bound for a Gloas block

[EIP-7732] charges withdrawals after the parent requests and before the new bid.

A reservation stays in the builder balance until the withdrawal step charges it.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#state-transition
-/

namespace EthLib.Consensus

open Base

/-- A Gloas block keeps the supply bound with its newly charged withdrawals added back. -/
public theorem applySignedBlock_supply_add_chargedWithdrawals_le
    -- The engine, the signed block and the two states of a Gloas block step.
    {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}
    {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
    -- The fork supports builder payments.
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    -- The builders cover their debts before the step.
    (covered : BuilderDebtCovered state gloas)
    -- The validators fit below the builder flag after the step.
    (validatorsFit : after.validators.data.size ≤ 2 ^ 40)
    -- The builders also fit below the flag.
    (buildersFit : (after.builders gloas).data.size ≤ 2 ^ 40)
    -- No upgrade is due.
    (due : upgradeDue config { fork, state } = false)
    -- The signed block succeeds with its state root checked.
    (computed : applySignedBlock config checks engine state signed true = .ok after) :
    -- Add back the amounts charged to either registry in this block.
    balanceSum after + pendingDepositSum after + builderBalanceSum after gloas +
        ((Step.block engine signed due computed).chargedWithdrawals.map (·.amount.toNat)).sum ≤
      -- Count the balances and pending deposits before the step.
      balanceSum state + pendingDepositSum state + builderBalanceSum state gloas +
        -- The block brings validator deposits and builder deposit requests.
        blockDepositAmount signed.message.body + builderDepositAmount signed.message.body +
        -- Slashings can pay whistleblower rewards.
        (slashedBalanceSum after - slashedBalanceSum state) /
          (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat +
        -- Attestations pay a share of the newly recorded weight.
        (flagRewardWeight preset (blockPerIncrement preset state) after -
          flagRewardWeight preset (blockPerIncrement preset state) state) / 448 +
        -- The last term bounds the sync rewards.
        syncRewardCap preset state := by
  obtain ⟨applied, rfl⟩ := applySignedBlock_steps computed
  have ok := applied.processedOk
  obtain ⟨parented, headed, withdrawn, _, _, _, _, parentOk, headerOk, withdrawnOk, bidOk,
    voted, operated, synced, grows, size⟩ := processBlock_gloas_steps gloas ok
  have bound := processBlock_supply_add_validator_debit_le ok parentOk headerOk withdrawnOk
  have deposits := builderBalanceSum_processParentExecutionPayload_le parentOk
  -- The header and the steps after withdrawals leave builder balances alone.
  have header : builderBalanceSum headed gloas = builderBalanceSum parented gloas := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headerOk
    rfl
  have tail : builderBalanceSum applied.processed gloas = builderBalanceSum withdrawn gloas := by
    unfold builderBalanceSum
    rw [synced.builders, processOperations_builders gloas operated, voted.builders,
      processExecutionPayloadBid_builders gloas bidOk]
  have full := isParentBlockFull_iff_of_processBlock ok parentOk headerOk
  simp only [Step.chargedWithdrawals, show .shapella ≤ fork from Nat.le_trans (by decide) gloas,
    gloas, ↓reduceDIte, ← full, ApplySignedBlockRun.result]
  by_cases parentFull : isParentBlockFull headed gloas = true
  · -- The recorded list is the one just deducted from the two registries.
    obtain ⟨expected, found, charged, -⟩ := processWithdrawals_recorded gloas parentFull withdrawnOk
    have settled := (covered.headed parentOk headerOk).1
    have paid := settled.balanceSum_add_builderBalanceSum_applyExpectedWithdrawals
      (Nat.le_trans grows validatorsFit) (by rw [size]; exact buildersFit) found charged
    obtain ⟨_, _, _, _, parentOk', headerOk', withdrawnOk', -, -, recorded⟩ :=
      payloadExpectedWithdrawals_processBlock gloas ok
    cases parentOk'.symm.trans parentOk
    cases headerOk'.symm.trans headerOk
    obtain ⟨_, found', -, listed⟩ := processWithdrawals_recorded gloas parentFull withdrawnOk'
    cases found'.symm.trans found
    rw [ite_eq_left parentFull, recorded, listed]
    omega
  · -- An empty parent keeps the record without charging it again.
    obtain (⟨-, same⟩ | ⟨full, -⟩) := (processWithdrawals_eq_ok_iff_of_le gloas).mp withdrawnOk
    · rw [ite_eq_right parentFull, List.map_nil, List.sum_nil]
      rw [same] at bound tail
      omega
    exact absurd full parentFull

end EthLib.Consensus
