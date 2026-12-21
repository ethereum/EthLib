module

public import EthLib.Execution.Proofs.Evm.Call.Rebuild
public import EthLib.Execution.Proofs.Transactions.Settlement

/-!
# Proofs: gas payments keep the property used to rebuild a block state

The fee phases keep the rebuild property and every existing nonce or code.

The nonce and gas updates follow [Yellow Paper §6.2][execution].

The fee split from London follows [EIP-1559, Specification][fees].

This covers the fee phases, not the message or the account deletions of a whole transaction.

[fees]: https://eips.ethereum.org/EIPS/eip-1559#specification
[execution]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex#L865
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State

variable {fork : Fork}

private theorem creditEther_rebuildState {block : BlockState} {state state' : TransactionState}
    {address : Address} {amount : Nat} (valid : RebuildState fork block state)
    (h : creditEther fork state address amount = .ok state') :
    RebuildState fork block state' ∧ KeepsNonceOrCode state state' := by
  exact valid.createEther (creditEther_eq_ok h).2

/-- Buying gas keeps the rebuild property and leaves the sender with a nonce. -/
theorem buyGas_rebuildState {block : BlockState} {state state' : TransactionState}
    {env : BlockEnvironment fork} {sender : Address} {tx : Transaction}
    (valid : RebuildState fork block state)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : (state.getAccount sender).nonce ≠ MAX_NONCE)
    -- The sender buys the gas, which gives the state `state'`.
    (h : buyGas env state sender tx = .ok state') :
    RebuildState fork block state' ∧ KeepsNonceOrCode state state' ∧
      -- The sender keeps a nonce even when it spends its whole balance on gas.
      1 ≤ (state'.getAccount sender).nonce := by
  have raised := (buyGas_sender rfl h).2.2
  unfold buyGas at h
  rw [paidBaseFee_empty] at h
  obtain ⟨bumped, nonce, debit⟩ := bind_ok_iff.mp h
  -- Buying gas raises the nonce of the sender before debiting its balance.
  obtain ⟨bumpedValid, bumpedKeeps, -⟩ := valid.incrementNonce guard nonce
  obtain ⟨account, computed, after⟩ := TransactionState.modifyState_eq_ok_iff.mp debit
  have set : bumped.setAccountBalance fork sender account.balance = .ok state' := by
    apply TransactionState.modifyState_eq_ok_iff.mpr
    refine ⟨account, ?_, after⟩
    split at computed
    · cases computed
      rfl
    · cases computed
  obtain ⟨afterValid, afterKeeps⟩ := bumpedValid.setAccountBalance set
  exact ⟨afterValid, bumpedKeeps.trans afterKeeps, by
    rw [raised]
    exact UInt64.pos_iff_ne_zero.mpr (nonce_add_one_ne_zero guard)⟩

/-- From Paris, refunding the sender and paying the beneficiary keep the rebuild property. -/
theorem settleGas_rebuildState (paris : .paris ≤ fork) {block : BlockState}
    {state state' : TransactionState} {env : BlockEnvironment fork} {sender : Address}
    {tx : Transaction} {gasLeft refundCounter used : Nat}
    (valid : RebuildState fork block state)
    (h : settleGas env state sender tx gasLeft refundCounter = .ok (state', used)) :
    RebuildState fork block state' ∧ KeepsNonceOrCode state state' := by
  obtain ⟨refunded, refund, pay, rfl⟩ := settleGas_eq_ok_iff.mp h
  -- From Paris, settlement only credits the refund and the priority fee of the beneficiary.
  rw [payBeneficiary_of_paris paris] at pay
  obtain ⟨refundedValid, refundedKeeps⟩ := creditEther_rebuildState valid refund
  obtain ⟨paidValid, paidKeeps⟩ := creditEther_rebuildState refundedValid pay
  exact ⟨paidValid, refundedKeeps.trans paidKeeps⟩

end EthLib.Execution.Transactions
