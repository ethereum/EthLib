module

public import EthLib.Consensus.Proofs.DepositContract.Deposit
public import EthLib.Execution.Proofs.Blocks.Requests

/-!
# Proofs: the log of the deposit contract

The execution layer reads the log of a deposit that succeeds as the request of its arguments.
-/

@[expose] public section

namespace EthLib.Engine

open Base Consensus

/-- The log of a deposit that succeeds gives the request of its arguments, amount and index. -/
theorem depositRequestOfEvent_of_deposit_eq_ok {contract next : DepositContract}
    {call : DepositCall} {event : DepositEvent}
    -- The deposit succeeds, with the event `event`.
    (deposited : contract.deposit call = .ok (next, event)) :
    -- The log of the event, in the layout of the Solidity ABI, reads as a deposit request.
    Execution.Blocks.depositRequestOfEvent ⟨(Execution.Blocks.depositEvent event.pubkey
        event.withdrawalCredentials event.amount event.signature event.index).toArray⟩ =
      -- It holds the arguments of the call, the amount in Gwei, and the count before the deposit.
      .ok ⟨(call.pubkey ++ call.withdrawalCredentials ++
        (ByteOrder.toLE 8 (call.value / GWEI_TO_WEI)).toList ++ call.signature ++
        (ByteOrder.toLE 8 contract.depositCount).toList).toArray⟩ := by
  obtain ⟨data, pubkey, credentials, signature, value, -, -, -, -, rfl⟩ :=
    DepositContract.exists_of_deposit_eq_ok deposited
  have amount : call.value / GWEI_TO_WEI = data.amount.toNat := by
    rw [value]; exact Nat.mul_div_cancel _ (by decide)
  rw [Execution.Blocks.depositRequestOfEvent_depositEvent, pubkey, credentials, signature, amount]

end EthLib.Engine
