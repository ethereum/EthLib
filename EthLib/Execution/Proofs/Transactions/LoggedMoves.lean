module

public import EthLib.Execution.Proofs.Evm.Call.LoggedMoves
public import EthLib.Execution.Proofs.Transactions.Failed
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Transactions.Supply

/-!
# Proofs: the transfer logs of a transaction and its fees give the change of every balance

From Glamsterdam, a message or SELFDESTRUCT that moves ether to another account logs the move.

[EIP-7708][e7708] specifies these logs, and [leaves out the fees][fees].

So the logs, the fee of the sender and the priority fee give the change of every balance.

That needs a system address with no nonce and no code, where the transaction started no creation.

[e7708]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#specification
[fees]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#rationale
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open State.TransactionState (balanceOf balanceOf_eq_of_getAccountOptional)

variable {fork : Fork} {tx : Transaction}

/-! ## The steps around the message -/

/-- Buying the gas takes the price of the gas limit and the blob fee from the sender only. -/
theorem balanceOf_buyGas {env : BlockEnvironment fork} {state bought : State.TransactionState}
    {sender : Address}
    -- The purchase gives the state `bought`.
    (h : buyGas env state sender tx = .ok bought) (address : Address) :
    -- The balance after plus what the address paid is the balance before.
    bought.balanceOf address +
        (if sender = address then tx.gas.toNat * effectiveGasPrice (baseFeeOf env) tx +
          calculateTotalBlobGas tx * blobGasPriceOf env else 0) =
      state.balanceOf address := by
  split
  · subst sender
    obtain ⟨funds, paid, -⟩ := buyGas_sender rfl h
    unfold balanceOf
    omega
  · exact balanceOf_eq_of_getAccountOptional
      (sameOutside_buyGas h address (by simpa using Ne.symm ‹_›)).1

/-- From Glamsterdam, the deletions at the end of a transaction keep every balance.

An account to delete keeps its balance, by EIP-8246, and a touched account that goes is empty. -/
theorem balanceOf_deleteAccounts
    -- The fork is Glamsterdam or later, where EIP-8246 applies.
    (hfork : .glamsterdam ≤ fork)
    {state final : State.TransactionState} {output : CallOutput}
    -- The deletions give the state `final`.
    (h : deleteAccounts fork state output = .ok final) (address : Address) :
    -- Any address holds the same balance before and after.
    final.balanceOf address = state.balanceOf address := by
  have read := getAccountOptional_deleteAccounts h address
  simp only [ge_iff_le, hfork, true_and] at read
  have after : final.getAccount address =
      (final.getAccountOptional address).getD State.EMPTY_ACCOUNT := rfl
  split at read
  · unfold balanceOf
    split at read
    · rw [after, read]
      rfl
    · rename_i spent
      rw [after, read, Decidable.not_not.mp spent]
      rfl
  · split at read
    · rename_i gone
      unfold balanceOf
      rw [after, read, State.TransactionState.eq_empty_of_accountExistsAndIsEmpty gone.2.2]
      rfl
    · exact balanceOf_eq_of_getAccountOptional read

/-! ## The message -/

/-- The output of a transaction holds the logs that its message passes on. -/
private theorem logs_ofFrame {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) (refund : Nat)
    (touched : Std.ExtTreeSet Address) :
    (CallOutput.ofFrame evm refund touched).logs = passedLogs evm := by
  unfold CallOutput.ofFrame passedLogs
  dsimp only
  split <;> rfl

/-- From Glamsterdam, the transfer logs of a transaction's message give every balance change.

The message must start with no log, and a message with a target must run at that target.

The system address must end with no nonce and no code. -/
theorem processMessageCall_balanceOf_add_loggedFrom {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter]
    -- The fork is Glamsterdam or later, where EIP-7708 applies.
    (hfork : .glamsterdam ≤ fork)
    -- Take the chain, the message and what it starts from, and the output of the call.
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {output : CallOutput}
    -- The message call succeeds with `output`, whose message may have failed.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- A message with a target runs at that target.
    (target : ∀ to, message.target = some to → to = message.currentTarget)
    -- The message starts with no log.
    (empty : substate.logs = #[])
    -- The system address ends with no nonce and no code.
    (system : ¬Settled fork output.state SYSTEM_ADDRESS) (address : Address) :
    -- The balance after plus what the logs say left is the balance before plus what they say came.
    output.state.balanceOf address + loggedFrom address output.logs.toList =
      state.balanceOf address + loggedTo address output.logs.toList := by
  rcases processMessageCall_ok_cases h with ⟨_, _, _, _, rfl⟩ | ⟨first, prepared, ran⟩
  -- A halt before the first frame changes no balance and passes on no log.
  · rfl
  have noLogs : first.substate.logs = #[] := by
    obtain ⟨-, ⟨_, same⟩, -⟩ := prepareFirstFrame_fields prepared
    rw [same]
    exact empty
  rw [← balanceOf_prepareFirstFrame prepared address]
  rcases ran with ⟨create, evm, _, ran, rfl⟩ | ⟨to, called, evm, _, ran, rfl⟩
  · rw [state_ofFrame] at system ⊢
    rw [logs_ofFrame]
    refine processCreateMessage_balanceOf_add_loggedFrom hfork ?_ noLogs ran system address
    rw [prepareFirstFrame_create_nonce create prepared]
    decide
  · rw [state_ofFrame] at system ⊢
    rw [logs_ofFrame]
    exact processMessage_balanceOf_add_loggedFrom hfork
      (hosts_prepareFirstFrame (target to called ▸ called) prepared) noLogs ran system address

/-! ## The transaction -/

/-- From Glamsterdam, the transfer logs of a transaction and its fees give every balance change.

The system address must end with nonce 0 and no code, and no creation may have started there.

The gas limit must cover the least gas, which the checks of the block require. -/
theorem processTransaction_balanceOf_add_loggedFrom
    -- The fork is Glamsterdam or later, where EIP-7708 applies.
    (hfork : .glamsterdam ≤ fork)
    -- Take the block, what the inclusion check gives and the output of the transaction.
    {env : BlockEnvironment fork} {block : State.BlockState} {included : Included}
    {out : TransactionOutput}
    -- The gas limit covers the least gas of the transaction, as the checks of the block require.
    (hMin : minimumGas fork included.sender tx ≤ tx.gas.toNat)
    -- The transaction runs to `out`.
    (h : processTransaction env block included tx = .ok out)
    -- After it, the nonce of the system address is 0: the proof follows each address with a nonce.
    (nonce : (out.state.getAccount SYSTEM_ADDRESS).nonce = 0)
    -- After it, the system address has no code.
    (code : (out.state.getAccount SYSTEM_ADDRESS).codeHash = State.EMPTY_CODE_HASH)
    -- No creation at the system address passed its preparation, not even one that then reverted.
    (uncreated : SYSTEM_ADDRESS ∉ out.state.createdAccounts) (address : Address) :
    -- Take the balance after the transaction, and add what the logs say left the address.
    out.state.balanceOf address + loggedFrom address out.logs.toList +
        -- At the sender, add the gas used at the price per gas, and the blob fee.
        (if included.sender = address then out.gasUsed * effectiveGasPrice (baseFeeOf env) tx +
          calculateTotalBlobGas tx * blobGasPriceOf env else 0) =
      -- The sum is the balance before, plus what the logs say reached the address.
      (State.TransactionState.ofBlock block).balanceOf address +
          loggedTo address out.logs.toList +
        -- At the beneficiary of the block, it also counts the priority fee.
        (if env.coinbase = address then priorityFeeOf (baseFeeOf env) out.gasUsed tx else 0) := by
  rw [processTransaction_of_glamsterdam hfork] at h
  obtain ⟨target, bought, message, output, settled, used, final, targeted, purchased, sent, ran,
    paid, deleted, rfl⟩ := runTransaction_eq_ok_iff.mp h
  dsimp only at nonce code uncreated ⊢
  -- The message already ends with no nonce and no code at the system address.
  --
  -- The settlement keeps both, and the deletions change only accounts that the transaction created.
  have unsettled : ¬Settled fork output.state SYSTEM_ADDRESS := by
    intro held
    have kept := (sameOutside_deleteAccounts_of_dencun (Nat.le_trans (by decide) hfork) ran paid
      deleted SYSTEM_ADDRESS
      (by rwa [Std.ExtTreeSet.mem_toList, ← createdAccounts_deleteAccounts deleted])).1
    have same : final.getAccount SYSTEM_ADDRESS = settled.getAccount SYSTEM_ADDRESS := by
      unfold State.TransactionState.getAccount
      rw [kept]
    obtain ⟨-, sameNonce, sameCode, -⟩ := settleGas_accounts paid SYSTEM_ADDRESS
    rw [same, sameNonce] at nonce
    rw [same, sameCode] at code
    exact (held.getAccount (Nat.le_trans (by decide) hfork)).elim (· nonce) (· code)
  -- The purchase of the gas takes ether from the sender, and the message moves it as its logs say.
  have purchase := balanceOf_buyGas purchased address
  have recipient := recipient_of_transactionMessage targeted sent
  have moves :=
    processMessageCall_balanceOf_add_loggedFrom hfork ran recipient rfl unsettled address
  -- The settlement returns the gas left and pays the priority fee, and deletions keep balances.
  have credited := (settleGas_accounts paid address).2.2.2.1
  simp only [settlement, ← settleGas_gasUsed paid] at credited
  have deletion := balanceOf_deleteAccounts hfork deleted address
  -- The gas used and the gas left cost what the sender paid, since it used at most its gas limit.
  have price : (tx.gas.toNat - used) * effectiveGasPrice (baseFeeOf env) tx +
      used * effectiveGasPrice (baseFeeOf env) tx =
        tx.gas.toNat * effectiveGasPrice (baseFeeOf env) tx := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (settleGas_gasUsed paid ▸ gasUsed_le_gas hMin _ _)]
  unfold balanceOf at purchase moves deletion ⊢
  by_cases payer : included.sender = address <;> by_cases payee : env.coinbase = address <;>
    simp only [payer, payee, ↓reduceIte] at purchase credited ⊢ <;> omega

end EthLib.Execution.Transactions
