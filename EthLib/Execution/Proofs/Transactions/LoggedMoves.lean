module

public import EthLib.Execution.Proofs.Evm.Call.LoggedMoves
public import EthLib.Execution.Proofs.Transactions.Failed
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Transactions.Observe
public import EthLib.Execution.Proofs.Transactions.Supply

/-!
# Proofs: the transfer logs and balance changes of a transaction

From Glamsterdam, the transfer logs list the moves that take effect, in order.

[EIP-7708][e7708] specifies these logs, and [leaves out the fees][fees].

The logs, the fee of the sender and the priority fee give the change of every balance.

Both results need the system address to end with nonce 0 and no code, with no creation there.

The balance result also needs a gas limit that covers the least gas.

[e7708]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7708.md#specification
[fees]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-7708.md#rationale
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open State (BlockState TransactionState)
open State.TransactionState (balanceOf)

variable {fork : Fork} {tx : Transaction}

/-! ## The message -/

/-- The output of a transaction holds the logs that its message passes on. -/
theorem logs_ofFrame {Meter : Type} [GasMeter Meter] (evm : Evm fork Meter) (refund : Nat)
    (touched : Std.ExtTreeSet Address) :
    (CallOutput.ofFrame evm refund touched).logs = passedLogs evm := by
  unfold CallOutput.ofFrame passedLogs
  dsimp only
  split <;> rfl

/-- From Glamsterdam, the transfer logs of a transaction's message give every balance change.

The message must start with no log, and a message with a target must run at that target.

The system address must end with nonce 0 and no code. -/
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
    -- The system address ends with nonce 0 and no code.
    (system : ¬Settled fork output.state SYSTEM_ADDRESS) (address : Address) :
    -- The balance after plus what the logs say left is the balance before plus what reached it.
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

/-- Gas settlement and deletions keep the nonce and code of the system address. -/
private theorem not_settled_of_final
    -- The fork is Glamsterdam or later.
    (hfork : .glamsterdam ≤ fork)
    -- The message of the transaction, its states and the gas used.
    {env : BlockEnvironment fork} {message : Message fork} {sender target : Address}
    {bought settled final : TransactionState} {output : CallOutput} {used : Nat}
    -- The message returns its output under the state gas meter.
    (ran : processMessageCall (Meter := StateGasMeter) env.chainId.toNat message bought
      (startSubstate fork env.coinbase sender target tx) tx.authorizations
      (paidWrites sender target tx) = .ok output)
    -- The sender and the beneficiary settle the gas.
    (paid : settleGas env output.state sender tx (output.gasLeft + output.reservoir)
      output.refund = .ok (settled, used))
    -- The transaction clears the accounts it marked for deletion.
    (deleted : deleteAccounts fork settled output = .ok final)
    -- The system address ends with nonce 0.
    (nonce : (final.getAccount SYSTEM_ADDRESS).nonce = 0)
    -- It ends with no code.
    (code : (final.getAccount SYSTEM_ADDRESS).codeHash = State.EMPTY_CODE_HASH)
    -- The transaction started no creation there, even one that reverted.
    (uncreated : SYSTEM_ADDRESS ∉ final.createdAccounts) :
    -- The system address already had nonce 0 and no code at the end of the message.
    ¬Settled fork output.state SYSTEM_ADDRESS := by
  intro held
  -- Deletions change only accounts that the transaction created.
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
        -- At the beneficiary of the block, add the priority fee.
        (if env.coinbase = address then priorityFeeOf (baseFeeOf env) out.gasUsed tx else 0) := by
  rw [processTransaction_of_glamsterdam hfork] at h
  obtain ⟨target, bought, message, output, settled, used, final, targeted, purchased, sent, ran,
    paid, deleted, rfl⟩ := runTransaction_eq_ok_iff.mp h
  dsimp only at nonce code uncreated ⊢
  have unsettled := not_settled_of_final hfork ran paid deleted nonce code uncreated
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

/-! ## The moves of the transaction -/

/-- The first frame passes on the observed moves if it succeeds, and none if it fails. -/
private theorem messageCall_loggedMoves
    -- The fork uses transfer logs.
    (hfork : .glamsterdam ≤ fork)
    -- The inputs of the first frame and the observed result.
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {r : CallOutput × MoveTrace}
    -- The first frame runs under an observer that starts with the outer transfer.
    (h : processMessageCallWith (Meter := StateGasMeter) (M := StateT MoveTrace (Except EvmError))
      (fun event => modify (MoveTrace.record event)) chainId message state substate auths paid
      (fun _ => pure ()) { moves := messageMoves message, saved := [] } = .ok r)
    -- A call runs at its recipient.
    (target : ∀ to, message.target = some to → to = message.currentTarget)
    -- There are no earlier logs.
    (empty : substate.logs = #[])
    -- The system address ends with nonce 0 and no code.
    (system : ¬Settled fork r.1.state SYSTEM_ADDRESS) :
    -- The logs give the observed moves, or none if the frame failed.
    r.1.logs.toList.filterMap loggedMove? = if r.1.error.isSome then [] else r.2.moves := by
  rw [processMessageCallWith] at h
  revert h
  rcases hp : prepareFirstFrame (Meter := StateGasMeter) chainId message state substate auths paid
    with ⟨e, read⟩ | first <;> intro h
  -- Failure before the first frame commits no transfer.
  · by_cases aborts : e.aborts <;> simp only [aborts, ↓reduceIte] at h <;> cases h
    rfl
  obtain ⟨_, ha, h⟩ := stateT_bind_eq_ok h
  cases ha
  -- Preparing the code, gas and warm addresses preserves the transfer and the empty logs.
  obtain ⟨⟨_, _, _, fields⟩, ⟨_, same⟩, -⟩ := prepareFirstFrame_fields hp
  have entry : messageMoves first.message = messageMoves message := by rw [fields]; rfl
  have fresh : first.substate.logs = #[] := by rw [same]; exact empty
  rw [← entry] at h
  cases ht : message.target <;> simp only [ht] at h
  all_goals
    obtain ⟨⟨⟨evm, held⟩, trace⟩, ran, rest⟩ := stateT_bind_eq_ok h
    cases rest
    dsimp only at system ⊢
    rw [state_ofFrame] at system
    rw [logs_ofFrame, error_ofFrame]
  · refine processCreateMessageWith_loggedMoves hfork ?_ fresh ran system
    rw [prepareFirstFrame_create_nonce ht hp]
    decide
  · exact processMessageWith_loggedMoves hfork (hosts_prepareFirstFrame (target _ ht ▸ ht) hp)
      fresh ran system

/-- Run a transaction and record its value transfers from Glamsterdam, without reading logs.

The trace keeps the moves of an outer message that fails. -/
def observeTransactionMoves (env : BlockEnvironment fork) (block : BlockState)
    (included : Included) (tx : Transaction) :
    Except EvmError (TransactionOutput × MoveTrace) := do
  -- The outer message has no caller step, so start with its value and its recipient.
  --
  -- For a creation, use the sender's nonce before it buys gas.
  let target ← messageTarget included.sender
    ((TransactionState.ofBlock block).getAccount included.sender).nonce.toNat tx
  let start : MoveTrace := { moves := valueMove included.sender target tx.value, saved := [] }
  (processTransactionWith (M := StateT MoveTrace (Except EvmError))
    (fun event => modify (MoveTrace.record event)) env block included tx).run start

/-- From Glamsterdam, the transfer logs list the observed moves in order, or none on failure.

The system address must end with nonce 0 and no code, and no creation may have started there.
-/
theorem processTransaction_loggedMoves
    -- The fork uses transfer logs.
    (hfork : .glamsterdam ≤ fork)
    -- The environment, the block state, the inclusion record and the output.
    {env : BlockEnvironment fork} {block : BlockState} {included : Included}
    {out : TransactionOutput}
    -- The transaction runs under the gas meter of its fork.
    (h : processTransaction env block included tx = .ok out) :
    -- Observing the moves gives the same output and a trace.
    ∃ trace, observeTransactionMoves env block included tx = .ok (out, trace) ∧
      -- The system address ends with nonce 0.
      ((out.state.getAccount SYSTEM_ADDRESS).nonce = 0 →
       -- It ends with no code.
       (out.state.getAccount SYSTEM_ADDRESS).codeHash = State.EMPTY_CODE_HASH →
       -- No creation started there, even one that reverted.
       SYSTEM_ADDRESS ∉ out.state.createdAccounts →
       -- The output records every move in the trace unless the outer message failed.
       out.logs.toList.filterMap loggedMove? = if out.error.isSome then [] else trace.moves) := by
  rw [processTransaction_of_glamsterdam hfork] at h
  obtain ⟨target, bought, message, output, settled, used, final, targeted, purchased, sent, ran,
    paid, deleted, rfl⟩ := runTransaction_eq_ok_iff.mp h
  have recipient := recipient_of_transactionMessage targeted sent
  let start : MoveTrace := { moves := valueMove included.sender target tx.value, saved := [] }
  -- Erasing the observer leaves the same message output.
  have observed := ran
  rw [← processMessageCallWith_modify MoveTrace.record (fun _ t => t) _ _ _ _ _ _ start]
    at observed
  obtain ⟨⟨observedOut, trace⟩, recorded, same⟩ := map_ok_iff.mp observed
  dsimp only at same
  subst observedOut
  refine ⟨trace, ?_, fun nonce code uncreated => ?_⟩
  -- Settlement and deletions leave the observer as the message did.
  · simp only [observeTransactionMoves, targeted, bind, Except.bind, StateT.run,
      processTransactionWith, withForkMeter, GE.ge, hfork, ↓reduceIte, runTransactionWith,
      purchased, sent, StateT.bind, liftExcept, Except.mapError, pure, StateT.pure, Except.pure]
    erw [recorded]
    simp only [paid, deleted, StateT.pure, pure, Except.pure]
  · have system := not_settled_of_final hfork ran paid deleted nonce code uncreated
    cases transactionMessage_eq.symm.trans sent
    exact messageCall_loggedMoves hfork recorded recipient rfl system

end EthLib.Execution.Transactions
