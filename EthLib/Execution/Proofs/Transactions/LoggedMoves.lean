module

public import EthLib.Execution.Proofs.Evm.Call.Codes
public import EthLib.Execution.Proofs.Evm.Call.LoggedMoves
public import EthLib.Execution.Proofs.Transactions.Failed
public import EthLib.Execution.Proofs.Transactions.FirstFrameRel
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Transactions.Supply

/-!
# Proofs: the transfer logs of a transaction and its fees give the change of every balance

From Glamsterdam, a message or SELFDESTRUCT that moves a positive amount elsewhere logs it.

[EIP-7708][e7708] specifies these logs, and [leaves out the fees][fees].

So the logs, the fee of the sender and the priority fee give the change of every balance.

That needs a system address with nonce 0 and no code, where the transaction started no creation.

It also needs a gas limit that covers the least gas.

[e7708]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#specification
[fees]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7708.md#rationale
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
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

/-- The write of valid pending code hashes keeps every balance and every settled account. -/
private theorem writePendingCode_balance_settled {tx : State.TransactionState}
    -- From Hegotá, the pending code hashes are valid.
    (valid : .hegota ≤ fork → PendingCodesValid tx)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty) :
    -- Every balance stays.
    (∀ address, (tx.writePendingCode fork).balanceOf address = tx.balanceOf address) ∧
      -- Every settled account stays settled.
      SettledLe fork tx (tx.writePendingCode fork) := by
  by_cases hfork : fork < .hegota
  · rw [State.TransactionState.writePendingCode_of_lt _ hfork]
    exact ⟨fun _ => rfl, .refl _⟩
  have hf := Nat.le_of_not_lt hfork
  refine State.TransactionState.writePendingCode_induction
    (P := fun t => (∀ address, t.balanceOf address = tx.balanceOf address) ∧ SettledLe fork tx t)
    fork ⟨fun _ => rfl, .refl _⟩ (fun t other codeHash hp ⟨kept, settled⟩ => ⟨fun address => ?_,
      settled.trans (settledLe_adoptCode t other codeHash fun _ =>
        .inr ((valid hf).ne_empty (nonempty hf) hp))⟩) fun _ h => h
  rw [← kept address]
  unfold balanceOf State.TransactionState.getAccount
  by_cases same : address = other
  · subst same
    rw [State.TransactionState.getAccountOptional_adoptCode_self]
    cases t.getAccountOptional address <;> rfl
  · rw [State.TransactionState.getAccountOptional_adoptCode_of_ne t codeHash same]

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
    -- The message is of no frame transaction.
    (plain : message.txEnv.frame = none)
    -- The message starts with no log.
    (empty : substate.logs = #[])
    -- From Hegotá, the state has no pending code hash.
    (pending : .hegota ≤ fork → state.pendingCode = ∅)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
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
  have plain₁ : first.message.txEnv.frame = none := by
    rw [txEnv_prepareFirstFrame prepared]
    exact plain
  -- The pending code hashes of the first frame are valid: there are none.
  have vfirst : .hegota ≤ fork → PendingCodesValid first.state := fun hf =>
    pendingCodesValid_of_pendingCode_eq_empty
      ((pendingCode_prepareFirstFrame prepared).trans (pending hf))
  -- A frame that succeeds writes its pending code hashes; balances and settled accounts stay.
  have write : ∀ (evm : Evm fork Meter), (.hegota ≤ fork → PendingCodesValid evm.state) →
      ¬Settled fork (if evm.error.isSome then evm.state else evm.state.writePendingCode fork)
        SYSTEM_ADDRESS →
      ¬Settled fork evm.state SYSTEM_ADDRESS ∧
        (if evm.error.isSome then evm.state else evm.state.writePendingCode fork).balanceOf
          address = evm.state.balanceOf address := by
    intro evm valid unsettled
    obtain ⟨kept, settled⟩ := writePendingCode_balance_settled valid nonempty
    split at unsettled
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ‹_›)]
      exact ⟨unsettled, rfl⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ‹_›)]
      exact ⟨fun h => unsettled (settled _ h), kept address⟩
  rw [← balanceOf_prepareFirstFrame prepared address]
  rcases ran with ⟨create, evm, _, ran, rfl⟩ | ⟨to, called, evm, _, ran, rfl⟩
  · rw [state_ofFrame] at system ⊢
    obtain ⟨system, kept⟩ :=
      write evm (fun hf => pendingCodesValid_processCreateMessage ran (vfirst hf)) system
    rw [logs_ofFrame, kept]
    refine processCreateMessage_balanceOf_add_loggedFrom hfork ?_ plain₁ noLogs ran system address
    rw [prepareFirstFrame_create_nonce create prepared]
    decide
  · rw [state_ofFrame] at system ⊢
    obtain ⟨system, kept⟩ :=
      write evm (fun hf => pendingCodesValid_processMessage ran (vfirst hf)) system
    rw [logs_ofFrame, kept]
    exact processMessage_balanceOf_add_loggedFrom hfork
      (hosts_prepareFirstFrame (target to called ▸ called) prepared) plain₁ noLogs ran system
      address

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
    (uncreated : SYSTEM_ADDRESS ∉ out.state.createdAccounts)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty) (address : Address) :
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
  -- The message already ends with nonce 0 and no code at the system address.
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
    processMessageCall_balanceOf_add_loggedFrom hfork ran recipient
      (by show message.txEnv.frame = none; rw [txEnv_transactionMessage sent]) rfl
      (fun _ => (pendingCode_buyGas purchased).trans rfl) nonempty unsettled address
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
