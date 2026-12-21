module

public import EthLib.Execution.Proofs.Evm.Call.EmptyStorage
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Transactions.Refund
public import EthLib.Execution.Proofs.Transactions.StorageAt

/-!
# Proofs: from Paris, a transaction keeps every empty or absent account free of storage

Its message runs its first code at a settled address.

Every other step writes no storage, or deletes an account together with its storage.

Source: [EIP-7523][eip7523], which allows no empty account from Paris.

[eip7523]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7523.md#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.State.TransactionState (
  emptyAccountsHoldNoStorage_clearAccountPreservingBalance emptyAccountsHoldNoStorage_destroyAccount
  emptyAccountsHoldNoStorage_modifyState emptyAccountsHoldNoStorage_ofBlock_incorporateTxIntoBlock
  emptyAccountsHoldNoStorage_recordAccountRead emptyAccountsHoldNoStorage_setCode
  emptyAccountsHoldNoStorage_withReadsOf)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The steps outside the message -/

/-- From Paris, the purchase of gas keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_buyGas {env : BlockEnvironment fork}
    {state bought : TransactionState} {sender : Address} {tx : Transaction}
    {lifted : LiftedRules} (hfork : .paris ≤ fork) (empty : state.EmptyAccountsHoldNoStorage)
    (h : buyGas env state sender tx lifted = .ok bought) : bought.EmptyAccountsHoldNoStorage := by
  unfold buyGas at h
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  -- The rise of the nonce, then the fee: two changes of the account of the sender.
  exact emptyAccountsHoldNoStorage_modifyState hfork
    (emptyAccountsHoldNoStorage_modifyState hfork empty h1) h2

/-- From Paris, the settlement of gas keeps every empty account free of storage. -/
theorem emptyAccountsHoldNoStorage_settleGas {env : BlockEnvironment fork}
    {state settled : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refundCounter gasUsed : Nat} {lifted : LiftedRules} (hfork : .paris ≤ fork)
    (empty : state.EmptyAccountsHoldNoStorage)
    (h : settleGas env state sender tx gasLeft refundCounter lifted = .ok (settled, gasUsed)) :
    settled.EmptyAccountsHoldNoStorage := by
  -- A credit of ether changes one account.
  have credit : ∀ {s s' : TransactionState} {other : Address} {amount : Nat},
      s.EmptyAccountsHoldNoStorage → creditEther fork s other amount = .ok s' →
        s'.EmptyAccountsHoldNoStorage :=
    fun hs hc => emptyAccountsHoldNoStorage_modifyState hfork hs (creditEther_eq_ok hc).2
  obtain ⟨mid, h1, h2, rfl⟩ := settleGas_eq_ok_iff.mp h
  have hmid := credit empty h1
  rcases payBeneficiary_eq_ok_iff.mp h2 with ⟨-, -, -, rfl⟩ | ⟨-, h2⟩
  · -- No fee: an empty beneficiary may be deleted, with its storage.
    split
    · exact emptyAccountsHoldNoStorage_destroyAccount hmid _
    · exact hmid
  · exact credit hmid h2

/-- From Paris, the deletions at the end of a transaction keep every empty account storage-free. -/
theorem emptyAccountsHoldNoStorage_deleteAccounts {state state' : TransactionState}
    {output : CallOutput} (hfork : .paris ≤ fork) (empty : state.EmptyAccountsHoldNoStorage)
    (h : deleteAccounts fork state output = .ok state') : state'.EmptyAccountsHoldNoStorage :=
  deleteAccounts_invariant TransactionState.EmptyAccountsHoldNoStorage h empty
    (fun _ _ _ _ hs hc => emptyAccountsHoldNoStorage_clearAccountPreservingBalance hfork hs hc)
    (fun _ other _ hs => emptyAccountsHoldNoStorage_destroyAccount hs other)

/-- From Paris, the first frame of a message keeps every empty account free of storage.

Its authorizations write code and a nonce at each authority, so none of them is left empty. -/
theorem emptyAccountsHoldNoStorage_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter} (hfork : .paris ≤ fork)
    (empty : state.EmptyAccountsHoldNoStorage)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    first.state.EmptyAccountsHoldNoStorage :=
  rel_prepareFirstFrame
    (R := fun a b => a.EmptyAccountsHoldNoStorage → b.EmptyAccountsHoldNoStorage)
    (fun _ => id) (fun hab hbc e => hbc (hab e))
    (fun _ a e => emptyAccountsHoldNoStorage_recordAccountRead e a)
    (fun h e => emptyAccountsHoldNoStorage_modifyState hfork e h)
    (fun h e => emptyAccountsHoldNoStorage_setCode hfork e h) h empty

/-! ## The message and the transaction -/

variable [LawfulGasMeter Meter]

/-- From Paris, the message of a transaction keeps every empty account free of storage.

A call must run at its recipient, as the message of a transaction and a system call do. -/
theorem emptyAccountsHoldNoStorage_processMessageCall {chainId : Nat} {message : Message fork}
    -- Take the states, the authorizations, the paid first writes and the output.
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The fork is Paris or later, so no empty account may exist, by EIP-7523.
    (hfork : .paris ≤ fork)
    -- A call runs at its recipient.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    -- No empty or absent account holds a word of storage other than 0 in `state`.
    (empty : state.EmptyAccountsHoldNoStorage)
    -- The message call gives `output`, whether its frame succeeds or fails.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- No empty or absent account holds a word of storage other than 0 in its state.
    output.state.EmptyAccountsHoldNoStorage := by
  rcases processMessageCall_ok_cases h with ⟨_, read, -, -, rfl⟩ | ⟨first, hfirst, hcase⟩
  · -- A halt before the first frame keeps the state, up to its reads.
    exact emptyAccountsHoldNoStorage_withReadsOf empty read
  have hstart := emptyAccountsHoldNoStorage_prepareFirstFrame hfork empty hfirst
  rcases hcase with ⟨hnone, evm, used, hrun, rfl⟩ | ⟨target, htarget, evm, used, hrun, rfl⟩
  · rw [state_ofFrame]
    -- The first frame of a creation starts at an address with nonce 0.
    have guard : (first.state.getAccount first.message.currentTarget).nonce ≠
        State.MAX_NONCE := by
      rw [prepareFirstFrame_create_nonce hnone hfirst]
      decide
    exact emptyAccountsHoldNoStorage_processCreateMessage (ended := ⟨evm, used⟩) hfork hstart
      guard hrun
  · -- A call runs at its recipient, so any code it runs is at a settled address.
    have hcurrent : message.target = some message.currentTarget := by
      rw [htarget, recipient target htarget]
    rw [state_ofFrame]
    exact emptyAccountsHoldNoStorage_processMessage (ended := ⟨evm, used⟩) hfork
      (hosts_prepareFirstFrame hcurrent hfirst) hstart hrun

/-- From Paris, a transaction run with the gas meter `Meter` keeps empty accounts storage-free. -/
theorem emptyAccountsHoldNoStorage_runTransaction {env : BlockEnvironment fork}
    -- Take the block state, what the inclusion check gave and the transaction.
    {block : BlockState} {included : Included} {tx : Transaction}
    -- Take the precompile of each code address, the rules a simulation lifts, and the output.
    {precompiles : Address → Option Address} {lifted : LiftedRules} {out : TransactionOutput}
    -- The fork is Paris or later, so no empty account may exist, by EIP-7523.
    (hfork : .paris ≤ fork)
    -- No empty or absent account holds a word of storage other than 0 in the block state.
    (empty : EmptyAccountsHoldNoStorage block)
    -- The transaction runs to the output `out`.
    (h : runTransaction Meter env block included tx precompiles lifted = .ok out) :
    -- No empty or absent account holds a word of storage other than 0 in its state.
    out.state.EmptyAccountsHoldNoStorage := by
  rw [runTransaction_unfold] at h
  obtain ⟨target, htarget, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, hbought, h⟩ := bind_ok_iff.mp h
  obtain ⟨message, hmessage, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, houtput, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, hsettle, h⟩ := bind_ok_iff.mp h
  obtain ⟨deleted, hdelete, h⟩ := bind_ok_iff.mp h
  cases h
  have hbought := emptyAccountsHoldNoStorage_buyGas hfork empty (mapError_ok_iff.mp hbought)
  -- The message of a transaction runs at its recipient.
  have houtput := emptyAccountsHoldNoStorage_processMessageCall
    (message := { message with
      reservoir := (allocateGas fork tx included.intrinsicGas lifted).reservoir })
    hfork (recipient_of_transactionMessage (message := message) htarget hmessage) hbought houtput
  exact emptyAccountsHoldNoStorage_deleteAccounts hfork
    (emptyAccountsHoldNoStorage_settleGas hfork houtput (mapError_ok_iff.mp hsettle))
    (mapError_ok_iff.mp hdelete)

/-- From Paris, a transaction keeps every empty or absent account free of storage. -/
theorem emptyAccountsHoldNoStorage_processTransaction {env : BlockEnvironment fork}
    -- Take the block state, what the inclusion check gave and the transaction.
    {block : BlockState} {included : Included} {tx : Transaction}
    -- Take the precompile of each code address, the rules a simulation lifts, and the output.
    {precompiles : Address → Option Address} {lifted : LiftedRules} {out : TransactionOutput}
    -- The fork is Paris or later, so no empty account may exist, by EIP-7523.
    (hfork : .paris ≤ fork)
    -- No empty or absent account holds a word of storage other than 0 in the block state.
    (empty : EmptyAccountsHoldNoStorage block)
    -- The transaction runs to the output `out`.
    (h : processTransaction env block included tx precompiles lifted = .ok out) :
    -- No empty or absent account holds a word of storage other than 0 in its state.
    out.state.EmptyAccountsHoldNoStorage := by
  rw [processTransaction_unfold] at h
  split at h
  · exact emptyAccountsHoldNoStorage_runTransaction hfork empty h
  · exact emptyAccountsHoldNoStorage_runTransaction hfork empty h

/-- From Paris, the block state after a transaction holds no storage at an empty account. -/
theorem emptyAccountsHoldNoStorage_block_processTransaction {env : BlockEnvironment fork}
    -- Take the block state, what the inclusion check gave and the transaction.
    {block : BlockState} {included : Included} {tx : Transaction}
    -- Take the precompile of each code address, the rules a simulation lifts, and the output.
    {precompiles : Address → Option Address} {lifted : LiftedRules} {out : TransactionOutput}
    -- The fork is Paris or later, so no empty account may exist, by EIP-7523.
    (hfork : .paris ≤ fork)
    -- No empty or absent account holds a word of storage other than 0 in the block state.
    (empty : EmptyAccountsHoldNoStorage block)
    -- The transaction runs to the output `out`.
    (h : processTransaction env block included tx precompiles lifted = .ok out) :
    -- No empty or absent account holds a word of storage other than 0 in the next block state.
    EmptyAccountsHoldNoStorage out.block :=
  emptyAccountsHoldNoStorage_ofBlock_incorporateTxIntoBlock
    (emptyAccountsHoldNoStorage_processTransaction hfork empty h)

end EthLib.Execution.Transactions
