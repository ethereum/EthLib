module

public import EthLib.Execution.Proofs.Evm.Call.Credited
public import EthLib.Execution.Proofs.Evm.Call.Unmarked
public import EthLib.Execution.Proofs.Transactions.Deletion
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Transactions.FirstFrameRel

/-!
# Proofs: a transaction only credits an account that signs nothing in it

The account has a nonce of at least 1 and no code.

It neither sends the transaction nor accepts one of its authorizations.

Then it keeps its nonce, still has no code, and holds at least its old balance.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (EMPTY_CODE_HASH TransactionState)
open EthLib.Execution.State.TransactionState

variable {fork : Fork} {address : Address}

/-! ## The message -/

section Meter

variable {Meter : Type} [GasMeter Meter]

/-- The first frame keeps an account without code that accepts none of the authorizations.

A call to that account runs no code. -/
private theorem prepareFirstFrame_codeless {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The preparation of the first frame succeeds with `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first)
    -- The account has no code.
    (code : (state.getAccount address).codeHash = EMPTY_CODE_HASH)
    -- The account accepts none of the authorizations.
    (refuses : acceptedBy chainId address (state.getAccount address).nonce auths = []) :
    -- The first frame starts with the account as it was.
    first.state.getAccount address = state.getAccount address ∧
      -- A call to the account runs no code.
      (message.target = some address → first.message.code.size = 0) := by
  have kept : ∀ done : Delegations Meter,
      applyAuthorizations fork chainId state substate.accessedAddresses
        (GasMeter.start message.gas message.reservoir) paid auths = .ok done →
      done.state.getAccount address = state.getAccount address := by
    intro done hdone
    have after := foldlM_applyAuthorization_authority (authority := address) (code := .empty) hdone
      (by rw [code]; simp [getCode]) rfl
    rw [after, refuses, List.length_nil, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    rfl
  refine ⟨prepareFirstFrame_state_of
    (P := fun s => s.getAccount address = state.getAccount address) rfl kept (fun _ _ h => h) h,
    fun target => ?_⟩
  obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps target h
  have same : (run.read.recordAccountRead address).getAccount address = state.getAccount address :=
    run.read_of (P := fun s => (s.recordAccountRead address).getAccount address =
      state.getAccount address) (kept _ run.doneOk) (kept _ run.doneOk)
  have empty : run.code = .empty := by
    have read := run.codeOk
    rw [same, code] at read
    simp [getCode] at read
    exact read.symm
  refine run.result_of (fun _ => ?_) fun delegate _ named => ?_
  · show (firstFrameCode fork message.txEnv.frame.isSome address run.code).size = 0
    rw [empty, firstFrameCode_empty]
    rfl
  -- Empty code names no delegate.
  · rw [empty, firstFrameCode_empty, delegatedAddress_empty, ite_self] at named
    cases named

/-- A message call only credits an account with a nonce of at least 1 and no code.

It does not mark the account for deletion either.

At the start, the account must be neither created nor marked, and accept no authorization.

The message must move no value from it, and must run at the address that it is sent to. -/
theorem onlyCredited_processMessageCall [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The message call gives `output`, with or without an error.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- A call runs at the address that it is sent to.
    (recipient : ∀ target, message.target = some target → target = message.currentTarget)
    -- The message moves no value from the account.
    (funds : MovesNoneFrom address message)
    -- The fork is before Hegotá, or the message approves no payment.
    (payment : fork < .hegota ∨ NoPayment message.txEnv)
    -- The account has a nonce of at least 1 and no code, and its transaction has not created it.
    (plain : PlainAccount address state)
    -- The account accepts none of the authorizations.
    (refuses : acceptedBy chainId address (state.getAccount address).nonce auths = [])
    -- The account is not marked for deletion at the start.
    (unmarked : address ∉ substate.accountsToDelete)
    -- The account has no pending code hash at the start.
    (pending : address ∉ state.pendingCode) :
    -- The account keeps its nonce, still has no code, and holds at least its old balance.
    (state.getAccount address).OnlyCredited (output.state.getAccount address) ∧
      -- The account is not marked for deletion at the end.
      address ∉ output.accountsToDelete := by
  rcases processMessageCall_ok_cases h with ⟨_, _, _, _, rfl⟩ | ⟨first, hfirst, hcase⟩
  -- A halt before the first frame keeps the state, up to its reads.
  · exact ⟨.of_eq rfl, by simp [CallOutput.ofHalt]⟩
  obtain ⟨same, runsNone⟩ := prepareFirstFrame_codeless hfirst plain.2.2 refuses
  obtain ⟨marks, -, -, current⟩ := substate_prepareFirstFrame hfirst
  have plain₁ : PlainAccount address first.state :=
    ⟨same ▸ plain.1, createdAccounts_prepareFirstFrame hfirst ▸ plain.2.1, same ▸ plain.2.2⟩
  have unmarked₁ : address ∉ first.substate.accountsToDelete := marks ▸ unmarked
  have funds₁ : MovesNoneFrom address first.message := by
    obtain ⟨⟨_, _, _, fields⟩, -⟩ := prepareFirstFrame_fields hfirst
    rw [fields]
    exact funds
  have payment₁ : fork < .hegota ∨ NoPayment first.message.txEnv := by
    rw [txEnv_prepareFirstFrame hfirst]
    exact payment
  have pending₁ : address ∉ first.state.pendingCode := by
    rw [pendingCode_prepareFirstFrame hfirst]
    exact pending
  -- The write of the pending code hashes at the end keeps an account that has none.
  have written : ∀ (e : Evm fork Meter) (r : Nat) (t : Std.ExtTreeSet Address),
      (first.state.getAccount address).OnlyCredited (e.state.getAccount address) ∧
        (address ∉ first.state.pendingCode → address ∉ e.state.pendingCode) →
      (first.state.getAccount address).OnlyCredited
        ((CallOutput.ofFrame e r t).state.getAccount address) := by
    intro e r t ⟨credited, noPending⟩
    rw [state_ofFrame]
    split
    · exact credited
    refine credited.trans (.of_eq (TransactionState.writePendingCode_induction
      (P := fun s => s.getAccount address = e.state.getAccount address) fork rfl
      (fun s other codeHash hget hs => ?_) (fun _ hs => hs)))
    have hne : other ≠ address := fun he => noPending pending₁ (by
      rw [← he]
      exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [hget]; rfl))
    exact ((sameOutside_adoptCode s other codeHash).getAccount_eq
      (by simpa using Ne.symm hne)).trans hs
  rcases hcase with ⟨create, evm, _, hrun, rfl⟩ | ⟨target, call, evm, _, hrun, rfl⟩ <;>
    rw [← same]
  · have zero := prepareFirstFrame_create_nonce create hfirst
    -- The nonce of a new address is 0, so that address is not the account.
    have ne : first.message.currentTarget ≠ address := by
      rintro rfl
      exact absurd (zero ▸ plain₁.1) (by decide)
    have guard : (first.state.getAccount first.message.currentTarget).nonce ≠ State.MAX_NONCE := by
      rw [zero]
      decide
    have after := PlainAccount.of_createsFresh (createsFresh_processCreateMessage guard hrun) plain₁
      ne.symm
    exact ⟨written _ _ _
      (creditsCodeless_processCreateMessage guard hrun payment₁ funds₁ plain₁.2.2 after.2.1),
      fun marked => unmarked_processCreateMessage guard hrun ne plain₁ unmarked₁
        (accountsToDelete_ofFrame_subset _ _ _ address marked)⟩
  · have empty : first.message.currentTarget = address → first.message.code.size = 0 :=
      fun at_ => runsNone (by rw [call, recipient target call, ← current, at_])
    -- A call runs code only at an account that holds code.
    have home : first.message.code.size ≠ 0 →
        CodeOrCreated first.state first.message.currentTarget := fun hs =>
      .inl (codeHash_prepareFirstFrame (by rw [call, recipient target call]) hfirst hs)
    have after := PlainAccount.of_createsFresh (createsFresh_processMessage hrun home) plain₁ id
    exact ⟨written _ _ _
      (creditsCodeless_processMessage hrun home payment₁ empty funds₁ plain₁.2.2 after.2.1),
      fun marked => unmarked_processMessage hrun home empty plain₁ unmarked₁
        (accountsToDelete_ofFrame_subset _ _ _ address marked)⟩

end Meter

/-! ## The transaction -/

/-- A transaction only credits an account with no code that signs nothing in it.

That holds at every fork, whether or not the transaction ends with an error.

The nonce must be at least 1.

The account must not send the transaction, and must accept none of its authorizations. -/
theorem onlyCredited_processTransaction {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {tx : Transaction} {out : TransactionOutput}
    -- The transaction runs to `out`.
    (h : processTransaction env block included tx = .ok out)
    -- The account has a nonce of at least 1.
    (nonce : 1 ≤ ((TransactionState.ofBlock block).getAccount address).nonce)
    -- The account has no code.
    (code : ((TransactionState.ofBlock block).getAccount address).codeHash = EMPTY_CODE_HASH)
    -- The account does not send the transaction.
    (sender : included.sender ≠ address)
    -- The account accepts none of the authorizations of the transaction.
    (refuses : acceptedBy env.chainId.toNat address
      ((TransactionState.ofBlock block).getAccount address).nonce tx.authorizations = []) :
    -- The account keeps its nonce, still has no code, and holds at least its old balance.
    ((TransactionState.ofBlock block).getAccount address).OnlyCredited
      (out.state.getAccount address) := by
  rw [processTransaction_unfold] at h
  -- The run is the same with the gas meter of either side of Glamsterdam.
  split at h <;>
  · obtain ⟨target, bought, message, output, settled, run⟩ := runTransaction_eq_ok h
    obtain ⟨htarget, hbought, hmessage, houtput, -, hsettle, hdelete⟩ := id run
    -- The purchase of gas changes only the sender, and creates no account.
    have same : bought.getAccount address = (TransactionState.ofBlock block).getAccount address :=
      (sameOutside_buyGas hbought).getAccount_eq (by simpa using sender.symm)
    have created : bought.createdAccounts = ∅ := by
      obtain ⟨mid, hnonce, hfee⟩ := bind_ok_iff.mp hbought
      rw [createdAccounts_modifyState hfee, createdAccounts_modifyState hnonce]
      rfl
    rw [← same] at nonce code refuses ⊢
    -- The message moves value only from the sender of the transaction.
    obtain ⟨credited, unmarked⟩ := onlyCredited_processMessageCall houtput
      (recipient_of_transactionMessage (message := message) htarget hmessage)
      (fun _ _ caller => sender ((caller_transactionMessage hmessage).symm.trans caller))
      (.inr (NoPayment.of_none (run.plain _))) ⟨nonce, by simp [created], code⟩ refuses (by simp)
      (by rw [pendingCode_buyGas hbought]; simp [TransactionState.ofBlock])
    obtain ⟨-, settledNonce, settledCode, settledBalance, -⟩ := settleGas_accounts hsettle address
    -- An account with a nonce of at least 1 that is not marked stays after the deletions.
    rw [getAccount_deleteAccounts hdelete (by rw [settledNonce, credited.nonce]; exact nonce)
      unmarked]
    -- The settlement of gas only adds to balances.
    exact credited.trans
      { nonce := settledNonce, codeHash := settledCode, balance := BitVec.le_def.mpr (by omega) }

end EthLib.Execution.Transactions
