module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.NoAccount
public import EthLib.Execution.Proofs.Transactions.Process

/-!
# Proofs: no transaction writes storage at an address with no account

The first message never fails for a write of storage at an address with no account.

The other steps of a transaction write no storage.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base (Address Fork Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)

section

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A read of code never fails for no account. -/
theorem getCode_ne_noAccount (state : TransactionState) (codeHash : Hash32)
    (address : Address) : state.getCode codeHash ≠ .error (.noAccount address) := fun h => by
  cases State.TransactionState.error_getCode h

/-- Code that is not empty is read at a hash other than that of empty code. -/
private theorem codeHash_ne_of_getCode {state : TransactionState} {codeHash : Hash32}
    {code : ByteArray} (h : state.getCode codeHash = .ok code) (size : code.size ≠ 0) :
    codeHash ≠ State.EMPTY_CODE_HASH := by
  rintro rfl
  unfold State.TransactionState.getCode at h
  simp only [↓reduceIte, Except.ok.injEq] at h
  subst h
  exact size rfl

/-- A call that runs at the address it calls runs code only at an account that holds code.

That code is its own, or a delegation indicator. -/
theorem codeHash_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (target : message.target = some message.currentTarget)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    first.message.code.size ≠ 0 →
      (first.state.getAccount first.message.currentTarget).codeHash ≠ State.EMPTY_CODE_HASH := by
  obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps target h
  -- The first message of a call runs the code of its target, or of the delegate of its target.
  --
  -- When that code is not empty, the target holds code: its own, or a delegation indicator.
  refine run.result_of (fun _ => ?_) fun delegate _ hd => ?_
  · exact fun size => codeHash_ne_of_getCode run.codeOk
      (size_ne_zero_of_firstFrameCode size)
  · -- The code of the recipient names the delegate, so it is a delegation indicator.
    have size : run.code.size ≠ 0 := by
      split at hd
      · exact size_ne_zero_of_firstFrameCode (size_ne_zero_of_delegatedAddress hd)
      · cases hd
    exact fun _ => codeHash_ne_of_getCode run.codeOk size

/-- A call that runs at the address it calls starts any code at a settled address. -/
theorem hosts_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (target : message.target = some message.currentTarget)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    Hosts fork first.message first.state :=
  fun size => settled_of_getAccount (.inr (codeHash_prepareFirstFrame target h size))

/-- A message that runs at the address it calls never fails for a storage write with no account.

Nor does a creation. -/
theorem processMessageCall_ne_noAccount [LawfulGasMeter Meter]
    {chainId : Nat} {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    (target : ∀ to, message.target = some to → to = message.currentTarget) (address : Address) :
    processMessageCall (Meter := Meter) chainId message state substate auths paid ≠
      .error (.state (.noAccount address)) := by
  intro h
  rcases processMessageCall_error_cases h with ⟨read, hprep, _⟩ | ⟨first, hprep, hcase⟩
  · exact prepareFirstFrame_ne_state (fun _ h => by cases h) read hprep
  rcases hcase with ⟨hnone, h⟩ | ⟨to, hto, h⟩
  -- A creation needs nothing: its new address gets an account when the creation starts.
  · refine processCreateMessage_ne_noAccount ?_ address h
    rw [prepareFirstFrame_create_nonce hnone hprep]
    decide
  · rw [target to hto] at hto
    exact processMessage_ne_noAccount (hosts_prepareFirstFrame hto hprep) address h

/-- A run of a transaction never fails for a write of storage with no account. -/
private theorem runTransaction_ne_noAccount [LawfulGasMeter Meter]
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    (address : Address) :
    runTransaction Meter env block included tx ≠ .error (.state (.noAccount address)) := by
  intro h
  -- The purchase of gas, the authorizations, the settlement and the deletions write no storage.
  rcases runTransaction_state_error_cases h with
    he | ⟨_, _, message, htarget, -, hmsg, h | ⟨_, -, h⟩⟩
  · cases error_buyGas he
  · have own := recipient_of_transactionMessage htarget hmsg
    exact processMessageCall_ne_noAccount (message := { message with
      reservoir := (allocateGas fork tx included.intrinsicGas).reservoir }) own address h
  · obtain ⟨_, he⟩ := error_settleGas h
    cases he

end

/-- No transaction fails with the state error for a write of storage with no account. -/
theorem processTransaction_ne_noAccount {fork : Fork} {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} (address : Address) :
    processTransaction env block included tx ≠ .error (.state (.noAccount address)) := by
  rw [processTransaction_unfold]
  split
  · exact runTransaction_ne_noAccount address
  · exact runTransaction_ne_noAccount address

end EthLib.Execution.Transactions
