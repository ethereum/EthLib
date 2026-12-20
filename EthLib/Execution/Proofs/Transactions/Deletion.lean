module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.Touched
public import EthLib.Execution.Proofs.Evm.Logic.Marks
public import EthLib.Execution.Proofs.Transactions.Failed

/-!
# Proofs: the accounts that the end of a transaction deletes

At the end of a transaction, its accounts to delete are cleared, then its empty touched accounts go.

From Dencun, SELFDESTRUCT marks its account for deletion only when the transaction created it.

[EIP-6780][e6780] sets this rule.

[e6780]: https://eips.ethereum.org/EIPS/eip-6780#specification
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm

variable {fork : Fork} {tx : Transaction}

open State.TransactionState (SameOutside)

/-! ## The message of the transaction -/

section Meter

variable {Meter : Type} [GasMeter Meter]

/-- The first frame of a transaction keeps some fields of the substate and message it is given. -/
theorem substate_prepareFirstFrame {chainId : Nat} {message : Message fork}
    -- Fix the state, the substate, the authorizations, the paid writes and the first frame.
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    -- The preparation of the first frame succeeds with `first`.
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    -- The frame keeps the accounts to delete of the substate it is given.
    first.substate.accountsToDelete = substate.accountsToDelete ∧
      -- It keeps the touched accounts of that substate too.
      first.substate.touchedAccounts = substate.touchedAccounts ∧
      -- It sends its message to the target of the message it is given.
      first.message.target = message.target ∧
      -- It runs that message at the same address.
      first.message.currentTarget = message.currentTarget := by
  cases htarget : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    exact ⟨rfl, rfl, htarget, rfl⟩
  | some _ =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    -- With or without a delegate, the frame keeps these fields.
    exact run.result_of (fun _ => ⟨rfl, rfl, htarget, rfl⟩) fun _ _ _ => ⟨rfl, rfl, htarget, rfl⟩

/-- The first frame of a transaction keeps the refund counter of the substate it is given. -/
theorem refundCounter_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    first.substate.refundCounter = substate.refundCounter := by
  cases htarget : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    rfl
  | some _ =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    -- With or without a delegate, the frame keeps the refund counter.
    exact run.result_of (fun _ => rfl) fun _ _ _ => rfl

/-- The output of a frame leaves to delete only accounts that the frame marks. -/
theorem accountsToDelete_ofFrame_subset (evm : Evm fork Meter) (refund : Nat)
    (touched : Std.ExtTreeSet Address) :
    ∀ address ∈ (CallOutput.ofFrame evm refund touched).accountsToDelete,
      address ∈ evm.substate.accountsToDelete := by
  unfold CallOutput.ofFrame
  split
  · exact fun _ h => by simp at h
  · exact fun _ h => h

/-- From Dencun, the message of a transaction leaves only created accounts to delete. -/
theorem accountsToDelete_processMessageCall [LawfulGasMeter Meter]
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    -- Fix the chain, the message and its inputs, and the output of the call.
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {output : CallOutput}
    -- The message call succeeds with `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- The substate starts with no account to delete.
    (empty : ∀ address, address ∉ substate.accountsToDelete) :
    -- Each account the output leaves to delete was created in the transaction.
    ∀ address ∈ output.accountsToDelete, address ∈ output.state.createdAccounts := by
  intro address mem
  rw [processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    · cases h
      simp [CallOutput.ofHalt] at mem
  rename_i first hfirst
  have start := (substate_prepareFirstFrame hfirst).1
  split at h
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    -- A message that fails passes on no account to delete.
    by_cases herr : evm.error.isSome = true
    · simp [CallOutput.ofFrame, herr] at mem
    · simp only [CallOutput.ofFrame, herr] at mem ⊢
      exact ((deletesCreated_processCreateMessage hfork hrun).2 address mem).resolve_left
        (start ▸ empty address)
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    by_cases herr : evm.error.isSome = true
    · simp [CallOutput.ofFrame, herr] at mem
    · simp only [CallOutput.ofFrame, herr] at mem ⊢
      exact ((deletesCreated_processMessage hfork hrun).2 address mem).resolve_left
        (start ▸ empty address)

/-- From Paris, the message of a transaction touches no account beyond its substate. -/
theorem touchedAccounts_processMessageCall [LawfulGasMeter Meter] (hfork : .paris ≤ fork)
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    TouchedSubset output.touchedAccounts substate.touchedAccounts := by
  intro address mem
  rw [processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    · cases h
      simp [CallOutput.ofHalt] at mem
  rename_i first hfirst
  have start := (substate_prepareFirstFrame hfirst).2.1
  split at h
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    by_cases herr : evm.error.isSome = true
    · simp [CallOutput.ofFrame, herr] at mem
    · simp only [CallOutput.ofFrame, herr] at mem
      exact start ▸ touchedAccounts_processCreateMessage hfork hrun address mem
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    by_cases herr : evm.error.isSome = true
    · simp [CallOutput.ofFrame, herr] at mem
    · have hlt : ¬fork < .paris := Nat.not_lt.mpr hfork
      simp only [CallOutput.ofFrame, herr, hlt, false_and, and_false, ite_false,
        Bool.false_eq_true] at mem
      exact start ▸ touchedAccounts_processMessage hfork hrun address mem

/-- A message of a transaction that ends without an error ends as the run of its first frame. -/
theorem processMessageCall_of_error_eq_none [LawfulGasMeter Meter] {chainId : Nat}
    -- Fix the message and its inputs, the first frame and the output of the call.
    {message : Message fork} {state : State.TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    {output : CallOutput}
    -- The preparation of the first frame succeeds with `first`.
    (hfirst : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first)
    -- The message call succeeds with `output`.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- The output carries no error.
    (ok : output.error = none) :
    -- The call or creation of the first frame succeeds with a frame `ended`.
    ∃ ended, (match first.message.target with
      | some _ => processMessage fork first.message first.state first.substate first.meter
          first.held
      | none => processCreateMessage fork first.message first.state first.substate first.meter
          first.held) = .ok ended ∧
      -- That call or creation ends without an error.
      ended.val.error = none ∧
      -- The message leaves to delete the accounts that the call or creation leaves to delete.
      output.accountsToDelete = ended.val.substate.accountsToDelete := by
  have htarget := (substate_prepareFirstFrame hfirst).2.2.1
  rw [processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    · cases h
      simp [CallOutput.ofHalt] at ok
  rename_i first' hfirst'
  rw [hfirst] at hfirst'
  cases hfirst'
  split at h
  · rename_i hnone
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    by_cases herr : evm.error.isSome = true
    · simp [CallOutput.ofFrame, herr] at ok
      simp [ok] at herr
    · refine ⟨⟨evm, used⟩, by rw [htarget, hnone]; exact hrun, by simpa using herr, ?_⟩
      simp only [CallOutput.ofFrame, herr]
      rfl
  · rename_i target hsome
    obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    by_cases herr : evm.error.isSome = true
    · simp [CallOutput.ofFrame, herr] at ok
      simp [ok] at herr
    · refine ⟨⟨evm, used⟩, by rw [htarget, hsome]; exact hrun, by simpa using herr, ?_⟩
      simp only [CallOutput.ofFrame, herr]
      rfl

end Meter

/-! ## The end of the transaction -/

/-- The settlement of gas keeps the created accounts. -/
theorem createdAccounts_settleGas {env : BlockEnvironment fork}
    {state state' : State.TransactionState} {sender : Address} {gasLeft refund used : Nat}
    (h : settleGas env state sender tx gasLeft refund = .ok (state', used)) :
    state'.createdAccounts = state.createdAccounts := by
  have credit : ∀ {state state' : State.TransactionState} {address : Address} {amount : Nat},
      creditEther fork state address amount = .ok state' →
        state'.createdAccounts = state.createdAccounts := by
    intro state state' address amount h
    exact State.TransactionState.createdAccounts_modifyState (creditEther_eq_ok h).2
  obtain ⟨refunded, hrefund, hpay, rfl⟩ := settleGas_eq_ok_iff.mp h
  refine Eq.trans ?_ (credit hrefund)
  rcases payBeneficiary_eq_ok_iff.mp hpay with ⟨-, -, -, rfl⟩ | ⟨-, hpay⟩
  · split <;> rfl
  · exact credit hpay

/-- The deletions remove each account to delete, then the touched empty accounts.

From Glamsterdam, the removal of an account to delete keeps its balance.

The touched empty accounts go only from Spurious Dragon. -/
theorem deleteAccounts_steps {state state' : State.TransactionState}
    {output : CallOutput} (h : deleteAccounts fork state output = .ok state') :
    ∃ cleared, output.accountsToDelete.toList.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) state = .ok cleared ∧
      state' = cleared.destroyTouchedEmptyAccounts fork output.touchedAccounts.toList := by
  unfold deleteAccounts at h
  obtain ⟨cleared, hcleared, h⟩ := bind_ok_iff.mp h
  cases h
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at hcleared
  exact ⟨cleared, hcleared, rfl⟩

/-- A property holds after the deletions if it holds before and each of their steps keeps it. -/
theorem deleteAccounts_invariant
    -- The property of a state.
    (P : State.TransactionState → Prop)
    -- Fix the states before and after the deletions, and the output of the message.
    {state state' : State.TransactionState} {output : CallOutput}
    -- The deletions succeed on `state` with `state'`.
    (h : deleteAccounts fork state output = .ok state')
    -- The property holds before the deletions.
    (initial : P state)
    -- Clearing an account to delete, keeping its balance, keeps the property.
    (clear : ∀ (s : State.TransactionState) address s', address ∈ output.accountsToDelete →
      P s → s.clearAccountPreservingBalance fork address = .ok s' → P s')
    -- Destroying an account to delete, or a touched account that is empty, keeps the property.
    (destroy : ∀ (s : State.TransactionState) address,
      address ∈ output.accountsToDelete ∨
        (address ∈ output.touchedAccounts ∧ s.accountExistsAndIsEmpty address) →
      P s → P (s.destroyAccount address)) :
    -- The property holds after the deletions.
    P state' := by
  obtain ⟨cleared, hcleared, rfl⟩ := deleteAccounts_steps h
  have held : P cleared := by
    refine foldlM_ok_invariant_of_mem P ?_ initial hcleared
    intro s address s' hmem hs step
    have marked := Std.ExtTreeSet.mem_toList.mp hmem
    split at step
    · exact clear s address s' marked hs step
    · cases step
      exact destroy s address (.inl marked) hs
  unfold State.TransactionState.destroyTouchedEmptyAccounts
  split
  · exact held
  · refine List.foldlRecOn (motive := P) _ _ held fun s hs address hmem => ?_
    split
    · next empty => exact destroy s address (.inr ⟨Std.ExtTreeSet.mem_toList.mp hmem, empty⟩) hs
    · exact hs

/-- The deletions at the end of a transaction first clear its accounts to delete.

That clearing changes no address outside the accounts to delete.

The empty touched accounts then go. -/
theorem deleteAccounts_eq_ok {state state' : State.TransactionState} {output : CallOutput}
    (h : deleteAccounts fork state output = .ok state') :
    ∃ deleted, SameOutside output.accountsToDelete.toList state deleted ∧
      state' = deleted.destroyTouchedEmptyAccounts fork output.touchedAccounts.toList := by
  have fold : ∀ (l : List Address) (init final : State.TransactionState),
      l.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) init = .ok final →
      SameOutside l init final := by
    intro l
    induction l with
    | nil =>
      intro init final h
      cases h
      exact SameOutside.refl _ _
    | cons address rest ih =>
      intro init final h
      obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
      have first : SameOutside [address] init mid := by
        split at hmid
        · exact State.TransactionState.sameOutside_clearAccountPreservingBalance hmid
        · cases hmid
          exact State.TransactionState.sameOutside_destroyAccount _ _
      exact (first.trans (ih mid final h)).mono (by simp)
  obtain ⟨deleted, hdeleted, rfl⟩ := deleteAccounts_steps h
  exact ⟨deleted, fold _ _ _ hdeleted, rfl⟩

/-- The deletions at the end of a transaction change no address outside two sets.

Those are its accounts to delete and its touched accounts. -/
theorem sameOutside_deleteAccounts {state state' : State.TransactionState}
    {output : CallOutput} (h : deleteAccounts fork state output = .ok state') :
    SameOutside (output.accountsToDelete.toList ++ output.touchedAccounts.toList) state state' := by
  obtain ⟨deleted, same, rfl⟩ := deleteAccounts_eq_ok h
  exact same.trans (State.TransactionState.sameOutside_destroyTouchedEmptyAccounts fork _ _)

/-- The deletions at the end of a transaction keep an account that is not marked.

The account must have a nonce above 0. -/
theorem getAccount_deleteAccounts {state state' : State.TransactionState} {output : CallOutput}
    {address : Address} (h : deleteAccounts fork state output = .ok state')
    (nonce : 1 ≤ (state.getAccount address).nonce)
    (unmarked : address ∉ output.accountsToDelete) :
    state'.getAccount address = state.getAccount address := by
  obtain ⟨deleted, same, rfl⟩ := deleteAccounts_eq_ok h
  have kept : deleted.getAccount address = state.getAccount address := by
    unfold State.TransactionState.getAccount
    rw [(same address (by simpa using unmarked)).1]
  rw [State.TransactionState.getAccount_destroyTouchedEmptyAccounts (kept ▸ nonce), kept]

/-- A transaction starts with no account to delete. -/
@[simp] theorem accountsToDelete_startSubstate (coinbase sender target : Address) :
    (startSubstate fork coinbase sender target tx).accountsToDelete = ∅ := rfl

/-- A transaction starts with no touched account. -/
@[simp] theorem touchedAccounts_startSubstate (coinbase sender target : Address) :
    (startSubstate fork coinbase sender target tx).touchedAccounts = ∅ := rfl

/-- From Dencun, the deletions at the end of a transaction change only created accounts. -/
theorem sameOutside_deleteAccounts_of_dencun {Meter : Type} [GasMeter Meter]
    -- The gas meter is lawful.
    [LawfulGasMeter Meter]
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    -- Fix the environment, the message, the states, the addresses, the output and the gas amounts.
    {env : BlockEnvironment fork}
    {chainId : Nat} {message : Message fork} {state settled final : State.TransactionState}
    {coinbase sender target : Address} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput} {gasLeft refund used : Nat}
    -- The message starts from the substate of a transaction and succeeds with `output`.
    (hcall : processMessageCall (Meter := Meter) chainId message state
      (startSubstate fork coinbase sender target tx) auths paid = .ok output)
    -- The settlement of gas on the state of the output succeeds with `settled`.
    (hsettle : settleGas env output.state sender tx gasLeft refund = .ok (settled, used))
    -- The deletions run on the settled state.
    (hdelete : deleteAccounts fork settled output = .ok final) :
    -- Outside the accounts created in `settled`, an address keeps its account and both storages.
    SameOutside settled.createdAccounts.toList settled final := by
  refine (sameOutside_deleteAccounts hdelete).mono fun address mem => ?_
  rw [Std.ExtTreeSet.mem_toList, createdAccounts_settleGas hsettle]
  -- The first frame starts with no account to delete and no touched account.
  rcases List.mem_append.mp mem with mem | mem
  · exact accountsToDelete_processMessageCall hfork hcall (by simp) address
      (Std.ExtTreeSet.mem_toList.mp mem)
  · have touched := touchedAccounts_processMessageCall (Nat.le_trans (by decide) hfork) hcall
      address (Std.ExtTreeSet.mem_toList.mp mem)
    simp at touched

/-- From Dencun, a transaction that runs ends with deletions that change only created accounts. -/
theorem runTransaction_deletes_created {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    -- The fork is Dencun or later.
    (hfork : .dencun ≤ fork)
    -- Fix the environment, the block state, the included transaction and its output.
    {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {out : TransactionOutput}
    -- The run of the transaction succeeds with `out`.
    (h : runTransaction Meter env block included tx = .ok out) :
    -- The run names its target, its states after buying and settling gas, its message and output.
    ∃ (target : Address) (bought : State.TransactionState) (message : Message fork)
      (output : CallOutput) (settled : State.TransactionState),
      -- The target of the message, found from the sender and its nonce, is `target`.
      messageTarget included.sender
          ((State.TransactionState.ofBlock block).getAccount included.sender).nonce tx =
        .ok target ∧
      -- The purchase of gas succeeds with `bought`.
      buyGas env (State.TransactionState.ofBlock block) included.sender tx = .ok bought ∧
      -- The message of the transaction is `message`.
      transactionMessage env
          { origin := included.sender, gasPrice := included.gasPrice,
            blobVersionedHashes := fun _ => tx.blobHashes }
          included.sender target (allocateGas fork tx included.intrinsicGas).execution tx =
        .ok message ∧
      -- The message call, with its reservoir and the start substate, succeeds with `output`.
      processMessageCall (Meter := Meter) env.chainId.toNat
          { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } bought
          (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
          (paidWrites included.sender target tx) = .ok output ∧
      -- The settlement of gas succeeds with `settled` and the gas used of `out`.
      settleGas env output.state included.sender tx (output.gasLeft + output.reservoir)
          output.refund = .ok (settled, out.gasUsed) ∧
      -- The deletions on the settled state give the state of `out`.
      deleteAccounts fork settled output = .ok out.state ∧
      -- The state after the transaction agrees with `settled` outside the accounts it created.
      SameOutside settled.createdAccounts.toList settled out.state := by
  rw [runTransaction_unfold] at h
  obtain ⟨target, htarget, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, hbought, h⟩ := bind_ok_iff.mp h
  obtain ⟨message, hmessage, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, houtput, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, hsettle, h⟩ := bind_ok_iff.mp h
  obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
  cases h
  have hs := mapError_ok_iff.mp hsettle
  have hd := mapError_ok_iff.mp hdeleted
  exact ⟨target, bought, message, output, settled, htarget, mapError_ok_iff.mp hbought,
    hmessage, houtput, hs, hd, sameOutside_deleteAccounts_of_dencun hfork houtput hs hd⟩

/-! ## The reads after the deletions

A marked address is one in the accounts to delete, which SELFDESTRUCT fills.
-/

/-- Clearing distinct accounts one by one clears each, and keeps every other address. -/
private theorem foldlM_clear_reads :
    -- The marked addresses are distinct, and the states before and after are `init` and `final`.
    ∀ (marked : List Address), marked.Nodup → ∀ (init final : State.TransactionState),
      -- Clearing or destroying each marked address in turn succeeds on `init` with `final`.
      marked.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) init = .ok final →
      -- A marked account goes, or from Glamsterdam keeps only a nonzero balance; others stay.
      (∀ address, final.getAccountOptional address =
        if address ∈ marked then
          if fork ≥ .glamsterdam ∧ (init.getAccount address).balance ≠ 0 then
            some { init.getAccount address with nonce := 0, codeHash := State.EMPTY_CODE_HASH }
          else none
        else init.getAccountOptional address) ∧
      -- The storage of a marked address reads 0, and every other storage stays.
      (∀ address key, final.getStorage address key =
        if address ∈ marked then 0 else init.getStorage address key) ∧
      -- The block state stays.
      final.blockState = init.blockState ∧
      -- The transient storage stays.
      final.transientStorage = init.transientStorage ∧
      -- The created accounts stay.
      final.createdAccounts = init.createdAccounts := by
  intro marked
  induction marked with
  | nil =>
    intro _ init final h
    cases h
    exact ⟨fun _ => by simp, fun _ _ => by simp, rfl, rfl, rfl⟩
  | cons head rest ih =>
    intro distinct init final h
    obtain ⟨notMem, distinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨mid, hmid, h⟩ := bind_ok_iff.mp h
    obtain ⟨account, storage, sameBlockState, transient, created⟩ := ih distinct mid final h
    -- One step clears the account at `head`, and keeps every other address.
    have step : (mid.getAccountOptional head =
          if fork ≥ .glamsterdam ∧ (init.getAccount head).balance ≠ 0 then
            some { init.getAccount head with nonce := 0, codeHash := State.EMPTY_CODE_HASH }
          else none) ∧
        (∀ other, other ≠ head →
          mid.getAccountOptional other = init.getAccountOptional other) ∧
        (∀ other key, mid.getStorage other key =
          if other = head then 0 else init.getStorage other key) ∧
        mid.blockState = init.blockState ∧ mid.transientStorage = init.transientStorage ∧
        mid.createdAccounts = init.createdAccounts := by
      split at hmid
      · rename_i hfork
        have same := State.TransactionState.sameOutside_clearAccountPreservingBalance hmid
        have read := State.TransactionState.getAccount_clearAccountPreservingBalance hmid
        -- From Glamsterdam, which follows Paris, an account left empty is deleted.
        have notEmpty : mid.accountExistsAndIsEmpty head = false :=
          State.TransactionState.accountExistsAndIsEmpty_modifyState
            (Nat.le_trans (by decide) hfork) hmid
        have fields : mid.transientStorage = init.transientStorage ∧
            mid.createdAccounts = init.createdAccounts := by
          obtain ⟨cleared, -, rfl⟩ := State.TransactionState.modifyState_eq_ok_iff.mp hmid
          split <;> exact ⟨rfl, rfl⟩
        refine ⟨?_, fun other hne => (same other (by simpa using hne)).1, fun other key => ?_,
          State.TransactionState.blockState_clearAccountPreservingBalance hmid, fields.1, fields.2⟩
        · unfold State.TransactionState.accountExistsAndIsEmpty at notEmpty
          cases hopt : mid.getAccountOptional head with
          | none =>
            -- An absent account reads as the empty account, so its balance was 0.
            have empty : mid.getAccount head = State.EMPTY_ACCOUNT := by
              unfold State.TransactionState.getAccount
              rw [hopt]
              rfl
            have zero : (init.getAccount head).balance = 0 := by
              simpa [State.EMPTY_ACCOUNT] using
                congrArg State.Account.balance (read.symm.trans empty)
            simp [zero]
          | some account =>
            -- A kept account is not empty, so its balance is not 0.
            have held : mid.getAccount head = account := by
              unfold State.TransactionState.getAccount
              rw [hopt]
              rfl
            rw [hopt] at notEmpty
            rw [held] at read
            subst read
            have kept : (init.getAccount head).balance ≠ 0 := by simpa using notEmpty
            simp only [hfork, ne_eq, kept, not_false_eq_true, and_self, ↓reduceIte]
        · by_cases hne : other = head
          · subst other
            simpa using State.TransactionState.getStorage_clearAccountPreservingBalance hmid key
          · simpa [hne] using (same other (by simpa using hne)).2.1 key
      · rename_i hfork
        cases hmid
        refine ⟨?_, fun other hne => ?_, fun other key => ?_, rfl, rfl, rfl⟩
        · simp [hfork, State.TransactionState.getAccountOptional_destroyAccount]
        · simp [hne, State.TransactionState.getAccountOptional_destroyAccount]
        · exact State.TransactionState.getStorage_destroyAccount _ _ _ _
    obtain ⟨self, others, hstorage, hblockState, htransient, hcreated⟩ := step
    refine ⟨fun address => ?_, fun address key => ?_, sameBlockState.trans hblockState,
      transient.trans htransient, created.trans hcreated⟩
    · rw [account]
      by_cases hne : address = head
      · subst address
        simp [notMem, self]
      · have kept : mid.getAccount address = init.getAccount address := by
          unfold State.TransactionState.getAccount
          rw [others _ hne]
        simp [hne, kept, others _ hne]
    · rw [storage, hstorage]
      by_cases hne : address = head
      · subst address
        simp [notMem]
      · simp [hne]

/-- The deletion of the touched empty accounts, read at one address. -/
private theorem destroyTouchedEmptyAccounts_reads (state : State.TransactionState)
    -- The touched addresses and the address read.
    (touched : List Address) (address : Address) :
    -- From Spurious Dragon, a touched account that exists and is empty goes; others stay.
    (state.destroyTouchedEmptyAccounts fork touched).getAccountOptional address =
        (if fork ≥ .spuriousDragon ∧ address ∈ touched ∧
          state.accountExistsAndIsEmpty address = true then none
        else state.getAccountOptional address) ∧
      -- The storage of such an account reads 0, and every other storage stays.
      (∀ key, (state.destroyTouchedEmptyAccounts fork touched).getStorage address key =
        if fork ≥ .spuriousDragon ∧ address ∈ touched ∧
          state.accountExistsAndIsEmpty address = true then 0
        else state.getStorage address key) ∧
      -- The transient storage stays.
      ∀ key, (state.destroyTouchedEmptyAccounts fork touched).getTransientStorage address key =
        state.getTransientStorage address key := by
  by_cases hfork : fork ≥ .spuriousDragon
  · obtain ⟨reads, transient⟩ := destroyTouchedEmptyAccounts_at hfork state touched address
    simp only [hfork, true_and, accountExistsAndIsEmpty_iff_eq_some]
    split at reads <;> rename_i deleted <;> simp only [deleted, ↓reduceIte] <;>
      exact ⟨reads.1, reads.2, transient⟩
  · have hlt : fork < .spuriousDragon := Nat.lt_of_not_le hfork
    simp [hfork, State.TransactionState.destroyTouchedEmptyAccounts, hlt]

/-- The accounts to delete of an output are distinct. -/
private theorem nodup_accountsToDelete (output : CallOutput) :
    output.accountsToDelete.toList.Nodup :=
  (Std.ExtTreeSet.distinct_toList).imp fun hne same => hne (by simp [same])

/-- The account at an address after the deletions, by [EIP-8246][e8246] and [EIP-161][e161].

[e161]: https://eips.ethereum.org/EIPS/eip-161#specification
[e8246]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8246.md#specification -/
theorem getAccountOptional_deleteAccounts {state state' : State.TransactionState}
    -- The output `output` is the output of the message.
    {output : CallOutput}
    -- The deletions succeed on `state` with `state'`.
    (h : deleteAccounts fork state output = .ok state')
    -- The account is read at the address `address`.
    (address : Address) :
    -- The account at the address after the deletions is as follows.
    state'.getAccountOptional address =
      -- A marked address is absent before Glamsterdam.
      if address ∈ output.accountsToDelete then
        -- From Glamsterdam, by EIP-8246, it keeps only its balance, and is absent if that is 0.
        if fork ≥ .glamsterdam ∧ (state.getAccount address).balance ≠ 0 then
          some { state.getAccount address with nonce := 0, codeHash := State.EMPTY_CODE_HASH }
        else none
      -- From Spurious Dragon, EIP-161 applies to an unmarked address that the message touched.
      else if fork ≥ .spuriousDragon ∧ address ∈ output.touchedAccounts ∧
          -- Such an address is absent when its account exists and is empty in `state`.
          state.accountExistsAndIsEmpty address = true then none
      -- Every other address keeps its account.
      else state.getAccountOptional address := by
  obtain ⟨cleared, hcleared, rfl⟩ := deleteAccounts_steps h
  obtain ⟨account, -⟩ := foldlM_clear_reads _ (nodup_accountsToDelete output) _ _ hcleared
  have read := account address
  simp only [Std.ExtTreeSet.mem_toList] at read
  rw [(destroyTouchedEmptyAccounts_reads _ _ address).1]
  by_cases marked : address ∈ output.accountsToDelete
  · simp only [marked, ↓reduceIte] at read ⊢
    -- A cleared account is absent, or it keeps a balance, so it is not empty.
    have notEmpty : cleared.accountExistsAndIsEmpty address = false := by
      refine Bool.eq_false_iff.mpr fun empty => ?_
      have held := (accountExistsAndIsEmpty_iff_eq_some _ _).mp empty
      rw [read] at held
      split at held
      · rename_i kept
        exact kept.2 (by simpa [State.EMPTY_ACCOUNT] using congrArg (Option.map (·.balance)) held)
      · cases held
    simp [notEmpty, read]
  · simp only [marked, ↓reduceIte] at read ⊢
    have kept :
        cleared.accountExistsAndIsEmpty address = state.accountExistsAndIsEmpty address := by
      unfold State.TransactionState.accountExistsAndIsEmpty
      rw [read]
    simp [kept, read]

/-- The storage of an address after the deletions at the end of a transaction.

Every word reads 0 at a marked address.

From Spurious Dragon, it also reads 0 at a touched account that was empty, by [EIP-161][e161].

Every other word is unchanged.

[e161]: https://eips.ethereum.org/EIPS/eip-161#specification -/
theorem getStorage_deleteAccounts {state state' : State.TransactionState} {output : CallOutput}
    (h : deleteAccounts fork state output = .ok state') (address : Address) (key : Bytes32) :
    state'.getStorage address key =
      if address ∈ output.accountsToDelete ∨ (fork ≥ .spuriousDragon ∧
          address ∈ output.touchedAccounts ∧ state.accountExistsAndIsEmpty address = true) then
        0
      else state.getStorage address key := by
  obtain ⟨cleared, hcleared, rfl⟩ := deleteAccounts_steps h
  obtain ⟨account, storage, -⟩ :=
    foldlM_clear_reads _ (nodup_accountsToDelete output) _ _ hcleared
  rw [(destroyTouchedEmptyAccounts_reads _ _ address).2.1 key, storage]
  simp only [Std.ExtTreeSet.mem_toList]
  by_cases marked : address ∈ output.accountsToDelete
  · simp [marked]
  · have kept :
        cleared.accountExistsAndIsEmpty address = state.accountExistsAndIsEmpty address := by
      have read := account address
      simp only [Std.ExtTreeSet.mem_toList, marked, ↓reduceIte] at read
      unfold State.TransactionState.accountExistsAndIsEmpty
      rw [read]
    simp [marked, kept]

/-- The deletions at the end of a transaction keep the block state. -/
theorem blockState_deleteAccounts {state state' : State.TransactionState} {output : CallOutput}
    (h : deleteAccounts fork state output = .ok state') : state'.blockState = state.blockState := by
  obtain ⟨cleared, hcleared, rfl⟩ := deleteAccounts_steps h
  rw [State.TransactionState.blockState_destroyTouchedEmptyAccounts]
  exact (foldlM_clear_reads _ (nodup_accountsToDelete output) _ _ hcleared).2.2.1

/-- The deletions at the end of a transaction keep the created accounts. -/
theorem createdAccounts_deleteAccounts {state state' : State.TransactionState}
    {output : CallOutput} (h : deleteAccounts fork state output = .ok state') :
    state'.createdAccounts = state.createdAccounts :=
  deleteAccounts_invariant (fun s => s.createdAccounts = state.createdAccounts) h rfl
    (fun _ _ _ _ hs hc => (State.TransactionState.createdAccounts_modifyState hc).trans hs)
    (fun _ _ _ hs => hs)

/-- The deletions at the end of a transaction keep every word of transient storage. -/
theorem getTransientStorage_deleteAccounts {state state' : State.TransactionState}
    {output : CallOutput} (h : deleteAccounts fork state output = .ok state') :
    state'.getTransientStorage = state.getTransientStorage := by
  obtain ⟨cleared, hcleared, rfl⟩ := deleteAccounts_steps h
  have transient := (foldlM_clear_reads _ (nodup_accountsToDelete output) _ _ hcleared).2.2.2.1
  funext address key
  rw [(destroyTouchedEmptyAccounts_reads _ _ address).2.2 key]
  unfold State.TransactionState.getTransientStorage
  rw [transient]

/-- The deletions at the end of a transaction keep the original value of every storage word. -/
theorem getStorageOriginal_deleteAccounts {state state' : State.TransactionState}
    {output : CallOutput} (h : deleteAccounts fork state output = .ok state') :
    state'.getStorageOriginal = state.getStorageOriginal := by
  funext address key
  unfold State.TransactionState.getStorageOriginal
  rw [createdAccounts_deleteAccounts h, blockState_deleteAccounts h]

/-! ## Before Glamsterdam -/

/-- Before Glamsterdam, the deletions at the end of a transaction remove each account to delete.

No account is then left at its address. -/
theorem accountExists_deleteAccounts (hfork : fork < .glamsterdam)
    {state state' : State.TransactionState} {output : CallOutput}
    (h : deleteAccounts fork state output = .ok state') {address : Address}
    (mem : address ∈ output.accountsToDelete) : state'.accountExists address = false := by
  have before : ¬fork ≥ .glamsterdam := Nat.not_le.mpr hfork
  unfold State.TransactionState.accountExists
  simp [getAccountOptional_deleteAccounts h, mem, before]

/-- Before Glamsterdam, a frame that no revert undoes has each account it marks removed. -/
theorem runTransaction_removes_marked {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    -- The fork is before Glamsterdam.
    (hfork : fork < .glamsterdam)
    -- Fix the environment, the block state, the included transaction and its output.
    {env : BlockEnvironment fork} {block : State.BlockState}
    {included : Included} {out : TransactionOutput}
    -- The run of the transaction succeeds with `out`.
    (h : runTransaction Meter env block included tx = .ok out)
    -- The message ends without an error.
    (ok : out.error = none)
    -- Fix the target, the state after buying gas, the message, the first frame and two later ones.
    {target : Address} {bought : State.TransactionState} {message : Message fork}
    {first : FirstFrame fork Meter} {start inner : Evm fork Meter}
    -- The target of the message, found from the sender and its nonce, is `target`.
    (htarget : messageTarget included.sender
        ((State.TransactionState.ofBlock block).getAccount included.sender).nonce tx = .ok target)
    -- The purchase of gas succeeds with `bought`.
    (hbought : buyGas env (State.TransactionState.ofBlock block) included.sender tx = .ok bought)
    -- The message of the transaction is `message`.
    (hmessage : transactionMessage env
        { origin := included.sender, gasPrice := included.gasPrice,
          blobVersionedHashes := fun _ => tx.blobHashes }
        included.sender target (allocateGas fork tx included.intrinsicGas).execution tx =
      .ok message)
    -- The first frame of that message, with its reservoir and the start substate, is `first`.
    (hfirst : prepareFirstFrame (Meter := Meter) env.chainId.toNat
        { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } bought
        (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
        (paidWrites included.sender target tx) = .ok first)
    -- The code that the message runs starts from a frame.
    (starts : CodeStarts fork first.message first.state first.substate first.meter start)
    -- From there, the run of the message goes through the frame that marks the accounts.
    (visits : Visits fork first.message.gas start inner) :
    -- Each account that the frame marks for deletion is absent after the transaction.
    ∀ address ∈ inner.substate.accountsToDelete, out.state.accountExists address = false := by
  rw [runTransaction_unfold] at h
  obtain ⟨target', htarget', h⟩ := bind_ok_iff.mp h
  rw [htarget] at htarget'
  cases htarget'
  obtain ⟨bought', hbought', h⟩ := bind_ok_iff.mp h
  have hb := mapError_ok_iff.mp hbought'
  rw [hbought] at hb
  cases hb
  obtain ⟨message', hmessage', h⟩ := bind_ok_iff.mp h
  rw [hmessage] at hmessage'
  cases hmessage'
  obtain ⟨output, houtput, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, -, h⟩ := bind_ok_iff.mp h
  obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
  cases h
  obtain ⟨ended, hended, err, toDelete⟩ := processMessageCall_of_error_eq_none hfirst houtput ok
  intro address mem
  refine accountExists_deleteAccounts hfork (mapError_ok_iff.mp hdeleted) ?_
  rw [toDelete]
  -- A frame that no revert undoes passes its marks to the frame that ends the message.
  exact toDeleteLe_of_codeStarts hended starts visits err address mem

/-- Before Dencun, an account whose SELFDESTRUCT no revert undoes is gone after the transaction. -/
theorem runTransaction_removes_selfdestructed {Meter : Type} [GasMeter Meter]
    -- The gas meter is lawful.
    [LawfulGasMeter Meter]
    -- The fork is before Dencun.
    (hfork : fork < .dencun)
    -- Fix the environment, the block state, the included transaction and its output.
    {env : BlockEnvironment fork}
    {block : State.BlockState} {included : Included} {out : TransactionOutput}
    -- The run of the transaction succeeds with `out`.
    (h : runTransaction Meter env block included tx = .ok out)
    -- The message ends without an error.
    (ok : out.error = none)
    -- Fix the target, the state after buying gas, the message, the frames, beneficiary and refund.
    {target : Address} {bought : State.TransactionState} {message : Message fork}
    {first : FirstFrame fork Meter} {start evm after : Evm fork Meter} {beneficiary : Address}
    {refund : Nat}
    -- The target of the message, found from the sender and its nonce, is `target`.
    (htarget : messageTarget included.sender
        ((State.TransactionState.ofBlock block).getAccount included.sender).nonce tx = .ok target)
    -- The purchase of gas succeeds with `bought`.
    (hbought : buyGas env (State.TransactionState.ofBlock block) included.sender tx = .ok bought)
    -- The message of the transaction is `message`.
    (hmessage : transactionMessage env
        { origin := included.sender, gasPrice := included.gasPrice,
          blobVersionedHashes := fun _ => tx.blobHashes }
        included.sender target (allocateGas fork tx included.intrinsicGas).execution tx =
      .ok message)
    -- The first frame of that message, with its reservoir and the start substate, is `first`.
    (hfirst : prepareFirstFrame (Meter := Meter) env.chainId.toNat
        { message with reservoir := (allocateGas fork tx included.intrinsicGas).reservoir } bought
        (startSubstate fork env.coinbase included.sender target tx) tx.authorizations
        (paidWrites included.sender target tx) = .ok first)
    -- The code that the message runs starts from a frame.
    (starts : CodeStarts fork first.message first.state first.substate first.meter start)
    -- From there, the run of the message goes through the frame after a SELFDESTRUCT.
    (visits : Visits fork first.message.gas start after)
    -- That frame is the result of SELFDESTRUCT on a frame, so both run one message.
    (destructs : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    -- The account that runs the SELFDESTRUCT is then absent after the transaction.
    out.state.accountExists evm.message.currentTarget = false :=
  -- Before Dencun, SELFDESTRUCT marks the account that runs it.
  runTransaction_removes_marked (Nat.lt_of_lt_of_le hfork (by decide)) h ok htarget hbought
    hmessage hfirst starts visits _ (finishSelfdestruct_deletes hfork destructs)

end EthLib.Execution.Transactions
