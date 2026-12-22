module

public import EthLib.Execution.Proofs.Transactions.Deletion
public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Transactions.Replay
public import EthLib.Execution.Proofs.Evm.Call.Codes
public import EthLib.Execution.Proofs.Transactions.FirstFrameRel
public import EthLib.Execution.Proofs.Evm.Call.NonceOrCode
public import EthLib.Execution.Proofs.Evm.Call.ToDelete
public import EthLib.Execution.Proofs.Transactions.StateGasUsed

/-!
# Proofs: a transaction keeps a nonce or code wherever its block state holds one

A message keeps each nonce or code from Spurious Dragon.

The purchase of gas, the authorizations, the settlement and the deletions keep them too.

From Hegotá, no step marks an account for deletion.

So the deletions remove only empty accounts.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State

variable {fork : Fork}

/-- The write of the pending code hashes keeps each nonce or code.

Each pending hash is that of an indicator of EIP-7851, which is not the hash of the empty code. -/
private theorem keepsNonceOrCode_writePendingCode {tx : TransactionState}
    (valid : PendingCodesValid tx) (nonempty : IndicatorsNotEmpty) :
    KeepsNonceOrCode tx (tx.writePendingCode fork) :=
  TransactionState.writePendingCode_induction (P := KeepsNonceOrCode tx) fork
    (.refl _)
    (fun _ _ _ hp hk => hk.trans (keepsNonceOrCode_adoptCode (valid.ne_empty nonempty hp)))
    (fun _ hk => hk.trans (keepsNonceOrCode_of_getAccountOptional fun _ => rfl))

/-- The state of a finished frame keeps each nonce or code of the state before its run. -/
private theorem keepsNonceOrCode_ofFrame [GasMeter Meter] {start : TransactionState}
    {evm : Evm fork Meter}
    {refund : Nat} {touched : Std.ExtTreeSet Address}
    (hk : KeepsNonceOrCode start evm.state)
    (valid : .hegota ≤ fork → PendingCodesValid evm.state)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty) :
    KeepsNonceOrCode start (CallOutput.ofFrame evm refund touched).state := by
  rw [state_ofFrame]
  split
  · exact hk
  · by_cases hlt : fork < .hegota
    · rw [TransactionState.writePendingCode_of_lt _ hlt]
      exact hk
    · exact hk.trans (keepsNonceOrCode_writePendingCode (valid (Nat.not_lt.mp hlt))
        (nonempty (Nat.not_lt.mp hlt)))

/-- From Spurious Dragon, the message of a transaction keeps a nonce or code at every address.

From Hegotá, the state must have no pending code hash, as at the start of a transaction.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem processMessageCall_hasNonceOrCode {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (hfork : .spuriousDragon ≤ fork) {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    (hpending : .hegota ≤ fork → state.pendingCode = ∅)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    {address : Address} (hnc : HasNonceOrCode state address) :
    HasNonceOrCode output.state address := by
  rw [processMessageCall_unfold] at h
  split at h
  · split at h
    · cases h
    -- A halt before the first frame only records reads.
    · cases h
      exact (keepsNonceOrCode_of_getAccountOptional fun other =>
        (TransactionState.sameOutside_withReadsOf state _ other List.not_mem_nil).1.symm).2
        address hnc
  rename_i first hfirst
  have kept := hasNonceOrCode_prepareFirstFrame hfirst address hnc
  split at h
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    -- The first frame of a creation starts at an address with nonce 0.
    have guard : (first.state.getAccount first.message.currentTarget).nonce ≠
        State.MAX_NONCE := by
      rw [prepareFirstFrame_create_nonce (by assumption) hfirst]
      decide
    refine (keepsNonceOrCode_ofFrame (keepsNonceOrCode_processCreateMessage hfork guard hrun)
      (fun hh => pendingCodesValid_processCreateMessage hrun ?_) nonempty).2 address kept
    exact pendingCodesValid_of_pendingCode_eq_empty
      ((pendingCode_prepareFirstFrame hfirst).trans (hpending hh))
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    refine (keepsNonceOrCode_ofFrame (keepsNonceOrCode_processMessage hfork hrun)
      (fun hh => pendingCodesValid_processMessage hrun ?_) nonempty).2 address kept
    exact pendingCodesValid_of_pendingCode_eq_empty
      ((pendingCode_prepareFirstFrame hfirst).trans (hpending hh))

/-- From Hegotá, a transaction message with no account to delete ends with none. -/
private theorem not_mem_accountsToDelete_processMessageCall {Meter : Type} [GasMeter Meter]
    -- The meter is lawful and the fork is Hegotá or later.
    [LawfulGasMeter Meter] (hfork : .hegota ≤ fork) {chainId : Nat} {message : Message fork}
    -- Take the state, the substate, the authorizations, the paid addresses and the output.
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    -- The message runs to completion.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    -- At the start, no address is marked for deletion.
    (empty : ∀ address, address ∉ substate.accountsToDelete) :
    -- The same holds at the end.
    ∀ address, address ∉ output.accountsToDelete := by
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
    have marked := accountsToDelete_ofFrame_subset _ _ _ address mem
    exact empty address (start ▸ noNewMarks_processCreateMessage hfork hrun address marked)
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    have marked := accountsToDelete_ofFrame_subset _ _ _ address mem
    exact empty address (start ▸ noNewMarks_processMessage hfork hrun address marked)

/-- The removal of the empty touched accounts keeps a nonce or code, since it removes none. -/
private theorem hasNonceOrCode_destroyTouchedEmptyAccounts (tx : TransactionState)
    (touched : List Address) {address : Address} (hnc : HasNonceOrCode tx address) :
    HasNonceOrCode (tx.destroyTouchedEmptyAccounts fork touched) address := by
  unfold TransactionState.destroyTouchedEmptyAccounts
  split
  · exact hnc
  · induction touched generalizing tx with
    | nil => exact hnc
    | cons other rest ih =>
      rw [List.foldl_cons]
      refine ih _ ?_
      split
      · rename_i hempty
        by_cases hne : address = other
        · -- The removed account is empty, so it has no nonce and no code.
          subst hne
          refine absurd ?_ hnc.ne_empty
          unfold TransactionState.getAccount
          rw [(accountExistsAndIsEmpty_iff_eq_some tx address).mp hempty]
          rfl
        · refine (HasNonceOrCode.congr ?_).mpr hnc
          simp [TransactionState.getAccount_destroyAccount, hne]
      · exact hnc

/-- From Hegotá, a run of a transaction with a lawful meter keeps a nonce or code. -/
private theorem hasNonceOrCode_runTransaction {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] (hfork : .hegota ≤ fork) {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    -- Assumption on Keccak-256: no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : IndicatorsNotEmpty)
    {address : Address} (hnc : HasNonceOrCode (.ofBlock block) address) :
    HasNonceOrCode out.state address := by
  rw [runTransaction_unfold] at h
  obtain ⟨target, htarget, h⟩ := bind_ok_iff.mp h
  obtain ⟨bought, hbought, h⟩ := bind_ok_iff.mp h
  have hbought := mapError_ok_iff.mp hbought
  obtain ⟨message, hmessage, h⟩ := bind_ok_iff.mp h
  obtain ⟨output, houtput, h⟩ := bind_ok_iff.mp h
  obtain ⟨⟨settled, gasUsed⟩, hsettle, h⟩ := bind_ok_iff.mp h
  have hsettle := mapError_ok_iff.mp hsettle
  obtain ⟨deleted, hdeleted, h⟩ := bind_ok_iff.mp h
  have hdeleted := mapError_ok_iff.mp hdeleted
  cases h
  -- The purchase of gas raises the nonce of the sender and changes no other account.
  have hb : HasNonceOrCode bought address := by
    by_cases hs : address = included.sender
    · subst hs
      left
      rw [(buyGas_sender rfl hbought).2.2]
      exact UInt64.le_iff_toNat_le.mpr (by rw [State.nonce_add_one_toNat guard]; simp)
    · refine (HasNonceOrCode.congr ?_).mpr hnc
      unfold TransactionState.getAccount
      rw [(sameOutside_buyGas hbought address (by simpa using hs)).1]
  have ho := processMessageCall_hasNonceOrCode (Nat.le_trans (by decide) hfork) houtput
    (fun _ => (pendingCode_buyGas hbought).trans rfl) (fun _ => nonempty) hb
  -- The settlement of gas keeps every nonce and every code.
  have hs : HasNonceOrCode settled address := by
    obtain ⟨-, hn, hc, -⟩ := settleGas_accounts hsettle address
    unfold HasNonceOrCode
    rw [hn, hc]
    exact ho
  -- The message leaves no account to delete, so only empty touched accounts go.
  have empty := not_mem_accountsToDelete_processMessageCall hfork houtput (by simp)
  obtain ⟨cleared, same, rfl⟩ := deleteAccounts_eq_ok hdeleted
  refine hasNonceOrCode_destroyTouchedEmptyAccounts _ _ ?_
  exact (keepsNonceOrCode_of_getAccountOptional fun other =>
    (same other (by simpa using empty other)).1).2 address hs

/-- From Hegotá, a transaction keeps each nonce or code that its block has.

That holds whether or not its message ends with an error.

The nonce of its sender must be below `2^64 - 1`, as its inclusion check requires. -/
theorem processTransaction_hasNonceOrCode (hfork : .hegota ≤ fork)
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {out : TransactionOutput} (h : processTransaction env block included tx = .ok out)
    -- The nonce of the sender is not the greatest nonce of EIP-2681.
    (guard : ((TransactionState.ofBlock block).getAccount included.sender).nonce ≠
      State.MAX_NONCE)
    -- Assumption on Keccak-256: no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : IndicatorsNotEmpty) {address : Address}
    (hnc : HasNonceOrCode (.ofBlock block) address) :
    HasNonceOrCode out.state address := by
  rw [processTransaction_unfold] at h
  split at h
  · exact hasNonceOrCode_runTransaction hfork h guard nonempty hnc
  · exact hasNonceOrCode_runTransaction hfork h guard nonempty hnc

end EthLib.Execution.Transactions
