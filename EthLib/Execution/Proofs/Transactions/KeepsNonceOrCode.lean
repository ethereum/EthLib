module

public import EthLib.Execution.Proofs.Transactions.Deletion
public import EthLib.Execution.Proofs.Transactions.NoncesFit
public import EthLib.Execution.Proofs.Evm.Call.NonceOrCode
public import EthLib.Execution.Proofs.Evm.Call.ToDelete
public import EthLib.Execution.Proofs.Transactions.StateGasUsed

/-!
# Proofs: a transaction keeps a nonce or code wherever its block state holds one

A message keeps each nonce or code from Spurious Dragon.

The purchase of gas, the authorizations, the settlement and the deletions keep them too.

From Hegotá, no step marks an account for deletion, so the deletions remove only empty accounts.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State

variable {fork : Fork}

/-- From Spurious Dragon, the message of a transaction keeps a nonce or code at every address. -/
theorem processMessageCall_hasNonceOrCode {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
    (hfork : .spuriousDragon ≤ fork) {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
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
    rw [state_ofFrame]
    exact (keepsNonceOrCode_processCreateMessage hfork hrun).2 address kept
  · obtain ⟨⟨evm, used⟩, hrun, h⟩ := bind_ok_iff.mp h
    cases h
    rw [state_ofFrame]
    exact (keepsNonceOrCode_processMessage hfork hrun).2 address kept

/-- From Hegotá, the message of a transaction leaves no account to delete.

Its substate must start with no account to delete. -/
private theorem not_mem_accountsToDelete_processMessageCall {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] (hfork : .hegota ≤ fork) {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    (empty : ∀ address, address ∉ substate.accountsToDelete) :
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

/-- From Hegotá, a run of a transaction with any lawful meter keeps a nonce or code. -/
private theorem hasNonceOrCode_runTransaction {Meter : Type} [GasMeter Meter]
    [LawfulGasMeter Meter] (hfork : .hegota ≤ fork) {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {out : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok out)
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
      omega
    · refine (HasNonceOrCode.congr ?_).mpr hnc
      unfold TransactionState.getAccount
      rw [(sameOutside_buyGas hbought address (by simpa using hs)).1]
  have ho := processMessageCall_hasNonceOrCode (Nat.le_trans (by decide) hfork) houtput hb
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

/-- From Hegotá, a transaction keeps a nonce or code at every address that has one in its block.

That holds whether or not its message ends with an error. -/
theorem processTransaction_hasNonceOrCode (hfork : .hegota ≤ fork)
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {out : TransactionOutput} (h : processTransaction env block included tx = .ok out)
    {address : Address} (hnc : HasNonceOrCode (.ofBlock block) address) :
    HasNonceOrCode out.state address := by
  rw [processTransaction_unfold] at h
  split at h
  · exact hasNonceOrCode_runTransaction hfork h hnc
  · exact hasNonceOrCode_runTransaction hfork h hnc

end EthLib.Execution.Transactions
