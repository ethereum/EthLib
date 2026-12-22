module

public import EthLib.Execution.Proofs.Evm.Call.EmptyStorage
public import EthLib.Execution.Proofs.Transactions.NoAccount
public import EthLib.Execution.Proofs.Transactions.Refund
public import EthLib.Execution.Proofs.Transactions.StorageAt
public import EthLib.Execution.Proofs.Transactions.FrameSteps
public import EthLib.Execution.Proofs.Transactions.ProofFrame

/-!
# Proofs: from Paris, a transaction keeps every empty or absent account free of storage

Its message runs its first code at a settled address.

A set-key frame writes storage only after the sender holds its indicator.

The other steps write no storage or delete an account together with its storage.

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
    -- From Hegotá, the state has no pending code hash.
    (pending : .hegota ≤ fork → state.pendingCode = ∅)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    -- The message call gives `output`, whether its frame succeeds or fails.
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    -- No empty or absent account holds a word of storage other than 0 in its state.
    output.state.EmptyAccountsHoldNoStorage := by
  rcases processMessageCall_ok_cases h with ⟨_, read, -, -, rfl⟩ | ⟨first, hfirst, hcase⟩
  · -- A halt before the first frame keeps the state, up to its reads.
    exact emptyAccountsHoldNoStorage_withReadsOf empty read
  have hstart := emptyAccountsHoldNoStorage_prepareFirstFrame hfork empty hfirst
  -- The pending code hashes of the first frame are valid: there are none.
  have vfirst : .hegota ≤ fork → PendingCodesValid first.state := fun hf =>
    pendingCodesValid_of_pendingCode_eq_empty
      ((pendingCode_prepareFirstFrame hfirst).trans (pending hf))
  -- From Hegotá, the write of the pending code hashes of the frame adopts no empty code.
  have ofFrame : ∀ {evm : Evm fork Meter} {refund : Nat} {touched : Std.ExtTreeSet Address},
      evm.state.EmptyAccountsHoldNoStorage → (.hegota ≤ fork → PendingCodesValid evm.state) →
      (CallOutput.ofFrame evm refund touched).state.EmptyAccountsHoldNoStorage := by
    intro evm refund touched e valid
    rw [state_ofFrame]
    split
    · exact e
    · exact e.of_keptOrWipedEmpty fun _ =>
        TransactionState.keptOrWipedEmpty_writePendingCode fun hf _ _ hp =>
          (valid hf).ne_empty (nonempty hf) hp
  rcases hcase with ⟨hnone, evm, used, hrun, rfl⟩ | ⟨target, htarget, evm, used, hrun, rfl⟩
  · -- The first frame of a creation starts at an address with nonce 0.
    have guard : (first.state.getAccount first.message.currentTarget).nonce ≠
        State.MAX_NONCE := by
      rw [prepareFirstFrame_create_nonce hnone hfirst]
      decide
    exact ofFrame (emptyAccountsHoldNoStorage_processCreateMessage (ended := ⟨evm, used⟩) hfork
      hstart guard hrun) fun hf => pendingCodesValid_processCreateMessage hrun (vfirst hf)
  · -- A call runs at its recipient, so any code it runs is at a settled address.
    have hcurrent : message.target = some message.currentTarget := by
      rw [htarget, recipient target htarget]
    exact ofFrame (emptyAccountsHoldNoStorage_processMessage (ended := ⟨evm, used⟩) hfork
      (hosts_prepareFirstFrame hcurrent hfirst) hstart hrun) fun hf =>
        pendingCodesValid_processMessage hrun (vfirst hf)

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
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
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
  have pending : .hegota ≤ fork → bought.pendingCode = ∅ := fun _ =>
    (pendingCode_buyGas (mapError_ok_iff.mp hbought)).trans rfl
  have hbought := emptyAccountsHoldNoStorage_buyGas hfork empty (mapError_ok_iff.mp hbought)
  -- The message of a transaction runs at its recipient.
  have houtput := emptyAccountsHoldNoStorage_processMessageCall
    (message := { message with
      reservoir := (allocateGas fork tx included.intrinsicGas lifted).reservoir })
    hfork (recipient_of_transactionMessage (message := message) htarget hmessage) hbought pending
    nonempty houtput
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
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    -- The transaction runs to the output `out`.
    (h : processTransaction env block included tx precompiles lifted = .ok out) :
    -- No empty or absent account holds a word of storage other than 0 in its state.
    out.state.EmptyAccountsHoldNoStorage := by
  rw [processTransaction_unfold] at h
  split at h
  · exact emptyAccountsHoldNoStorage_runTransaction hfork empty nonempty h
  · exact emptyAccountsHoldNoStorage_runTransaction hfork empty nonempty h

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
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    -- The transaction runs to the output `out`.
    (h : processTransaction env block included tx precompiles lifted = .ok out) :
    -- No empty or absent account holds a word of storage other than 0 in the next block state.
    EmptyAccountsHoldNoStorage out.block :=
  emptyAccountsHoldNoStorage_ofBlock_incorporateTxIntoBlock
    (emptyAccountsHoldNoStorage_processTransaction hfork empty nonempty h)

/-! ## Frame transactions -/

/-- A state with the same writes and block state as one free of storage at empty accounts is too. -/
private theorem emptyAccountsHoldNoStorage_of_sameWrites {tx snapshot : TransactionState}
    (h : SameWrites tx snapshot) (hp : tx.blockState = snapshot.blockState)
    (empty : snapshot.EmptyAccountsHoldNoStorage) : tx.EmptyAccountsHoldNoStorage := by
  intro address hempty key
  rw [h.getStorage hp]
  refine empty address ?_ key
  unfold TransactionState.EmptyAt at hempty ⊢
  rwa [h.getAccount hp] at hempty

/-- The state has valid pending code hashes and sits on the block `parent`.

No empty or absent account holds a word of storage other than 0 in it. -/
private def FrameEmptyStorage (parent : BlockState) (state : TransactionState) : Prop :=
  PendingCodesValid state ∧ state.blockState = parent ∧ state.EmptyAccountsHoldNoStorage

/-- From Paris, each step of a frame transaction keeps empty accounts free of storage.

It keeps the block and the validity of the pending code hashes too.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
private theorem frameSteps_emptyStorage (hfork : .paris ≤ fork) (parent : BlockState)
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty) {blockEnv : BlockEnvironment fork}
    {env : FrameTxEnv} {gasPrice : Nat} {precompiles : Address → Option Address} :
    FrameSteps fork blockEnv env gasPrice precompiles (FrameEmptyStorage parent) where
  read other valid :=
    ⟨valid.1, valid.2.1, emptyAccountsHoldNoStorage_recordAccountRead valid.2.2 other⟩
  storageRead _ _ valid := valid
  vouch _ _ _ valid := valid
  clearTransient valid := valid
  withReads valid _ := ⟨valid.1, valid.2.1, emptyAccountsHoldNoStorage_withReadsOf valid.2.2 _⟩
  claim valid h :=
    have hc := proveClaim_sameWrites h
    ⟨pendingCodesValid_of_codes (proveClaim_pendingCode h)
      (fun hash _ r => by rw [hc.1.getCode hc.2.1]; exact r) valid.1,
      hc.2.1.trans valid.2.1, emptyAccountsHoldNoStorage_of_sameWrites hc.1 hc.2.1 valid.2.2⟩
  approve _ valid h := by
    -- An approval raises a nonce and sets a balance.
    have keeps := rel_of_approved_guarded
      (P := fun a b : TransactionState => FrameEmptyStorage parent a → FrameEmptyStorage parent b)
      (fun _ => id) (fun hab hbc v => hbc (hab v))
      (fun _ h v => ⟨pendingCodesValid_modifyState h v.1,
        (TransactionState.blockState_incrementNonce h).trans v.2.1,
        emptyAccountsHoldNoStorage_modifyState hfork v.2.2 h⟩)
      (fun h v => ⟨pendingCodesValid_modifyState h v.1,
        (TransactionState.blockState_setAccountBalance h).trans v.2.1,
        emptyAccountsHoldNoStorage_modifyState hfork v.2.2 h⟩) h
    exact keeps valid
  call valid hprep hrun := by
    -- The first frame only records reads.
    have keeps := framePrepare_rel
      (R := fun a b : TransactionState => FrameEmptyStorage parent a → FrameEmptyStorage parent b)
      (fun _ => id) (fun hab hbc v => hbc (hab v))
      (fun _ other v => ⟨v.1, v.2.1, emptyAccountsHoldNoStorage_recordAccountRead v.2.2 other⟩)
      hprep valid
    -- The call of a frame runs its code at its target.
    exact ⟨pendingCodesValid_processMessage hrun keeps.1,
      (blockState_processMessage hrun).trans keeps.2.1,
      emptyAccountsHoldNoStorage_processMessage hfork (hosts_prepareFirstFrame rfl hprep)
        keeps.2.2 hrun⟩
  writePending _ _ _ _ valid :=
    -- The write adopts pending hashes of indicators, so none is the hash of the empty code.
    ⟨pendingCodesValid_writePendingCode valid.1,
      (TransactionState.blockState_writePendingCode fork _).trans valid.2.1,
      valid.2.2.of_keptOrWipedEmpty fun _ =>
        TransactionState.keptOrWipedEmpty_writePendingCode fun hf _ _ hp =>
          valid.1.ne_empty (nonempty hf) hp⟩
  setKeyWord {state state' slot word} hf host _ valid h := by
    refine ⟨pendingCodesValid_setStorage h valid.1,
      (TransactionState.blockState_setStorage h).trans valid.2.1, fun address empty other => ?_⟩
    have before : TransactionState.EmptyAt address state := by
      unfold TransactionState.EmptyAt TransactionState.getAccount at empty ⊢
      rwa [TransactionState.getAccountOptional_setStorage h] at empty
    -- The key belongs to the sender, which holds the indicator before the first write.
    have otherAccount : address ≠ env.tx.sender := by
      rintro rfl
      exact host (nonempty hf) before.2.1
    rw [TransactionState.getStorage_setStorage_of_ne h (.inl otherAccount)]
    exact valid.2.2 address before other
  setDelegate _ _ valid h :=
    ⟨pendingCodesValid_setCode h valid.1, (TransactionState.blockState_setCode h).trans valid.2.1,
      emptyAccountsHoldNoStorage_setCode hfork valid.2.2 h⟩
  restore vrun vpoint _ := by
    -- The rollback reads every account of the earlier state.
    have hp : _ := vrun.2.1.trans vpoint.2.1.symm
    exact ⟨pendingCodesValid_restoreTxState hp vpoint.1, vrun.2.1,
      TransactionState.emptyAccountsHoldNoStorage_restoreTxState hp vpoint.2.2⟩

/-- From Paris, a frame transaction that passes its checks keeps empty accounts storage-free.

From Hegotá, no indicator of EIP-7851 may have the hash of the empty code. -/
theorem emptyAccountsHoldNoStorage_processFrameTransaction {chainId : UInt64}
    -- Take the block, the gas it used, its state, and the transaction with its checks.
    {blockEnv : BlockEnvironment fork} {used : BlockGas} {block : BlockState}
    {tx : FrameTransactions.FrameTransaction} {included : FrameIncluded fork}
    -- Take the precompile of each code address, and the output.
    {precompiles : Address → Option Address} {out : FrameTxOutput}
    -- The fork is Paris or later, so no empty account may exist, by EIP-7523.
    (hfork : .paris ≤ fork)
    -- No empty or absent account holds a word of storage other than 0 in the block state.
    (empty : EmptyAccountsHoldNoStorage block)
    -- From Hegotá, no indicator of EIP-7851 has the hash of the empty code.
    (nonempty : .hegota ≤ fork → IndicatorsNotEmpty)
    -- The transaction passes its checks on the block state.
    (hcheck : checkFrameInclusion chainId blockEnv used (.ofBlock block) tx = .ok included)
    -- The transaction runs to the output `out`.
    (h : processFrameTransaction fork blockEnv included.validation (included.env tx)
      included.fees (baseFeeOf blockEnv) (blobGasPriceOf blockEnv) included.state precompiles =
        .ok out) :
    -- No empty or absent account holds a word of storage other than 0 in its state.
    out.state.EmptyAccountsHoldNoStorage := by
  -- The checks only read.
  obtain ⟨hw, hp⟩ := checkFrameInclusion_sameWrites hcheck
  exact ((frameSteps_emptyStorage hfork block nonempty).processFrameTransaction
    (fun v h => ⟨pendingCodesValid_modifyState h v.1,
      (TransactionState.blockState_createEther h).trans v.2.1,
      emptyAccountsHoldNoStorage_modifyState hfork v.2.2 h⟩) h
    ⟨pendingCodesValid_of_pendingCode_eq_empty
      ((checkFrameInclusion_pendingCode hcheck).trans rfl), hp,
      emptyAccountsHoldNoStorage_of_sameWrites hw hp empty⟩).2.2

end EthLib.Execution.Transactions
