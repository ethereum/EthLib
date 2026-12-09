module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.MissingCode
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.Process
public import EthLib.Execution.Proofs.Transactions.DeleteMarked

/-!
# Proofs: a transaction keeps the code of each account available

A block holds its codes when the code of each of its accounts is in it.

A transaction then keeps the code of each account available, from its block to its end.

Every lookup of code then succeeds, so such a transaction never aborts for a missing code.

The same holds for a call that runs on a block outside any transaction.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base (Address Fork Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.State (Account BlockState StateError TransactionState)

/-- Whether the state holds the code of every account, now and before the transaction. -/
def AllCodes (state : TransactionState) : Prop :=
  HasCodes state ∧ HasPreCodes state

/-- A change that keeps the accounts, the codes and the block keeps every code. -/
theorem AllCodes.of_same {state state' : TransactionState}
    (code : ∀ hash, state'.getCode hash = state.getCode hash)
    (account : ∀ address, state'.getAccount address = state.getAccount address)
    (parent : state'.parent = state.parent) (available : AllCodes state) : AllCodes state' :=
  ⟨hasCodes_of_getCode code (fun address => .inl (by rw [account])) available.1,
    hasPreCodes_of_getCode code parent available.2⟩

/-- A record of a read keeps every code. -/
theorem AllCodes.recordAccountRead {state : TransactionState} (address : Address)
    (available : AllCodes state) : AllCodes (state.recordAccountRead address) :=
  .of_same (state := state) (fun _ => rfl) (fun _ => rfl) rfl available

/-- A change of one account that keeps its code hash keeps every code. -/
private theorem AllCodes.modifyState {fork : Fork} {state state' : TransactionState}
    {address : Address} {f : Account → Except StateError Account}
    (hf : ∀ account, f (state.getAccount address) = .ok account →
      account.codeHash = (state.getAccount address).codeHash)
    (h : state.modifyState fork address f = .ok state') (available : AllCodes state) :
    AllCodes state' :=
  ⟨hasCodes_modifyState h available.1 fun account hacc => .inl (hf account hacc),
    hasPreCodes_modifyState h available.2⟩

/-- A deletion of an account keeps every code. -/
private theorem AllCodes.destroyAccount {state : TransactionState} (address : Address)
    (available : AllCodes state) : AllCodes (state.destroyAccount address) :=
  ⟨hasCodes_destroyAccount address available.1, hasPreCodes_destroyAccount address available.2⟩

/-- A transaction starts with every code before it, when its block holds every code. -/
theorem allCodes_ofBlock {block : BlockState}
    (available : HasCodes (TransactionState.ofBlock block)) :
    AllCodes (TransactionState.ofBlock block) := by
  refine ⟨available, fun address => ?_⟩
  have account : (TransactionState.ofBlock block).getPreStateAccount address =
      (TransactionState.ofBlock block).getAccount address := by
    simp only [TransactionState.ofBlock, TransactionState.getPreStateAccount,
      TransactionState.getPreStateAccountOptional, TransactionState.getAccount,
      TransactionState.getAccountOptional, Std.ExtTreeMap.getElem?_empty]
  rw [account]
  exact available address

section

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The authorizations -/

/-- One authorization keeps every code.

It stores each delegation under the hash that the account receives. -/
private theorem allCodes_applyAuthorization {chainId : Nat} {done done' : Delegations Meter}
    {auth : Authorization} (h : applyAuthorization fork chainId done auth = .ok done')
    (available : AllCodes done.state) : AllCodes done'.state :=
  ⟨hasCodes_applyAuthorization h available.1, hasPreCodes_applyAuthorization h available.2⟩

/-- A list of authorizations keeps every code. -/
private theorem allCodes_foldlM_applyAuthorization {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      AllCodes start.state → AllCodes done.state
  | [], _, _, h, available => by
    cases h
    exact available
  | _ :: _, _, _, h, available => by
    obtain ⟨next, hnext, h⟩ := Base.bind_ok_iff.mp h
    exact allCodes_foldlM_applyAuthorization h (allCodes_applyAuthorization hnext available)

/-! ## The message -/

/-- Preparing the first frame of a message keeps every code. -/
private theorem allCodes_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter} (available : AllCodes state)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    AllCodes first.state := by
  cases htarget : message.target with
  | none =>
    obtain ⟨-, -, -, rfl⟩ := prepareFirstFrame_create_eq_ok htarget h
    exact available.recordAccountRead _
  | some target =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    have vdone := allCodes_foldlM_applyAuthorization run.doneOk available
    -- The read of the recipient, if the call makes one, only records a read.
    have v1 : AllCodes run.read :=
      run.read_of (vdone.recordAccountRead _) vdone
    have v2 : AllCodes (run.read.recordAccountRead target) := v1.recordAccountRead _
    -- The frame starts from the read of its code: of the recipient, or also of the delegate.
    exact run.result_of (fun _ => v2) fun _ _ _ => v2.recordAccountRead _

/-- One authorization keeps the pending code hashes valid. -/
private theorem pendingCodesValid_applyAuthorization {chainId : Nat}
    {done done' : Delegations Meter} {auth : Authorization}
    (h : applyAuthorization fork chainId done auth = .ok done')
    (valid : PendingCodesValid done.state) : PendingCodesValid done'.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact valid
  · exact valid
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    -- The delegation writes code, then raises a nonce.
    obtain ⟨coded, hset, h⟩ := Base.bind_ok_iff.mp hdelegate
    obtain ⟨bumped, hnonce, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact pendingCodesValid_modifyState hnonce
      (pendingCodesValid_setCode hset (by rw [hstate]; exact valid))

/-- A list of authorizations keeps the pending code hashes valid. -/
private theorem pendingCodesValid_foldlM_applyAuthorization {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      PendingCodesValid start.state → PendingCodesValid done.state
  | [], _, _, h, valid => by
    cases h
    exact valid
  | _ :: _, _, _, h, valid => by
    obtain ⟨next, hnext, h⟩ := Base.bind_ok_iff.mp h
    exact pendingCodesValid_foldlM_applyAuthorization h
      (pendingCodesValid_applyAuthorization hnext valid)

/-- Preparing the first frame of a message keeps the pending code hashes valid. -/
private theorem pendingCodesValid_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (valid : PendingCodesValid state)
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    PendingCodesValid first.state := by
  -- A record of a read keeps the pending code hashes and every code.
  have read : ∀ {s : TransactionState} (address : Address), PendingCodesValid s →
      PendingCodesValid (s.recordAccountRead address) := fun _ v => v
  cases htarget : message.target with
  | none =>
    obtain ⟨-, -, -, rfl⟩ := prepareFirstFrame_create_eq_ok htarget h
    exact read _ valid
  | some target =>
    obtain ⟨done, hdone, s1, _, _, hs1, -, -, hframe⟩ := prepareFirstFrame_call_eq_ok htarget h
    have vdone := pendingCodesValid_foldlM_applyAuthorization hdone valid
    have v1 : PendingCodesValid s1 := by
      rw [hs1]
      split
      · exact read _ vdone
      · exact vdone
    rcases hframe with ⟨-, rfl⟩ | ⟨_, _, _, -, -, -, rfl⟩
    · exact read _ v1
    · exact read _ (read _ v1)

/-- A frame passes on its state, or that state with its pending code hashes written. -/
private theorem state_ofFrame {evm : Evm fork Meter} {refund : Nat}
    {touched : Std.ExtTreeSet Address} :
    (CallOutput.ofFrame evm refund touched).state = evm.state ∨
      (CallOutput.ofFrame evm refund touched).state = evm.state.writePendingCode fork := by
  unfold CallOutput.ofFrame
  dsimp only
  split
  · exact .inl rfl
  · exact .inr rfl

/-- The write of every pending code hash keeps every code, from valid pending code hashes. -/
theorem allCodes_writePendingCode {state : TransactionState} (available : AllCodes state)
    (pending : .hegota ≤ fork → PendingCodesValid state) :
    AllCodes (state.writePendingCode fork) := by
  refine ⟨?_, hasPreCodes_writePendingCode available.2⟩
  by_cases hf : .hegota ≤ fork
  · exact hasCodes_writePendingCode available.1 (pending hf).held
  · rw [TransactionState.writePendingCode_of_lt state (Nat.lt_of_not_le hf)]
    exact available.1

/-- The message of a transaction keeps every code.

From Hegotá, the pending code hashes of the state must be valid. -/
private theorem allCodes_processMessageCall [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (available : AllCodes state) (pending : .hegota ≤ fork → PendingCodesValid state)
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    AllCodes output.state := by
  rw [processMessageCall_unfold] at h
  rcases hprep : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid
    with ⟨e, read⟩ | first
  · rw [hprep] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact .of_same (state := state) (fun _ => rfl) (fun _ => rfl) rfl available
  · rw [hprep] at h
    dsimp only at h
    have vfirst := allCodes_prepareFirstFrame available hprep
    have pfirst : .hegota ≤ fork → PendingCodesValid first.state :=
      fun hf => pendingCodesValid_prepareFirstFrame (pending hf) hprep
    -- The frame ends with every code, and its state may then write its pending code hashes.
    have ends : ∀ {evm : Evm fork Meter} {r : Nat} {t : Std.ExtTreeSet Address},
        AllCodes evm.state → (.hegota ≤ fork → PendingCodesValid evm.state) →
        AllCodes (CallOutput.ofFrame evm r t).state := by
      intro evm r t hall hvalid
      rcases state_ofFrame (evm := evm) (refund := r) (touched := t) with hs | hs <;> rw [hs]
      · exact hall
      · exact allCodes_writePendingCode hall hvalid
    split at h
    · obtain ⟨⟨evm, used⟩, hrun, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact ends ⟨hasCodes_processCreateMessage hrun vfirst.1 pfirst,
        hasPreCodes_processCreateMessage hrun vfirst.2⟩
        fun hf => pendingCodesValid_processCreateMessage hrun (pfirst hf)
    · obtain ⟨⟨evm, used⟩, hrun, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact ends ⟨hasCodes_processMessage hrun vfirst.1 pfirst,
        hasPreCodes_processMessage hrun vfirst.2⟩
        fun hf => pendingCodesValid_processMessage hrun (pfirst hf)

/-- The message of a transaction keeps the pending code hashes valid. -/
theorem pendingCodesValid_processMessageCall [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output)
    (valid : PendingCodesValid state) : PendingCodesValid output.state := by
  rw [processMessageCall_unfold] at h
  rcases hprep : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid
    with ⟨e, read⟩ | first
  · rw [hprep] at h
    dsimp only at h
    split at h
    · cases h
    · cases h
      exact valid
  · rw [hprep] at h
    dsimp only at h
    have vfirst := pendingCodesValid_prepareFirstFrame valid hprep
    -- The frame ends with valid pending code hashes, and writing them keeps them valid.
    have ends : ∀ {evm : Evm fork Meter} {r : Nat} {t : Std.ExtTreeSet Address},
        PendingCodesValid evm.state → PendingCodesValid (CallOutput.ofFrame evm r t).state := by
      intro evm r t hvalid
      rcases state_ofFrame (evm := evm) (refund := r) (touched := t) with hs | hs <;> rw [hs]
      · exact hvalid
      · exact pendingCodesValid_writePendingCode hvalid
    split at h
    · obtain ⟨⟨evm, used⟩, hrun, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact ends (pendingCodesValid_processCreateMessage hrun vfirst)
    · obtain ⟨⟨evm, used⟩, hrun, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact ends (pendingCodesValid_processMessage hrun vfirst)

/-! ## The transaction -/

/-- Buying gas keeps every code, since it raises a nonce and takes a fee. -/
private theorem allCodes_buyGas {env : BlockEnvironment fork} {state state' : TransactionState}
    {sender : Address} {tx : Transaction} (available : AllCodes state)
    (h : buyGas env state sender tx = .ok state') : AllCodes state' := by
  unfold buyGas at h
  rw [paidBaseFee_empty] at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  have vmid : AllCodes mid := available.modifyState (fun _ hf => by cases hf; rfl) h1
  refine vmid.modifyState (fun updated hupd => ?_) h2
  split at hupd
  · cases hupd
    rfl
  · cases hupd

/-- Buying gas keeps the pending code hashes valid. -/
private theorem pendingCodesValid_buyGas {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    (valid : PendingCodesValid state) (h : buyGas env state sender tx = .ok state') :
    PendingCodesValid state' := by
  unfold buyGas at h
  rw [paidBaseFee_empty] at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact pendingCodesValid_modifyState h2 (pendingCodesValid_modifyState h1 valid)

/-- A transaction starts with no pending code hash. -/
theorem pendingCodesValid_ofBlock (block : BlockState) :
    PendingCodesValid (TransactionState.ofBlock block) :=
  pendingCodesValid_of_pendingCode_eq_empty rfl

/-- A credit of ether keeps every code. -/
private theorem allCodes_creditEther {tx tx' : TransactionState} {address : Address}
    {amount : Nat} (available : AllCodes tx) (h : creditEther fork tx address amount = .ok tx') :
    AllCodes tx' := by
  unfold creditEther at h
  split at h
  · exact available.modifyState (fun updated hupd => by rw [Account.credit_frame hupd]) h
  · cases h

/-- Settling gas keeps every code.

It credits ether, and it may delete an empty beneficiary. -/
private theorem allCodes_settleGas {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refundCounter used : Nat} (available : AllCodes state)
    (h : settleGas env state sender tx gasLeft refundCounter = .ok (state', used)) :
    AllCodes state' := by
  unfold settleGas at h
  rw [paidBaseFee_empty] at h
  obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨paid, h2, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have vmid := allCodes_creditEther available h1
  unfold payBeneficiary at h2
  split at h2
  · cases h2
    split
    · exact vmid.destroyAccount _
    · exact vmid
  · exact allCodes_creditEther vmid h2

/-- The deletion of empty touched accounts keeps every code. -/
private theorem allCodes_foldl_destroy :
    ∀ (touched : List Address) {tx : TransactionState}, AllCodes tx →
      AllCodes (touched.foldl (fun tx address =>
        if tx.accountExistsAndIsEmpty address then tx.destroyAccount address else tx) tx)
  | [], _, available => available
  | address :: rest, tx, available => by
    refine allCodes_foldl_destroy rest ?_
    dsimp only
    split
    · exact available.destroyAccount address
    · exact available

/-- The deletion of the marked accounts keeps every code, since it leaves the empty code. -/
theorem allCodes_deleteMarkedAccounts {state state' : TransactionState}
    {marked : Std.ExtTreeSet Address} (available : AllCodes state)
    (h : deleteMarkedAccounts fork state marked = .ok state') : AllCodes state' :=
  deleteMarkedAccounts_rel (R := fun a b => AllCodes a → AllCodes b) (fun _ => id)
    (fun hab hbc v => hbc (hab v))
    (fun address _ _ hmid hinit => ⟨hasCodes_clearAccountPreservingBalance hmid hinit.1,
      hasPreCodes_modifyState hmid (hasPreCodes_destroyStorage address hinit.2)⟩)
    (fun _ address _ _ hinit => hinit.destroyAccount address) h available

/-- The deletions at the end of a transaction keep every code, since they leave the empty code. -/
private theorem allCodes_deleteAccounts {state state' : TransactionState} {output : CallOutput}
    (available : AllCodes state) (h : deleteAccounts fork state output = .ok state') :
    AllCodes state' := by
  have fold : ∀ (l : List Address) (init final : TransactionState), AllCodes init →
      l.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) init = .ok final →
      AllCodes final := by
    intro l
    induction l with
    | nil =>
      intro init final hinit h
      cases h
      exact hinit
    | cons address rest ih =>
      intro init final hinit h
      obtain ⟨mid, hmid, h⟩ := Base.bind_ok_iff.mp h
      refine ih mid final ?_ h
      split at hmid
      · exact ⟨hasCodes_clearAccountPreservingBalance hmid hinit.1,
          hasPreCodes_modifyState hmid (hasPreCodes_destroyStorage address hinit.2)⟩
      · cases hmid
        exact hinit.destroyAccount address
  unfold deleteAccounts deleteMarkedAccounts at h
  obtain ⟨deleted, hdeleted, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at hdeleted
  have vdel := fold _ _ _ available hdeleted
  unfold TransactionState.destroyTouchedEmptyAccounts
  split
  · exact vdel
  · exact allCodes_foldl_destroy _ vdel

/-- A run of a transaction keeps every code, when its block holds every code. -/
private theorem allCodes_runTransaction [LawfulGasMeter Meter] {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {output : TransactionOutput}
    (h : runTransaction Meter env block included tx = .ok output)
    (available : HasCodes (TransactionState.ofBlock block)) : AllCodes output.state := by
  obtain ⟨target, bought, message, out, settled, -, hBought, -, hOutput, -,
    hSettle, hDeleted⟩ := runTransaction_eq_ok h
  have vb := allCodes_buyGas (allCodes_ofBlock available) hBought
  have vout := allCodes_processMessageCall vb
    (fun _ => pendingCodesValid_buyGas (pendingCodesValid_ofBlock block) hBought) hOutput
  exact allCodes_deleteAccounts (allCodes_settleGas vout hSettle) hDeleted

/-! ## No missing code -/

/-- The result is not a failure for a missing code, whatever state comes with the error. -/
def NoMissRead {α : Type} (r : Except (EvmError × TransactionState) α) : Prop :=
  ∀ c read, r ≠ .error (.state (.missingCode c), read)

/-- The charge of an authorization on a state that holds every code has no missing code. -/
private theorem noMiss_chargeAuthorization [LawfulGasMeter Meter] {done : Delegations Meter}
    {authority : Address} {auth : Authorization} (available : HasPreCodes done.state) :
    NoMiss (chargeAuthorization done authority auth) := by
  rintro _ h c rfl
  obtain ⟨code, hcode⟩ := available authority
  unfold chargeAuthorization at h
  simp only [hcode] at h
  repeat' first
    | (rcases Base.bind_eq_error h with h | ⟨_, -, h⟩)
    | split at h
  all_goals first
    | cases h
    | cases LawfulGasMeter.charge_error h
    | cases LawfulGasMeter.chargeState_error h

/-- The payment of an authorization on a state that holds every code has no missing code. -/
private theorem noMiss_payAuthorization [LawfulGasMeter Meter] {done : Delegations Meter}
    {authority : Address} {auth : Authorization} (available : AllCodes done.state) :
    NoMiss (payAuthorization fork done authority auth) := by
  rintro _ h c rfl
  unfold payAuthorization at h
  split at h
  · rcases Base.bind_eq_error h with h | ⟨a, -, h⟩
    · exact noMiss_chargeAuthorization available.2 _ h c rfl
    · cases h
  · cases h

/-- One authorization on a state that holds every code never fails for a missing code. -/
private theorem noMissRead_applyAuthorization [LawfulGasMeter Meter] {chainId : Nat}
    {done : Delegations Meter} {auth : Authorization} (available : AllCodes done.state) :
    NoMissRead (applyAuthorization fork chainId done auth) := by
  intro c read h
  unfold applyAuthorization at h
  split at h
  · split at h
    · rename_i authority _
      have v := available.recordAccountRead authority
      obtain ⟨code, hcode⟩ := v.1 authority
      dsimp only at h
      generalize hA : authorityAccepts (done.state.recordAccountRead authority) authority auth
        = A at h
      rcases A with e | b
      · unfold authorityAccepts at hA
        dsimp only at hA
        rw [hcode] at hA
        cases hA
      · rcases Base.bind_eq_error h with h | ⟨b', -, h⟩
        · cases h
        split at h
        · rcases Base.bind_eq_error h with h | ⟨d, -, h⟩
          · obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
            cases hee
            refine noMiss_payAuthorization ?_ _ he c rfl
            exact v
          · rcases Base.bind_eq_error h with h | ⟨⟨s, r⟩, -, h⟩
            · obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
              cases hee
              unfold delegate at he
              rcases Base.bind_eq_error he with he | ⟨s1, -, he⟩
              · unfold TransactionState.setCode at he
                exact modifyState_ne_missingCode (fun _ _ h => by cases h) c he
              · rcases Base.bind_eq_error he with he | ⟨s2, -, he⟩
                · exact modifyState_ne_missingCode (fun _ _ h => by cases h) c he
                · cases he
            · cases h
        · cases h
    · cases h
  · cases h

/-- A list of authorizations on a state that holds every code never fails for a missing code. -/
private theorem noMissRead_foldlM_applyAuthorization [LawfulGasMeter Meter] {chainId : Nat} :
    ∀ {auths : List Authorization} {start : Delegations Meter}, AllCodes start.state →
      NoMissRead (auths.foldlM (applyAuthorization fork chainId) start)
  | [], _, _ => fun _ _ h => by cases h
  | _ :: _, _, available => by
    intro c read h
    rcases Base.bind_eq_error h with h | ⟨next, hnext, h⟩
    · exact noMissRead_applyAuthorization available c read h
    · exact noMissRead_foldlM_applyAuthorization (allCodes_applyAuthorization hnext available) c
        read h

/-- The first frame of a message on a state that holds every code has no missing code. -/
theorem noMissRead_prepareFirstFrame [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} (available : AllCodes state) :
    NoMissRead (prepareFirstFrame (Meter := Meter) chainId message state substate auths paid) := by
  intro c read h
  unfold prepareFirstFrame at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
        · obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
          cases hee
          cases LawfulGasMeter.chargeState_error he
        · cases h
      · cases h
    · cases h
  · rename_i target _
    dsimp only at h
    rcases Base.bind_eq_error h with h | ⟨done, hdone, h⟩
    · exact noMissRead_foldlM_applyAuthorization available c read h
    have vdone := allCodes_foldlM_applyAuthorization hdone available
    generalize hs1 : (if message.value ≠ 0 then done.state.recordAccountRead target
      else done.state) = s1 at h
    have v1 : AllCodes s1 := by
      rw [← hs1]
      split
      · exact vdone.recordAccountRead _
      · exact vdone
    have v2 : AllCodes (s1.recordAccountRead target) := v1.recordAccountRead _
    obtain ⟨code, hcode⟩ := v2.1 target
    split at h
    all_goals
      rcases Base.bind_eq_error h with h | ⟨m, -, h⟩
      · first
          | cases h
          | (obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
             cases hee
             cases LawfulGasMeter.chargeState_error he)
      try dsimp only at h
      rcases Base.bind_eq_error h with h | ⟨code', -, h⟩
      · rw [hcode] at h
        cases h
      generalize (if fork ≥ .pectra ∧ !isProtocolVerifier fork target then
        delegatedAddress fork code' else none) = delegate at h
      rcases delegate with _ | delegate
      · cases h
      · obtain ⟨code'', hcode''⟩ := (v2.recordAccountRead delegate).1 delegate
        dsimp only at h
        split at h
        all_goals
          rcases Base.bind_eq_error h with h | ⟨m', -, h⟩
          · first
              | cases h
              | (obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
                 cases hee
                 cases LawfulGasMeter.charge_error he)
          try dsimp only at h
          rcases Base.bind_eq_error h with h | ⟨code''', -, h⟩
          · rw [hcode''] at h
            cases h
          · cases h

/-- The message of a transaction on a state that holds every code has no missing code.

From Hegotá, the pending code hashes of the state must be valid. -/
private theorem noMiss_processMessageCall [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} (available : AllCodes state)
    (pending : .hegota ≤ fork → PendingCodesValid state) :
    NoMiss (processMessageCall (Meter := Meter) chainId message state substate auths paid) := by
  rintro _ h c rfl
  rw [processMessageCall_unfold] at h
  rcases hprep : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid
    with ⟨e, read⟩ | first
  · rw [hprep] at h
    dsimp only at h
    split at h
    · cases h
      exact noMissRead_prepareFirstFrame available c read hprep
    · cases h
  · rw [hprep] at h
    dsimp only at h
    have vfirst := allCodes_prepareFirstFrame available hprep
    have pfirst : .hegota ≤ fork → PendingCodesValid first.state :=
      fun hf => pendingCodesValid_prepareFirstFrame (pending hf) hprep
    split at h
    · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · exact processCreateMessage_ne_missingCode vfirst.1 pfirst c h
      · cases h
    · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
      · exact processMessage_ne_missingCode vfirst.1 pfirst c h
      · cases h

/-- A run of a transaction never aborts for a missing code, when its block holds every code. -/
private theorem noMiss_runTransaction [LawfulGasMeter Meter] {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    (available : HasCodes (TransactionState.ofBlock block)) :
    NoMiss (runTransaction Meter env block included tx) := by
  rintro _ h c rfl
  rw [runTransaction_unfold] at h
  rcases Base.bind_eq_error h with h | ⟨target, -, h⟩
  · unfold messageTarget at h
    split at h
    · cases h
    · obtain ⟨e, -, he⟩ := Base.mapError_eq_error h
      cases he
  rcases Base.bind_eq_error h with h | ⟨bought, hBought, h⟩
  · obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
    cases hee
    unfold buyGas at he
    rw [paidBaseFee_empty] at he
    rcases Base.bind_eq_error he with he | ⟨mid, -, he⟩
    · exact modifyState_ne_missingCode (fun _ _ h => by cases h) c he
    · exact modifyState_ne_missingCode (fun _ _ h => by split at h <;> cases h) c he
  have vb := allCodes_buyGas (allCodes_ofBlock available) (Base.mapError_ok_iff.mp hBought)
  dsimp only at h
  rcases Base.bind_eq_error h with h | ⟨message, -, h⟩
  · unfold transactionMessage at h
    split at h <;> cases h
  rcases Base.bind_eq_error h with h | ⟨output, hOutput, h⟩
  · exact noMiss_processMessageCall vb (fun _ => pendingCodesValid_buyGas
      (pendingCodesValid_ofBlock block) (Base.mapError_ok_iff.mp hBought)) _ h c rfl
  rcases Base.bind_eq_error h with h | ⟨⟨settled, used⟩, -, h⟩
  · obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
    cases hee
    obtain ⟨_, he⟩ := error_settleGas he
    cases he
  rcases Base.bind_eq_error h with h | ⟨deleted, -, h⟩
  · obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
    cases hee
    exact deleteAccounts_ne_error _ _ _ he
  · cases h

/-- A call on a block that holds every code keeps the code of each account available. -/
theorem processMessageCall_hasCodes [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {block : BlockState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (available : HasCodes (TransactionState.ofBlock block))
    (h : processMessageCall (Meter := Meter) chainId message (.ofBlock block) substate auths
      paid = .ok output) :
    HasCodes output.state :=
  (allCodes_processMessageCall (allCodes_ofBlock available)
    (fun _ => pendingCodesValid_ofBlock block) h).1

/-- A call on a block that holds every code never aborts for a missing code. -/
theorem processMessageCall_ne_missingCode [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {block : BlockState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    (available : HasCodes (TransactionState.ofBlock block)) (codeHash : Hash32) :
    processMessageCall (Meter := Meter) chainId message (.ofBlock block) substate auths paid ≠
      .error (.state (.missingCode codeHash)) :=
  fun h => noMiss_processMessageCall (allCodes_ofBlock available)
    (fun _ => pendingCodesValid_ofBlock block) _ h codeHash rfl

end

/-- A transaction keeps the code of each account available when its block holds every code.

That holds for the accounts at its end and for those before it. -/
theorem processTransaction_hasCodes {fork : Fork} {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction} {output : TransactionOutput}
    (h : processTransaction env block included tx = .ok output)
    (available : HasCodes (TransactionState.ofBlock block)) :
    HasCodes output.state ∧ HasPreCodes output.state := by
  rw [processTransaction_unfold] at h
  split at h
  · exact allCodes_runTransaction h available
  · exact allCodes_runTransaction h available

/-- A transaction never aborts for a missing code when its block holds the code of every account.

Each lookup of code reads an account of a state that holds every code, now and before it. -/
theorem processTransaction_ne_missingCode {fork : Fork} {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    (available : HasCodes (TransactionState.ofBlock block)) (codeHash : Hash32) :
    processTransaction env block included tx ≠ .error (.state (.missingCode codeHash)) := by
  rw [processTransaction_unfold]
  split
  · exact fun h => noMiss_runTransaction available _ h codeHash rfl
  · exact fun h => noMiss_runTransaction available _ h codeHash rfl

/-- A failed check fails with its own error. -/
private theorem failIf_eq_error {condition : Bool} {error error' : InclusionError}
    (h : failIf condition error = .error error') : error' = error := by
  unfold failIf at h
  split at h <;> cases h
  rfl

/-- The check of the gas a transaction takes from its block never fails for a missing code. -/
private theorem checkBlockGas_ne_missingCode {fork : Fork} {env : BlockEnvironment fork}
    {used : BlockGas} {tx : Transaction} (codeHash : Hash32) :
    checkBlockGas env used tx ≠ .error (.missingCode codeHash) := by
  intro h
  simp only [checkBlockGas, checkGasCapacity, failIf, bind, Except.bind] at h
  by_cases h1 : env.gasLimit - used.execution < executionCapacity fork tx <;>
    by_cases h2 : env.gasLimit - used.state < (if fork ≥ .glamsterdam then tx.gas.toNat else 0) <;>
    by_cases h3 : maxBlobGasPerBlock env - used.blob < Fees.BlobBaseFee.calculateTotalBlobGas tx <;>
    simp [h1, h2, h3] at h

/-- The checks of a sender never fail for a missing code when the state holds every code. -/
private theorem checkSender_ne_missingCode {fork : Fork} {state : TransactionState}
    {sender : Address} {tx : Transaction} (available : HasCodes state) (codeHash : Hash32) :
    checkSender fork state sender tx ≠ .error (.missingCode codeHash) := by
  obtain ⟨code, hcode⟩ := available sender
  unfold checkSender
  simp only [hcode, Except.mapError, bind, Except.bind]
  repeat' split
  all_goals first
    | (rename_i h; cases failIf_eq_error h; nofun)
    | (intro h; nomatch failIf_eq_error h)
    | simp_all

/-- No transaction is kept out of its block for the missing code of its sender.

The state must hold the code of every account. -/
theorem checkInclusion_ne_missingCode {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState} {tx : Transaction}
    (available : HasCodes state) (codeHash : Hash32) :
    checkInclusion chainId env used state tx ≠ .error (.missingCode codeHash) := by
  unfold checkInclusion
  simp only [bind, Except.bind, pure, Except.pure]
  repeat' split
  all_goals first
    | (rename_i h; cases failIf_eq_error h; nofun)
    | (rename_i h; obtain ⟨_, -, rfl⟩ := EthLib.Base.mapError_eq_error h; nofun)
    | (rename_i h; rintro ⟨⟩; exact checkBlockGas_ne_missingCode codeHash h)
    | (rename_i h; rintro ⟨⟩; exact checkSender_ne_missingCode available codeHash h)
    | (intro e; cases e)

end EthLib.Execution.Transactions
