module

public import EthLib.Execution.Proofs.Evm.Call.CodeRules
public import EthLib.Execution.Proofs.Evm.Call.Delegation
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.CodeOrigin
public import EthLib.Execution.Proofs.Transactions.Process
public import EthLib.Execution.Proofs.Transactions.Replay
public import EthLib.Execution.Proofs.Transactions.Unfold

/-!
# Proofs: a transaction writes only code that meets the rules of its fork

A transaction writes code in two ways, through its message and through its authorizations.

It also keeps the origin of the code hashes of its block.

From Pectra, its authorizations write delegation indicators of [EIP-7702][eip7702].

[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base (Address Fork Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState TransactionState)

/-- A code that a transaction may write at `fork`.

It meets the rules of a deployed code, or from Pectra it is a delegation indicator. -/
def TxCodeRules (fork : Fork) (code : ByteArray) : Prop :=
  CodeRules fork code ∨ (.pectra ≤ fork ∧ isValidDelegation code = true)

section

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## The authorizations -/

/-- From Pectra, the code that an authorization writes may be written by a transaction.

The empty code meets the rules, and a delegation indicator is valid. -/
private theorem txCodeRules_delegationCode (hp : .pectra ≤ fork) (auth : Authorization) :
    TxCodeRules fork (delegationCode auth) := by
  unfold delegationCode
  split
  -- A delegation to the null address writes the empty code, which meets the rules.
  · exact .inl ⟨fun _ _ => by simp, fun _ => by simp⟩
  · exact .inr ⟨hp, isValidDelegation_delegationIndicator _⟩

/-- From Pectra, an authorization that sets the code of its authority keeps the rules. -/
private theorem keepsCodeRules_delegate (hp : .pectra ≤ fork) {state state' : TransactionState}
    {authority : Address} {auth : Authorization} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) :
    KeepsCodeRules (TxCodeRules fork) state state' := by
  obtain ⟨coded, hcode, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (KeepsCodeRules.setCode (txCodeRules_delegationCode hp auth) hcode).trans
    (.of_codeWrites (codeWrites_modifyState hnonce))

/-- From Pectra, one authorization keeps the rules. -/
private theorem keepsCodeRules_applyAuthorization (hp : .pectra ≤ fork) {chainId : Nat}
    {done done' : Delegations Meter} {auth : Authorization}
    (h : applyAuthorization fork chainId done auth = .ok done') :
    KeepsCodeRules (TxCodeRules fork) done.state done'.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact .refl _
  · exact .of_codeWrites rfl
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    exact (KeepsCodeRules.of_codeWrites (tx := done.state)
      (tx' := done.state.recordAccountRead authority) rfl).trans
      (keepsCodeRules_delegate hp hdelegate)

/-- A list of authorizations keeps the rules, when it is empty or the fork is Pectra or later. -/
private theorem keepsCodeRules_foldlM_applyAuthorization {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      (auths = [] ∨ .pectra ≤ fork) →
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      KeepsCodeRules (TxCodeRules fork) start.state done.state := by
  intro auths start done allowed computed
  -- An empty list leaves the state; any other list needs Pectra.
  rcases allowed with rfl | hp
  · cases computed
    exact .refl _
  · exact Base.foldlM_ok_rel (fun a b : Delegations Meter =>
      KeepsCodeRules (TxCodeRules fork) a.state b.state)
      (fun _ => .refl _) KeepsCodeRules.trans
      (fun _ _ _ ok => keepsCodeRules_applyAuthorization hp ok) computed

/-! ## The message -/

/-- The message of a transaction keeps the rules.

It deploys code, which meets the rules of a deployed code at its fork. -/
theorem keepsCodeRules_processMessageCall [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (hauth : auths = [] ∨ .pectra ≤ fork)
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    KeepsCodeRules (TxCodeRules fork) state output.state := by
  have hmono : ∀ code, CodeRules fork code → TxCodeRules fork code := fun _ => .inl
  rcases processMessageCall_ok_cases h with
    ⟨_, _, _, _, hs⟩ | ⟨first, hprep, hcase⟩
  · rw [hs]
    exact .of_codeWrites rfl
  have vfirst := prepareFirstFrame_state_of (P := KeepsCodeRules (TxCodeRules fork) state)
    (.refl _) (fun _ hdone => keepsCodeRules_foldlM_applyAuthorization hauth hdone)
    (fun _ _ v => v.trans (.of_codeWrites rfl)) hprep
  rcases hcase with ⟨_, evm, _, hrun, hs⟩ | ⟨_, _, evm, _, hrun, hs⟩
  · rw [hs, state_ofFrame]
    exact vfirst.trans ((keepsCodeRules_processCreateMessage hrun).mono hmono)
  · rw [hs, state_ofFrame]
    exact vfirst.trans ((keepsCodeRules_processMessage hrun).mono hmono)

/-! ## The transaction -/

/-- Buying gas keeps the written codes, since it raises a nonce and takes a fee. -/
theorem codeWrites_buyGas {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {lifted : LiftedRules} (h : buyGas env state sender tx lifted = .ok state') :
    state'.codeWrites = state.codeWrites := by
  unfold buyGas at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (codeWrites_modifyState h2).trans (codeWrites_modifyState h1)

/-- A credit of ether keeps the written codes. -/
theorem codeWrites_creditEther {tx tx' : TransactionState} {address : Address}
    {amount : Nat} (h : creditEther fork tx address amount = .ok tx') :
    tx'.codeWrites = tx.codeWrites := by
  exact codeWrites_modifyState (creditEther_eq_ok h).2

/-- Settling gas keeps the written codes. -/
theorem codeWrites_settleGas {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refundCounter used : Nat} {lifted : LiftedRules}
    (h : settleGas env state sender tx gasLeft refundCounter lifted = .ok (state', used)) :
    state'.codeWrites = state.codeWrites := by
  obtain ⟨mid, h1, h2, rfl⟩ := settleGas_eq_ok_iff.mp h
  refine Eq.trans ?_ (codeWrites_creditEther h1)
  rcases payBeneficiary_eq_ok_iff.mp h2 with ⟨-, -, -, rfl⟩ | ⟨-, h2⟩
  · split <;> rfl
  · exact codeWrites_creditEther h2

/-- The deletion of empty touched accounts keeps the written codes. -/
theorem codeWrites_foldl_destroy :
    ∀ (touched : List Address) (tx : TransactionState),
      (touched.foldl (fun tx address =>
        if tx.accountExistsAndIsEmpty address then tx.destroyAccount address else tx)
        tx).codeWrites = tx.codeWrites
  | [], _ => rfl
  | address :: rest, tx => by
    refine (codeWrites_foldl_destroy rest _).trans ?_
    dsimp only
    split <;> rfl

/-- The deletions at the end of a transaction keep the written codes. -/
theorem codeWrites_deleteAccounts {state state' : TransactionState} {output : CallOutput}
    (h : deleteAccounts fork state output = .ok state') :
    state'.codeWrites = state.codeWrites :=
  deleteAccounts_invariant (fun s => s.codeWrites = state.codeWrites) h rfl
    (fun _ _ _ _ hs hc => (codeWrites_modifyState hc).trans hs) (fun _ _ _ hs => hs)

/-- A credit of ether keeps the origin of the code hashes. -/
private theorem keepsCodeOrigin_creditEther {tx tx' : TransactionState} {address : Address}
    {amount : Nat} (h : creditEther fork tx address amount = .ok tx') :
    KeepsCodeOrigin tx tx' :=
  .modifyState_of_keeps (fun _ _ hf => codeHash_credit hf) (creditEther_eq_ok h).2

/-- Settling gas keeps the origin of the code hashes.

The deletion of an empty beneficiary leaves the empty code. -/
private theorem keepsCodeOrigin_settleGas {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refundCounter used : Nat} {lifted : LiftedRules}
    (h : settleGas env state sender tx gasLeft refundCounter lifted = .ok (state', used)) :
    KeepsCodeOrigin state state' := by
  obtain ⟨mid, h1, h2, rfl⟩ := settleGas_eq_ok_iff.mp h
  refine (keepsCodeOrigin_creditEther h1).trans ?_
  rcases payBeneficiary_eq_ok_iff.mp h2 with ⟨-, -, -, rfl⟩ | ⟨-, h2⟩
  · split
    · refine ⟨rfl, fun _ h => h, fun x => ?_⟩
      rw [TransactionState.getAccount_destroyAccount]
      split
      · exact .inl rfl
      · exact .inr (.inr rfl)
    · exact .refl _
  · exact keepsCodeOrigin_creditEther h2

/-- The deletions at the end of a transaction keep the origin of the code hashes.

From Glamsterdam, a deletion clears the code of an account and keeps its balance. -/
private theorem keepsCodeOrigin_deleteAccounts {state state' : TransactionState}
    {output : CallOutput} (h : deleteAccounts fork state output = .ok state') :
    KeepsCodeOrigin state state' := by
  refine ⟨blockState_deleteAccounts h, ?_, fun address => ?_⟩
  · rw [codeWrites_deleteAccounts h]
    exact fun _ hmem => hmem
  · unfold TransactionState.getAccount
    rw [getAccountOptional_deleteAccounts h address]
    split <;> split <;> first | exact .inl rfl | exact .inr (.inr rfl)

/-- A run keeps the block's code origin, and its code rules from Pectra or with no authorization. -/
private theorem keepsCode_runTransaction [LawfulGasMeter Meter]
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules}
    {output : TransactionOutput}
    -- The transaction runs on `block` with any precompiles and lifted rules, and gives `output`.
    (h : runTransaction Meter env block included tx precompiles lifted = .ok output) :
    -- The final state keeps the origin of the code hashes of `block`.
    KeepsCodeOrigin (TransactionState.ofBlock block) output.state ∧
      -- Without authorizations, or from Pectra, it also keeps the rules of the codes.
      ((tx.authorizations = [] ∨ .pectra ≤ fork) →
        KeepsCodeRules (TxCodeRules fork) (TransactionState.ofBlock block) output.state) := by
  rw [runTransaction_unfold] at h
  obtain ⟨target, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨bought, hBought, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨message, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨out, hOutput, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, hSettle, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨deleted, hDeleted, h⟩ := Base.bind_ok_iff.mp h
  cases h
  have hbuy := Base.mapError_ok_iff.mp hBought
  have hsettle := Base.mapError_ok_iff.mp hSettle
  have hdelete := Base.mapError_ok_iff.mp hDeleted
  refine ⟨(keepsCodeOrigin_buyGas_lifted hbuy).trans
    ((keepsCodeOrigin_processMessageCall hOutput).trans
      ((keepsCodeOrigin_settleGas hsettle).trans (keepsCodeOrigin_deleteAccounts hdelete))),
    fun hauth => ?_⟩
  -- Only the message writes code: the purchase, settlement and deletions keep the writes.
  --
  -- They change balances, nonces and accounts, and write no code.
  have hend := (codeWrites_deleteAccounts hdelete).trans (codeWrites_settleGas hsettle)
  exact (KeepsCodeRules.of_codeWrites (codeWrites_buyGas hbuy)).trans
    ((keepsCodeRules_processMessageCall hauth hOutput).trans (.of_codeWrites hend))

end

/-- A transaction keeps the code origin, and the code rules from Pectra or with no authorization. -/
theorem keepsCode_processTransaction {fork : Fork} {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules}
    {output : TransactionOutput}
    -- The transaction runs on `block` with any precompiles and lifted rules, and gives `output`.
    (h : processTransaction env block included tx precompiles lifted = .ok output) :
    -- The final state keeps the origin of the code hashes of `block`.
    KeepsCodeOrigin (TransactionState.ofBlock block) output.state ∧
      -- Without authorizations, or from Pectra, it also keeps the rules of the codes.
      ((tx.authorizations = [] ∨ .pectra ≤ fork) →
        KeepsCodeRules (TxCodeRules fork) (TransactionState.ofBlock block) output.state) := by
  rw [processTransaction_unfold] at h
  split at h
  · exact keepsCode_runTransaction h
  · exact keepsCode_runTransaction h

/-- Each code that a transaction writes at a fork meets the rules of that fork.

From Pectra, it may also be a delegation indicator.

The type of the transaction must exist at that fork, as the block checks. -/
theorem codeRules_processTransaction {fork : Fork} {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules}
    {output : TransactionOutput} (hfork : tx.type.since ≤ fork)
    (h : processTransaction env block included tx precompiles lifted = .ok output) :
    ∀ (codeHash : Hash32) (code : ByteArray), output.state.codeWrites[codeHash]? = some code →
      TxCodeRules fork code := by
  -- Before Pectra, the transaction holds no authorization.
  have hauth : tx.authorizations = [] ∨ .pectra ≤ fork := by
    by_cases hp : .pectra ≤ fork
    · exact .inr hp
    · exact .inl (authorizations_eq_nil hfork (Nat.lt_of_not_le hp))
  -- A transaction starts with no written code.
  intro codeHash code hc
  rcases (keepsCode_processTransaction h).2 hauth codeHash code hc with hb | hp
  · simp [TransactionState.ofBlock] at hb
  · exact hp

end EthLib.Execution.Transactions
