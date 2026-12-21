module

public import EthLib.Execution.Proofs.Evm.Call.CodeOrigin
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.Deletion
public import EthLib.Execution.Proofs.Transactions.FirstFrame
public import EthLib.Execution.Proofs.Transactions.Process
public import EthLib.Execution.Proofs.Transactions.Settlement
public import EthLib.Execution.Transactions.Process

/-!
# Proofs: a transaction keeps code hashes of the block or written ones

Each account of the state has no code, a written code, or its code hash in the block.

Each step of the preparation of the first frame keeps it, and so does every message.

So does each part of a transaction: buying gas, settlement and deletions.

Source of the authorizations: [EIP-7702, Behavior][eip7702].

[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A record of an account read keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_recordAccountRead (tx : TransactionState) (address : Address) :
    KeepsCodeOrigin fork tx (tx.recordAccountRead address) :=
  .of_readsMore (.recordAccountRead tx address)

/-- Buying gas keeps the origin of the code hashes, since it raises a nonce and takes a fee.

That holds for any lifted rules. -/
theorem keepsCodeOrigin_buyGas {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {lifted : LiftedRules} (h : buyGas env state sender tx lifted = .ok state') :
    KeepsCodeOrigin fork state state' := by
  unfold buyGas at h
  obtain ⟨mid, h1, h2⟩ := bind_ok_iff.mp h
  refine (KeepsCodeOrigin.incrementNonce h1).trans ?_
  refine KeepsCodeOrigin.modifyState_of_keeps (fun account updated hupd => ?_) h2
  split at hupd
  · cases hupd
    rfl
  · cases hupd

/-- An authorization that sets the code of its authority keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_delegate {state state' : TransactionState}
    {authority : Address} {auth : Authorization} {refund : Nat}
    (h : delegate fork state authority auth = .ok (state', refund)) :
    KeepsCodeOrigin fork state state' := by
  obtain ⟨coded, hcode, h⟩ := bind_ok_iff.mp h
  obtain ⟨bumped, hnonce, h⟩ := bind_ok_iff.mp h
  cases h
  -- The code is a delegation, which the authorization writes first.
  --
  -- A delegation to the null address clears the code instead.
  exact (KeepsCodeOrigin.setCode hcode).trans (KeepsCodeOrigin.incrementNonce hnonce)

/-- One authorization keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_applyAuthorization {chainId : Nat}
    {done done' : Delegations Meter} {auth : Authorization}
    (h : applyAuthorization fork chainId done auth = .ok done') :
    KeepsCodeOrigin fork done.state done'.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact .refl _
  · exact keepsCodeOrigin_recordAccountRead _ authority
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    exact (keepsCodeOrigin_recordAccountRead _ authority).trans
      (keepsCodeOrigin_delegate hdelegate)

/-- A list of authorizations keeps the origin of the code hashes. -/
private theorem keepsCodeOrigin_foldlM_applyAuthorization {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      KeepsCodeOrigin fork start.state done.state :=
  fun {_ _ _} => foldlM_ok_rel (fun a b : Delegations Meter => KeepsCodeOrigin fork a.state b.state)
    (fun _ => .refl _) KeepsCodeOrigin.trans (fun _ _ _ h => keepsCodeOrigin_applyAuthorization h)

/-- The authorizations of a transaction keep the origin of the code hashes. -/
theorem keepsCodeOrigin_applyAuthorizations {chainId : Nat}
    {state : TransactionState} {accessed : Std.ExtTreeSet Address} {meter : Meter}
    {paid : Std.ExtTreeSet Address} {auths : List Authorization} {done : Delegations Meter}
    (h : applyAuthorizations fork chainId state accessed meter paid auths = .ok done) :
    KeepsCodeOrigin fork state done.state :=
  keepsCodeOrigin_foldlM_applyAuthorization h

/-- Preparing the first frame of a message keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_prepareFirstFrame {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    KeepsCodeOrigin fork state first.state :=
  prepareFirstFrame_state_of (P := KeepsCodeOrigin fork state) (.refl _)
    (fun _ hdone => keepsCodeOrigin_applyAuthorizations hdone)
    (fun _ _ v => v.trans (keepsCodeOrigin_recordAccountRead _ _)) h

/-! ## The transaction -/

/-- A deletion of an account keeps the origin of the code hashes.

The empty account has no code. -/
theorem keepsCodeOrigin_destroyAccount (tx : TransactionState) (address : Address) :
    KeepsCodeOrigin fork tx (tx.destroyAccount address) := by
  have hr : tx.ReadsLe (tx.destroyAccount address) :=
    ⟨fun _ h => h, fun _ _ h => TransactionState.mem_storageReads_destroyStorage_of_mem h⟩
  refine ⟨hr, rfl, fun _ h => h, fun x => ?_, .of_sub fun _ _ h => h⟩
  unfold HashFrom
  rw [TransactionState.getAccount_destroyAccount]
  split
  · exact .inl rfl
  · exact .inr (.inr (.inl rfl))

/-- A credit of ether keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_creditEther {tx tx' : TransactionState} {address : Address}
    {amount : Nat} (h : creditEther fork tx address amount = .ok tx') :
    KeepsCodeOrigin fork tx tx' :=
  .modifyState_of_keeps (fun _ _ hf => codeHash_credit hf) (creditEther_eq_ok h).2

/-- Settling gas keeps the origin of the code hashes.

The deletion of an empty beneficiary leaves the empty code. -/
theorem keepsCodeOrigin_settleGas {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {gasLeft refundCounter used : Nat} {lifted : LiftedRules}
    (h : settleGas env state sender tx gasLeft refundCounter lifted = .ok (state', used)) :
    KeepsCodeOrigin fork state state' := by
  obtain ⟨mid, h1, h2, rfl⟩ := settleGas_eq_ok_iff.mp h
  refine (keepsCodeOrigin_creditEther h1).trans ?_
  rcases payBeneficiary_eq_ok_iff.mp h2 with ⟨-, -, -, rfl⟩ | ⟨-, h2⟩
  · split
    · exact keepsCodeOrigin_destroyAccount _ _
    · exact .refl _
  · exact keepsCodeOrigin_creditEther h2

/-- The deletions at the end of a transaction keep the written codes. -/
theorem codeWrites_deleteAccounts {state state' : TransactionState} {output : CallOutput}
    (h : deleteAccounts fork state output = .ok state') :
    state'.codeWrites = state.codeWrites :=
  deleteAccounts_invariant (fun s => s.codeWrites = state.codeWrites) h rfl
    (fun _ _ _ _ hs hc => by
      dsimp only [TransactionState.clearAccountPreservingBalance] at hc
      exact (codeWrites_modifyState hc).trans hs) (fun _ _ _ hs => hs)

/-- The deletions at the end of a transaction keep the origin of the code hashes.

From Glamsterdam, a deletion clears the code of an account and keeps its balance. -/
theorem keepsCodeOrigin_deleteAccounts {state state' : TransactionState}
    {output : CallOutput} (h : deleteAccounts fork state output = .ok state') :
    KeepsCodeOrigin fork state state' := by
  have touched : ∀ (l : List Address) (tx : TransactionState),
      KeepsCodeOrigin fork tx (l.foldl (fun tx address =>
        if tx.accountExistsAndIsEmpty address then tx.destroyAccount address else tx) tx) := by
    intro l
    induction l with
    | nil => exact fun tx => .refl tx
    | cons address rest ih =>
      intro tx
      refine KeepsCodeOrigin.trans ?_ (ih _)
      dsimp only
      split
      · exact keepsCodeOrigin_destroyAccount _ _
      · exact .refl _
  have fold : ∀ (l : List Address) (init final : TransactionState),
      l.foldlM (fun state address =>
        if fork ≥ .glamsterdam then state.clearAccountPreservingBalance fork address
        else pure (state.destroyAccount address)) init = .ok final →
      KeepsCodeOrigin fork init final := by
    intro l
    induction l with
    | nil =>
      intro init final h
      cases h
      exact .refl _
    | cons address rest ih =>
      intro init final h
      obtain ⟨mid, hmid, h⟩ := Base.bind_ok_iff.mp h
      refine KeepsCodeOrigin.trans ?_ (ih mid final h)
      split at hmid
      · -- The wipe of the storage keeps every account, and the clear empties the code.
        have hwipe : KeepsCodeOrigin fork init (init.destroyStorage address) :=
          ⟨⟨fun _ h => h, fun _ _ h => TransactionState.mem_storageReads_destroyStorage_of_mem h⟩,
            rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)), .of_sub fun _ _ h => h⟩
        exact hwipe.trans (.modifyState (fun _ hupd => by cases hupd; exact .inl rfl) hmid)
      · cases hmid
        exact keepsCodeOrigin_destroyAccount _ _
  unfold deleteAccounts deleteMarkedAccounts at h
  obtain ⟨deleted, hdeleted, h⟩ := Base.bind_ok_iff.mp h
  cases h
  rw [Std.ExtTreeSet.foldlM_eq_foldlM_toList] at hdeleted
  refine (fold _ _ _ hdeleted).trans ?_
  unfold TransactionState.destroyTouchedEmptyAccounts
  split
  · exact .refl _
  · exact touched _ _

end EthLib.Execution.Transactions
