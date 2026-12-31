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

So does each part of a transaction: buying gas, the message, settlement and deletions.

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
    KeepsCodeOrigin tx (tx.recordAccountRead address) :=
  ⟨rfl, fun _ h => h, fun _ => .inr (.inr rfl)⟩

/-- Buying gas keeps the origin of the code hashes, since it raises a nonce and takes a fee.

That holds for any lifted rules. -/
theorem keepsCodeOrigin_buyGas {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    {lifted : LiftedRules} (h : buyGas env state sender tx lifted = .ok state') :
    KeepsCodeOrigin state state' := by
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
    KeepsCodeOrigin state state' := by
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
    KeepsCodeOrigin done.state done'.state := by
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
      KeepsCodeOrigin start.state done.state :=
  fun {_ _ _} => foldlM_ok_rel (fun a b : Delegations Meter => KeepsCodeOrigin a.state b.state)
    (fun _ => .refl _) KeepsCodeOrigin.trans (fun _ _ _ h => keepsCodeOrigin_applyAuthorization h)

/-- The authorizations of a transaction keep the origin of the code hashes. -/
theorem keepsCodeOrigin_applyAuthorizations {chainId : Nat}
    {state : TransactionState} {accessed : Std.ExtTreeSet Address} {meter : Meter}
    {paid : Std.ExtTreeSet Address} {auths : List Authorization} {done : Delegations Meter}
    (h : applyAuthorizations fork chainId state accessed meter paid auths = .ok done) :
    KeepsCodeOrigin state done.state :=
  keepsCodeOrigin_foldlM_applyAuthorization h

/-- Preparing the first frame of a message keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_prepareFirstFrame {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    KeepsCodeOrigin state first.state :=
  prepareFirstFrame_state_of (P := KeepsCodeOrigin state) (.refl _)
    (fun _ hdone => keepsCodeOrigin_applyAuthorizations hdone)
    (fun _ _ v => v.trans (keepsCodeOrigin_recordAccountRead _ _)) h

/-- A message call that succeeds keeps the origin of the code hashes of the state it starts from.

The first frame may end with an error that the output records, for any authorizations.

A call that aborts with an error is not covered, as it gives no output. -/
theorem keepsCodeOrigin_processMessageCall [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    KeepsCodeOrigin state output.state := by
  rcases processMessageCall_ok_cases h with ⟨_, _, _, _, hs⟩ | ⟨first, hprep, hcase⟩
  · rw [hs]
    -- A halt before the first frame keeps the writes, with new reads.
    exact .refl _
  have vfirst := keepsCodeOrigin_prepareFirstFrame hprep
  rcases hcase with ⟨_, evm, _, hrun, hs⟩ | ⟨_, _, evm, _, hrun, hs⟩
  · rw [hs, state_ofFrame]
    exact vfirst.trans (keepsCodeOrigin_processCreateMessage hrun)
  · rw [hs, state_ofFrame]
    exact vfirst.trans (keepsCodeOrigin_processMessage hrun)

/-- A message call that gives an output runs on the block state of the state it starts from.

That holds for any authorizations and any lawful gas meter.

The call may halt with an error that the output records, in its preparation or its first frame.

Only an aborting error leaves no output. -/
theorem blockState_processMessageCall [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (h : processMessageCall (Meter := Meter) chainId message state substate auths paid =
      .ok output) :
    output.state.blockState = state.blockState :=
  (keepsCodeOrigin_processMessageCall h).1

/-! ## The transaction -/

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

/-- The deletions at the end of a transaction keep the written codes. -/
theorem codeWrites_deleteAccounts {state state' : TransactionState} {output : CallOutput}
    (h : deleteAccounts fork state output = .ok state') :
    state'.codeWrites = state.codeWrites :=
  deleteAccounts_invariant (fun s => s.codeWrites = state.codeWrites) h rfl
    (fun _ _ _ _ hs hc => (codeWrites_modifyState hc).trans hs) (fun _ _ _ hs => hs)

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

/-- A run of a transaction keeps the origin of the code hashes of its block. -/
theorem keepsCodeOrigin_runTransaction [LawfulGasMeter Meter]
    {env : BlockEnvironment fork} {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules}
    {output : TransactionOutput}
    -- The transaction runs on `block` with any meter, precompiles and lifted rules.
    (h : runTransaction Meter env block included tx precompiles lifted = .ok output) :
    -- The final state keeps the origin of the code hashes of `block`.
    KeepsCodeOrigin (TransactionState.ofBlock block) output.state := by
  rw [runTransaction_unfold] at h
  obtain ⟨target, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨bought, hBought, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨message, -, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨out, hOutput, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨settled, used⟩, hSettle, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨deleted, hDeleted, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact (keepsCodeOrigin_buyGas (Base.mapError_ok_iff.mp hBought)).trans
    ((keepsCodeOrigin_processMessageCall hOutput).trans
      ((keepsCodeOrigin_settleGas (Base.mapError_ok_iff.mp hSettle)).trans
        (keepsCodeOrigin_deleteAccounts (Base.mapError_ok_iff.mp hDeleted))))

/-- A transaction keeps the origin of the code hashes of its block. -/
theorem keepsCodeOrigin_processTransaction {env : BlockEnvironment fork} {block : BlockState}
    {included : Included} {tx : Transaction} {precompiles : Address → Option Address}
    {lifted : LiftedRules} {output : TransactionOutput}
    -- The transaction runs on `block` with any precompiles and lifted rules, and gives `output`.
    (h : processTransaction env block included tx precompiles lifted = .ok output) :
    -- The final state keeps the origin of the code hashes of `block`.
    KeepsCodeOrigin (TransactionState.ofBlock block) output.state := by
  rw [processTransaction_unfold] at h
  split at h
  · exact keepsCodeOrigin_runTransaction h
  · exact keepsCodeOrigin_runTransaction h

end EthLib.Execution.Transactions
