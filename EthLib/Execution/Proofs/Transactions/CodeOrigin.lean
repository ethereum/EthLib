module

public import EthLib.Execution.Proofs.Evm.Call.CodeOrigin
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.FirstFrame
public import EthLib.Execution.Proofs.Transactions.Process
public import EthLib.Execution.Proofs.Transactions.Settlement
public import EthLib.Execution.Transactions.Process

/-!
# Proofs: the first frame of a transaction starts with code hashes of the block or written ones

Each account of the state has no code, a written code, or its code hash in the block.

Each step of the preparation of the first frame keeps it, and so does every message.

Source: [EIP-7702, Behavior][eip7702].

[eip7702]: https://eips.ethereum.org/EIPS/eip-7702#behavior
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-- A record of an account read keeps the origin of the code hashes. -/
private theorem keepsCodeOrigin_recordAccountRead (tx : TransactionState) (address : Address) :
    KeepsCodeOrigin tx (tx.recordAccountRead address) :=
  ⟨rfl, fun _ h => h, fun _ => .inr (.inr rfl)⟩

/-- Buying gas keeps the origin of the code hashes, since it raises a nonce and takes a fee.

That holds for any lifted rules. -/
theorem keepsCodeOrigin_buyGas_lifted {env : BlockEnvironment fork}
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

/-- Buying gas keeps the origin of the code hashes, since it raises a nonce and takes a fee. -/
theorem keepsCodeOrigin_buyGas {env : BlockEnvironment fork}
    {state state' : TransactionState} {sender : Address} {tx : Transaction}
    (h : buyGas env state sender tx = .ok state') : KeepsCodeOrigin state state' :=
  keepsCodeOrigin_buyGas_lifted h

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
    exact ⟨rfl, fun _ h => h, fun _ => .inr (.inr rfl)⟩
  have vfirst := keepsCodeOrigin_prepareFirstFrame hprep
  rcases hcase with ⟨_, evm, _, hrun, hs⟩ | ⟨_, _, evm, _, hrun, hs⟩
  · rw [hs, state_ofFrame]
    exact vfirst.trans (keepsCodeOrigin_processCreateMessage hrun)
  · rw [hs, state_ofFrame]
    exact vfirst.trans (keepsCodeOrigin_processMessage hrun)

end EthLib.Execution.Transactions
