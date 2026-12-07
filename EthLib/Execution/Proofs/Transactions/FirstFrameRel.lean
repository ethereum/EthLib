module

public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.FirstFrame
public import EthLib.Base.Proofs.MapM

/-!
# Proofs: the first frame of a message keeps every relation that its writes keep

The authorizations of a set code transaction write accounts and codes.

The rest of the preparation of the first frame records reads.

So a relation of states that each of those keeps holds from the state before to the first frame.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State.TransactionState

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

section Rel

variable {R : State.TransactionState → State.TransactionState → Prop}

/-- An authorization keeps a relation of states that holds of each change of an account.

The relation must be reflexive and transitive, and hold of each record of a read.

It must hold of each change of an account and each new code. -/
theorem rel_applyAuthorization (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (read : ∀ s a, R s (s.recordAccountRead a))
    (modify : ∀ {s s' a f}, s.modifyState fork a f = .ok s' → R s s')
    (code : ∀ {s s' a c}, s.setCode fork a c = .ok s' → R s s') {chainId : Nat}
    {done done' : Delegations Meter} {auth : Authorization}
    (h : applyAuthorization fork chainId done auth = .ok done') : R done.state done'.state := by
  rcases applyAuthorization_cases h with rfl | ⟨authority, -, -, ⟨-, rfl⟩ |
    ⟨-, paid, state, refund, hpay, hdelegate, rfl⟩⟩
  · exact refl _
  · exact read _ _
  · obtain ⟨hstate, -, -⟩ := state_payAuthorization hpay
    rw [hstate] at hdelegate
    obtain ⟨coded, hcode, hdelegate⟩ := bind_ok_iff.mp hdelegate
    obtain ⟨bumped, hnonce, hdelegate⟩ := bind_ok_iff.mp hdelegate
    cases hdelegate
    exact trans (read _ _) (trans (code hcode) (modify hnonce))

/-- Authorizations that succeed keep a relation of states that holds of each write they make.

The relation must be reflexive and transitive, and hold of each record of a read.

It must hold of each change of an account and each new code. -/
theorem rel_foldlM_applyAuthorization (refl : ∀ s, R s s)
    (trans : ∀ {a b c}, R a b → R b c → R a c) (read : ∀ s a, R s (s.recordAccountRead a))
    (modify : ∀ {s s' a f}, s.modifyState fork a f = .ok s' → R s s')
    (code : ∀ {s s' a c}, s.setCode fork a c = .ok s' → R s s') {chainId : Nat} :
    ∀ {auths : List Authorization} {start done : Delegations Meter},
      auths.foldlM (applyAuthorization fork chainId) start = .ok done →
      R start.state done.state :=
  fun {_ _ _} => foldlM_ok_rel (fun a b : Delegations Meter => R a.state b.state)
    (fun a => refl a.state) trans
    (fun _ _ _ h => rel_applyAuthorization refl trans read modify code h)

/-- The first frame of a message keeps a relation of states that holds of each write it makes.

The relation must be reflexive and transitive, and hold of each record of a read.

It must hold of each change of an account and each new code.

Only the authorizations write; the rest records reads. -/
theorem rel_prepareFirstFrame (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (read : ∀ s a, R s (s.recordAccountRead a))
    (modify : ∀ {s s' a f}, s.modifyState fork a f = .ok s' → R s s')
    (code : ∀ {s s' a c}, s.setCode fork a c = .ok s' → R s s') {chainId : Nat}
    {message : Message fork} {state : State.TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    R state first.state := by
  cases htarget : message.target with
  | none =>
    obtain ⟨-, -, -, rfl⟩ := prepareFirstFrame_create_eq_ok htarget h
    exact read _ _
  | some target =>
    obtain ⟨done, hdone, read0, _, _, hread, -, -, hframe⟩ := prepareFirstFrame_call_eq_ok htarget h
    have hauth : R state done.state :=
      rel_foldlM_applyAuthorization refl trans read modify code hdone
    -- After the authorizations, the first frame only records reads.
    have base : R state read0 := by
      rw [hread]
      split
      · exact trans hauth (read _ _)
      · exact hauth
    rcases hframe with ⟨-, rfl⟩ | ⟨_, _, _, -, -, -, rfl⟩
    · exact trans base (read _ _)
    · exact trans (trans base (read _ _)) (read _ _)

end Rel

/-- The preparation of the first frame keeps the pending code hashes. -/
theorem pendingCode_prepareFirstFrame {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame (Meter := Meter) chainId message state substate auths paid =
      .ok first) :
    first.state.pendingCode = state.pendingCode :=
  rel_prepareFirstFrame (R := fun a b => b.pendingCode = a.pendingCode) (fun _ => rfl)
    (fun hab hbc => hbc.trans hab) (fun _ _ => rfl) (fun h => pendingCode_modifyState h)
    (fun h => pendingCode_setCode h) h

end EthLib.Execution.Transactions
