module

import EthLib.Base.Except
public import EthLib.Execution.Proofs.State.Tracker

/-!
# Proofs: from Paris, no change of a state adds an empty account

An empty account has nonce 0, balance 0 and no code.

From Paris, a change that leaves its account empty deletes it.

Source: [EIP-7523][eip7523], which allows no empty account from Paris.

[eip7523]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7523.md#specification
-/

@[expose] public section

namespace EthLib.Execution.State

open EthLib.Base

/-- No address of the state holds an account with nonce 0, balance 0 and no code. -/
def State.NoEmptyAccount (state : State) : Prop :=
  ∀ address, state.getAccountOptional address ≠ some EMPTY_ACCOUNT

/-- In a state with no empty account, an address has no account exactly when it reads as empty. -/
theorem State.NoEmptyAccount.getAccountOptional_eq_none_iff {state : State}
    (noEmpty : state.NoEmptyAccount) (address : Address) :
    state.getAccountOptional address = none ↔
      (state.getAccountOptional address).getD EMPTY_ACCOUNT = EMPTY_ACCOUNT := by
  have held := noEmpty address
  cases account : state.getAccountOptional address <;> simp_all

namespace TransactionState

variable {fork : Fork} {tx tx' : TransactionState}

/-- Each empty account of the second state is an empty account of the first. -/
def AddsNoEmptyAccount (tx tx' : TransactionState) : Prop :=
  ∀ address, tx'.getAccountOptional address = some EMPTY_ACCOUNT →
    tx.getAccountOptional address = some EMPTY_ACCOUNT

namespace AddsNoEmptyAccount

/-- A state adds no empty account to itself. -/
theorem refl (tx : TransactionState) : tx.AddsNoEmptyAccount tx := fun _ => id

/-- Two changes in a row that each add no empty account add none together. -/
theorem trans {a b c : TransactionState}
    -- The first change, from `a` to `b`, adds no empty account.
    (hab : a.AddsNoEmptyAccount b)
    -- The second change, from `b` to `c`, adds none.
    (hbc : b.AddsNoEmptyAccount c) :
    -- Each empty account of `c` was already empty in `a`.
    a.AddsNoEmptyAccount c :=
  fun address empty => hab address (hbc address empty)

/-- A state that reads each account as another state does adds no empty account to it. -/
theorem of_getAccountOptional
    (h : ∀ address, tx'.getAccountOptional address = tx.getAccountOptional address) :
    tx.AddsNoEmptyAccount tx' :=
  fun address empty => (h address).symm.trans empty

end AddsNoEmptyAccount

/-- From Paris, a change of one account adds no empty account. -/
theorem addsNoEmptyAccount_modifyState {address : Address}
    {f : Account → Except StateError Account}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The change of the account at `address` by `f` gives `tx'`.
    (h : tx.modifyState fork address f = .ok tx') :
    -- Each empty account of `tx'` was already empty in `tx`.
    tx.AddsNoEmptyAccount tx' := by
  intro other empty
  by_cases hother : other = address
  · -- The change leaves no empty account at its own address.
    subst hother
    have deleted := accountExistsAndIsEmpty_modifyState hfork h
    simp [accountExistsAndIsEmpty, empty, EMPTY_ACCOUNT] at deleted
  · rwa [getAccountOptional_modifyState_of_ne h hother] at empty

/-- From Paris, a move of ether adds no empty account. -/
theorem addsNoEmptyAccount_moveEther {sender recipient : Address} {amount : U256}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The move of `amount` from `sender` to `recipient` gives `tx'`.
    (h : tx.moveEther fork sender recipient amount = .ok tx') :
    -- Each empty account of `tx'` was already empty in `tx`.
    tx.AddsNoEmptyAccount tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨debited, hdebit, hcredit⟩ := bind_ok_iff.mp h
  exact (addsNoEmptyAccount_modifyState hfork hdebit).trans
    (addsNoEmptyAccount_modifyState hfork hcredit)

/-- From Paris, a write of code adds no empty account. -/
theorem addsNoEmptyAccount_setCode {address : Address} {code : ByteArray}
    -- The fork is Paris or later.
    (hfork : .paris ≤ fork)
    -- The write of `code` at `address` gives `tx'`.
    (h : tx.setCode fork address code = .ok tx') :
    -- Each empty account of `tx'` was already empty in `tx`.
    tx.AddsNoEmptyAccount tx' := by
  dsimp only [TransactionState.setCode, TransactionState.storeCode] at h
  split at h <;>
  · -- The store of codes holds no account.
    have kept := addsNoEmptyAccount_modifyState hfork h
    exact (AddsNoEmptyAccount.of_getAccountOptional fun _ => rfl).trans kept

/-- The adoption of a code hash other than the hash of the empty code adds no empty account. -/
theorem addsNoEmptyAccount_adoptCode {address : Address} {codeHash : Hash32}
    -- The code hash is not the hash of the empty code.
    (nonempty : codeHash ≠ EMPTY_CODE_HASH) :
    -- Each empty account after the adoption was already empty before it.
    tx.AddsNoEmptyAccount (tx.adoptCode address codeHash) := by
  intro other empty
  by_cases same : other = address
  · -- The adopted account holds the code hash, so it is not empty.
    subst same
    rw [getAccountOptional_adoptCode_self] at empty
    cases hacc : tx.getAccountOptional other with
    | none => simp [hacc] at empty
    | some account =>
      rw [hacc, Option.map_some, Option.some_inj] at empty
      exact absurd (congrArg Account.codeHash empty) nonempty
  · rwa [getAccountOptional_adoptCode_of_ne tx codeHash same] at empty

/-- The write of pending code hashes adds no empty account, if none is the hash of no code. -/
theorem addsNoEmptyAccount_writePendingCode
    -- From Hegotá, no pending code hash is the hash of the empty code.
    (nonempty : .hegota ≤ fork → ∀ (address : Address) (codeHash : Hash32),
      tx.pendingCode[address]? = some codeHash → codeHash ≠ EMPTY_CODE_HASH) :
    -- Each empty account after the write was already empty before it.
    tx.AddsNoEmptyAccount (tx.writePendingCode fork) := by
  by_cases hfork : fork < .hegota
  · rw [writePendingCode_of_lt _ hfork]
    exact .refl _
  · exact writePendingCode_induction (P := tx.AddsNoEmptyAccount) fork (.refl _)
      (fun _ address codeHash hp held => held.trans
        (addsNoEmptyAccount_adoptCode (nonempty (Nat.le_of_not_lt hfork) address codeHash hp)))
      (fun _ held => held.trans (.of_getAccountOptional fun _ => rfl))

end EthLib.Execution.State.TransactionState
