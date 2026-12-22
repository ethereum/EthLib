module

public import EthLib.Execution.Proofs.State.Frame
import EthLib.Base.Except

/-!
# Proofs: accounts that a change of the state only credits

A change only credits an account if it keeps the nonce and the code hash, and lowers no balance.

A touch and a creation of ether only credit every account.

A move of ether only credits every account other than its sender.
-/

@[expose] public section

namespace EthLib.Execution.State

open EthLib.Base (Address Fork U256)

/-- The second account has the nonce and the code hash of the first, and at least its balance. -/
structure Account.OnlyCredited (before after : Account) : Prop where
  /-- The nonce stays. -/
  nonce : after.nonce = before.nonce
  /-- The code hash stays. -/
  codeHash : after.codeHash = before.codeHash
  /-- The balance does not drop. -/
  balance : before.balance ≤ after.balance

/-- An account that does not change is only credited. -/
theorem Account.OnlyCredited.of_eq {before after : Account} (h : after = before) :
    before.OnlyCredited after := by
  subst h
  exact { nonce := rfl, codeHash := rfl, balance := BitVec.le_refl _ }

/-- Two changes in a row only credit an account, if each of them does. -/
theorem Account.OnlyCredited.trans {a b c : Account} (hab : a.OnlyCredited b)
    (hbc : b.OnlyCredited c) : a.OnlyCredited c :=
  { nonce := hbc.nonce.trans hab.nonce, codeHash := hbc.codeHash.trans hab.codeHash
    balance := BitVec.le_trans hab.balance hbc.balance }

namespace TransactionState

variable {fork : Fork} {tx tx' : TransactionState} {amount : U256}

/-- A touch of an account only credits every account. -/
theorem onlyCredited_touchAccount (tx : TransactionState) (target address : Address) :
    (tx.getAccount address).OnlyCredited ((tx.touchAccount target).getAccount address) := by
  by_cases here : address = target
  · subst here
    exact .of_eq (getAccount_touchAccount_self tx address)
  · exact .of_eq (getAccount_touchAccount here)

/-- A creation of ether only credits every account. -/
theorem onlyCredited_createEther {target : Address}
    (h : tx.createEther fork target amount = .ok tx') (address : Address) :
    (tx.getAccount address).OnlyCredited (tx'.getAccount address) := by
  obtain ⟨balance, nonce, codeHash⟩ := getAccount_createEther h address
  exact { nonce, codeHash, balance := BitVec.le_def.mpr (balance ▸ Nat.le_add_right _ _) }

/-- A list of creations of ether only credits every account. -/
theorem onlyCredited_foldlM_createEther {α : Type} (target : α → Address) (amount : α → U256)
    {items : List α}
    (h : items.foldlM (fun tx x => tx.createEther fork (target x) (amount x)) tx = .ok tx')
    (address : Address) : (tx.getAccount address).OnlyCredited (tx'.getAccount address) := by
  obtain ⟨balance, nonce, codeHash⟩ := getAccount_foldlM_createEther target amount items h address
  exact { nonce, codeHash, balance := BitVec.le_def.mpr (balance ▸ Nat.le_add_right _ _) }

/-- A move of ether only credits every account other than its sender. -/
theorem onlyCredited_moveEther {sender recipient address : Address}
    -- The move of `amount` from `sender` to `recipient` gives `tx'`.
    (h : tx.moveEther fork sender recipient amount = .ok tx')
    -- The account is not the sender.
    (hne : sender ≠ address) :
    -- The account keeps its nonce and code hash, and holds at least its old balance.
    (tx.getAccount address).OnlyCredited (tx'.getAccount address) := by
  unfold moveEther at h
  obtain ⟨debited, hdebit, hcredit⟩ := Base.bind_ok_iff.mp h
  exact .trans (.of_eq ((sameOutside_modifyState hdebit).getAccount_eq (by simpa using hne.symm)))
    (onlyCredited_createEther hcredit address)

end TransactionState

end EthLib.Execution.State
